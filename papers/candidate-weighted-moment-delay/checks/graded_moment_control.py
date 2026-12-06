"""Certify marked interval moments by exact multiplication in the graded quotient."""

from functools import lru_cache
from itertools import combinations
from math import factorial, prod
import argparse

import numpy as np
from flint import nmod_mat, nmod_poly

from marked_scalar_control import powers_of_degree


def forms(m, prime):
    n = m-2
    x = nmod_poly([0, 1], prime)
    basis = [(x*x-1)*(x**j - (0 if j % 2 else 3*pow((j+1)*(j+3), -1, prime)))
             for j in range(1, n+1)]
    result = {}
    for k in range(2, m):
        terms = []
        for exp in powers_of_degree(n, k):
            polynomial = nmod_poly([1], prime)
            for factor, e in zip(basis, exp):
                polynomial *= factor**e
            mean = sum(int(v)*pow(j+1, -1, prime) for j,v in enumerate(polynomial)
                       if j % 2 == 0 and v)
            coef = mean*(factorial(k)//prod(factorial(e) for e in exp)) % prime
            if coef:
                terms.append((exp, coef))
        result[k] = terms
    return result


def increment(exp, i, amount=1):
    e = list(exp)
    e[i] += amount
    return tuple(e)


def certificate(m, prime, form_builder=forms):
    n = m-2
    equations = form_builder(m, prime)
    base = [(0,)*n]
    maps = {}
    hilbert = [1]
    @lru_cache(None)
    def monomial(exp):
        degree = sum(exp)
        if not degree:
            return np.array([1], dtype=np.int64)
        i = next(i for i, e in enumerate(exp) if e)
        return (monomial(increment(exp, i, -1)) @ maps[degree][i]) % prime

    for d in range(1, n*(n+1)//2 + 2):
        border = sorted({increment(e,i) for e in base for i in range(n)}, reverse=True)
        positions = {e:j for j,e in enumerate(border)}
        col = [[positions[increment(e,i)] for e in base] for i in range(n)]
        width = len(border)
        batches = []
        if d >= 2:
            previous = maps[d-1]
            for i,j in combinations(range(n),2):
                # Both sides act on the same basis of the degree d-2 quotient.
                rows = np.zeros((previous[0].shape[0], width), dtype=np.int16)
                rows[:,col[i]] = previous[j]
                rows[:,col[j]] -= previous[i]
                rows %= prime
                rows = rows[np.any(rows, axis=1)]
                if len(rows):
                    batches.append(rows)
        if d in equations:
            relation = np.zeros(width, dtype=np.int64)
            for e, coef in equations[d]:
                i = next(i for i,v in enumerate(e) if v)
                relation[col[i]] += coef*monomial(increment(e,i,-1))
            batches.append((relation % prime).astype(np.int16)[None,:])
        if batches:
            arr = np.concatenate(batches)
            matrix = nmod_mat(len(arr), width, arr.ravel().tolist(), prime)
            reduced, rank = matrix.rref()
            pivots = []
            cursor = 0
            for i in range(rank):
                while not reduced[i,cursor]:
                    cursor += 1
                pivots.append(cursor)
                cursor += 1
            free = sorted(set(range(width)).difference(pivots))
            coordinates = np.zeros((width, len(free)), dtype=np.int16)
            coordinates[free, np.arange(len(free))] = 1
            for i,pivot in enumerate(pivots):
                coordinates[pivot] = [(-int(reduced[i,j])) % prime for j in free]
        else:
            free = list(range(width))
            coordinates = np.eye(width, dtype=np.int16)
        base = [border[j] for j in free]
        maps[d] = [coordinates[indices,:] for indices in col]
        hilbert.append(len(base))
        # Only the most recent multiplication map is needed beyond the last generator.
        if d >= m:
            maps.pop(d-1, None)
        print(f"cap {m} mod {prime}, graded degree {d}: {width} border terms, "
              f"quotient dimension {len(base)}", flush=True)
        if not base:
            break
    assert hilbert[-1] == 0, hilbert
    return hilbert


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--degree", type=int, default=8)
    parser.add_argument("--prime", type=int, default=73)
    args = parser.parse_args()
    print("Hilbert function:", certificate(args.degree, args.prime))
