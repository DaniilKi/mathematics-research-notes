"""Exploration (not a check): filled b_1 for transitive actions of the braid group B_4 = <s1,s2,s3> with the
standard generators as meridians (the marked group claimed for the bicuspidal (3,4) quartic by the earlier
package; that identification is NOT verified in this paper).  Prints the distribution of (b_1, number of
filled meridian lifts) for n = 1..5.  Uses the helper functions of check_boundary_values.py."""
import sys, collections
sys.dont_write_bytecode = True
import os
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, 'check_boundary_values.py'), encoding='utf8').read()
start = src.index('# free-group words')
end = src.index('# ---- B0 convention checks')
ns = {}
exec("import sys, itertools, math, time\nfrom flint import fmpz_mat\n" + src[start:end], ns)
fred, all_homs, filled_b1 = ns['fred'], ns['all_homs'], ns['filled_b1']
b4 = [fred((1, 2, 1, -2, -1, -2)), fred((2, 3, 2, -3, -2, -3)), fred((1, 3, -1, -3))]
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for n in range(1, nmax + 1):
    dist = collections.Counter()
    for gens in all_homs(3, b4, n):
        b1, nf = filled_b1(gens, b4, n)
        dist[(b1, nf)] += 1
    print("n =", n, "distribution of (filled b_1, filled lifts):", sorted(dist.items()), flush=True)
print("RESULT: exploration only")
