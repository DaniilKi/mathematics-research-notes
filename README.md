# Mathematics research notes

Daniil Kiselev · Working manuscripts for specialist review. Historical priority and external review are open where indicated in the manuscripts.

**Status of every paper here.** Each manuscript ends with a "Status and scope" section saying which statements are hand proofs, which are exact finite computations, and what overlaps prior work. The review so far is internal (AI research agents); no outside specialist has reviewed any of these papers, and historical priority is open except where a paper itself credits earlier work. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author. Revised 6 December 2026: the rational Weyl leading forms paper now records its overlap with Joseph (1975); the stable doubling paper states and proves its criterion t^3 = u^3 in a dedicated section; the Cartesian grid paper has an addendum on the Weyl Euler-row grid (axis refinement and ratio two).

- [Two tests for generation in the first Weyl algebra (13 December 2026)](papers/a1-research-update/a1-research-update.pdf) · [Text](papers/a1-research-update/a1-research-update.md) · [Changes since 9 December](papers/a1-research-update/CHANGES_since_2026-12-09.md). Research update on the bounded adjoint test, the conditional determinant argument and the scope of the internal Lean audit. The unrestricted conjecture remains open in this work.
- [Hiding mixed polynomial moments with coefficient degree N+2](papers/candidate-weighted-moment-delay/candidate-weighted-moment-delay.pdf) · [Text and supporting files](papers/candidate-weighted-moment-delay/)
- [The first invisible interaction on a Cartesian grid](papers/candidate-cartesian-grid-kernel/candidate-cartesian-grid-kernel.pdf) · [Text and supporting files](papers/candidate-cartesian-grid-kernel/)
- [Quadratic positions in a polynomial symplectic map](papers/14-two-quadratic-positions/14-two-quadratic-positions.pdf) · [Text and supporting files](papers/14-two-quadratic-positions/)
- [Stable doubling inclusions](papers/15-stable-doubling-inclusions/15-stable-doubling-inclusions.pdf) · [Text and supporting files](papers/15-stable-doubling-inclusions/)
- [A Green differential criterion for rational partners of second-order operators](papers/candidate-green-differential/candidate-green-differential.pdf) · [Text and supporting files](papers/candidate-green-differential/)
- [Leading forms of polynomial Weyl operators with rational partners](papers/13-rational-weyl-leading-forms/13-rational-weyl-leading-forms.pdf) · [Text and supporting files](papers/13-rational-weyl-leading-forms/)
- [Finite projections of commutators in the first Weyl algebra](papers/10-finite-projections/10-finite-projections.pdf) · [Text and supporting files](papers/10-finite-projections/)
- [Sharp order and width bounds for reflected commutator approximations](papers/11-reflected-order-width/11-reflected-order-width.pdf) · [Text and supporting files](papers/11-reflected-order-width/)
- [Sharp order jumps in prime-power lifts of a Weyl pair](papers/12-prime-power-order/12-prime-power-order.pdf) · [Text and supporting files](papers/12-prime-power-order/)
- [Étale endomorphisms and étale maps to the plane of the Danielewski surface s²c = b(b−1)](papers/danielewski-etale/danielewski-etale.pdf) · [Text and supporting files](papers/danielewski-etale/)
- [Three boundary values: constraints on the non-properness set of a non-invertible plane Keller map](papers/boundary-values/boundary-values.pdf) · [Text and supporting files](papers/boundary-values/)
- [A simple Noetherian domain of Gelfand–Kirillov dimension two with no Banach algebra images](papers/banach-simple-domain/banach-simple-domain.pdf) · [Text and supporting files](papers/banach-simple-domain/)
- [Deficits of consecutive power-sum fibres](papers/power-sum-deficits/power-sum-deficits.pdf) · [Text and supporting files](papers/power-sum-deficits/)
- [A twisted unit pair of Y-degrees (2,3) in the two-chart quantum Weyl ring, and the sharp degree three](papers/quantum-twisted-pair/quantum-twisted-pair.pdf) · [Text and supporting files](papers/quantum-twisted-pair/)
- [The marked characteristic-three Abel problem for gcd-four order pairs: the degree bound d ≤ 2f+2 for separable ratios, the conditional bound d ≤ 2f+1, and the p-curvature of generalised Airy equations](papers/abel-characteristic-three/abel-characteristic-three.pdf) · [Text and supporting files](papers/abel-characteristic-three/)
- [Passing every period test is not evidence of a partner: an order-15 differential operator](papers/passing-periods/passing-periods.pdf) · [Text and supporting files](papers/passing-periods/)
- [No unit-commutator pair of corrected orders (4,6), or with gcd of corrected orders at most two, in the two-gauge ring R_σ attached to the two-chart intersection algebra](papers/orders-4-6/orders-4-6.pdf) · [Text and supporting files](papers/orders-4-6/)

## Reproduce the two lead results

Use Python with python-flint, NumPy and SymPy. In the weighted moment paper’s checks directory, run `python weighted_moment_control.py 8 --prime 71` and `python weighted_moment_control.py 8 --prime 101`. Replay caps 3 through 7 with the same command and prime 101. The cap-nine argument is in the paper. The minimum N+2 is established inside the displayed family for N from 1 through 8. In the grid paper’s checks directory run `python check_grid_kernel.py`. Other checks: `python check_axis_refinement.py 6 400` in the grid paper (the addendum; allow some minutes), `python check_t3_criterion.py` in the stable doubling paper, and `python check_leading_forms.py` in the rational Weyl leading forms paper. Each prints `PASS` on success.

The [formal Weyl manuscripts](https://github.com/DaniilKi/formal-weyl-pairs), [rank-two embedding](https://github.com/DaniilKi/a2-weyl-self-embedding) and [Curveball research](https://github.com/DaniilKi/curveball-error-budget) have dedicated repositories.
