# Mathematics research notes

Daniil Kiselev · Working manuscripts for specialist review. Historical priority and external review are open where indicated in the manuscripts.

- [Hiding mixed polynomial moments with coefficient degree N+2](papers/candidate-weighted-moment-delay/candidate-weighted-moment-delay.pdf) · [Text and supporting files](papers/candidate-weighted-moment-delay/)
- [The first invisible interaction on a Cartesian grid](papers/candidate-cartesian-grid-kernel/candidate-cartesian-grid-kernel.pdf) · [Text and supporting files](papers/candidate-cartesian-grid-kernel/)
- [Two quadratic positions](papers/14-two-quadratic-positions/14-two-quadratic-positions.pdf) · [Text and supporting files](papers/14-two-quadratic-positions/)
- [Stable doubling inclusions](papers/15-stable-doubling-inclusions/15-stable-doubling-inclusions.pdf) · [Text and supporting files](papers/15-stable-doubling-inclusions/)
- [Green differentials and rational partners](papers/candidate-green-differential/candidate-green-differential.pdf) · [Text and supporting files](papers/candidate-green-differential/)
- [Rational Weyl leading forms](papers/13-rational-weyl-leading-forms/13-rational-weyl-leading-forms.pdf) · [Text and supporting files](papers/13-rational-weyl-leading-forms/)
- [Finite projections of commutators](papers/10-finite-projections/10-finite-projections.pdf) · [Text and supporting files](papers/10-finite-projections/)
- [Reflected order and width](papers/11-reflected-order-width/11-reflected-order-width.pdf) · [Text and supporting files](papers/11-reflected-order-width/)
- [Prime-power order jumps](papers/12-prime-power-order/12-prime-power-order.pdf) · [Text and supporting files](papers/12-prime-power-order/)

## Reproduce the two lead results

Use Python with python-flint, NumPy and SymPy. In the weighted moment paper’s checks directory, run `python weighted_moment_control.py 8 --prime 71` and `python weighted_moment_control.py 8 --prime 101`. Replay caps 3 through 7 with the same command and prime 101. The cap-nine argument is in the paper. The minimum N+2 is established inside the displayed family for N from 1 through 8. In the grid paper’s checks directory run `python check_grid_kernel.py`.

The [formal Weyl manuscripts](https://github.com/DaniilKi/formal-weyl-pairs), [rank-two embedding](https://github.com/DaniilKi/a2-weyl-self-embedding) and [Curveball research](https://github.com/DaniilKi/curveball-error-budget) have dedicated repositories.
