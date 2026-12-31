module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# b.holder, b.lp-tools, b.lp-cell-square, b.mixed-norm, b.martingale-lq, b.difference-derivative

Common real norms for the finite moments used at L3851–L3852 and L4923–L4926.
Use `eLpNorm` when a moment may be infinite, and use Mathlib's `lpNorm` with `MemLp`
for finite moments. Use `ofReal_lpNorm` and `lpNorm_eq_integral_norm_rpow_toReal`
to move between the real norm, `eLpNorm` and the integral of the norm power.
For `e.loc.bonds`, `l.loc.tiles/i` and `u.s1415.aproduct` (L2805, L3235–L3239,
L6134–L6141), Mathlib's `ENNReal.lintegral_prod_norm_pow_le` handles the nonnegative
factors, using reciprocal exponents or the translation weights. The bridge for
nonnegative integrands is `integral_eq_lintegral_of_nonneg_ae`.
-/

