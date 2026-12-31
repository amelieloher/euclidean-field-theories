module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Torus.Torus13

/-!
# YMFlow.Lib.Critical.Critical11

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Lift.Lat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open YMFlow

theorem summable_exp_link {a : ℝ} (ha : 0 < a) (y : Pt ℤ) :
    Summable fun e : Link ℤ => Real.exp (-(a * (pdist e.1 y : ℝ))) := by
  have h := Summable.mul_of_nonneg (YMFlow.Lib.Series.summable_exp_pt ha)
    (Summable.of_finite (f := fun _ : Dir => (1 : ℝ)))
    (fun x => (Real.exp_pos _).le) (fun _ => zero_le_one)
  have h0 : Summable fun e : Link ℤ => Real.exp (-(a * (pdist e.1 0 : ℝ))) := by simpa using h
  rw [← (YMFlow.Lib.Torus.shE y).summable_iff]
  refine h0.congr fun e => ?_
  simp only [YMFlow.Lib.Torus.shE, Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Equiv.coe_addRight, pdist_add_self]

theorem tsum_exp_link_shift {a : ℝ} (y : Pt ℤ) :
    ∑' e : Link ℤ, Real.exp (-(a * (pdist e.1 y : ℝ))) =
      ∑' e : Link ℤ, Real.exp (-(a * (pdist e.1 0 : ℝ))) := by
  rw [← (YMFlow.Lib.Torus.shE y).tsum_eq]
  refine tsum_congr fun e => ?_
  simp only [YMFlow.Lib.Torus.shE, Equiv.prodCongr_apply, Prod.map_fst, Equiv.coe_addRight,
    pdist_add_self]

end YMFlow.Lib.Critical
