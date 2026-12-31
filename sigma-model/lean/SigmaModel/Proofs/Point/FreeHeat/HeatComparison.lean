module

public import SigmaModel.Proofs.Bg.Oper.Heat.HeatSemigroup
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-! A scalar Duhamel bound for PointFreeHeatApprox, L7458–L7463 and survey §3.3.
The forcing need only be bounded at positive times. -/

public section

open scoped InnerProductSpace NNReal
open Filter

namespace SigmaModel.FreeHeat

open Bg Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [CompleteSpace E] in
/-- The generator is symmetric on its graph domain. -/
theorem generator_inner {G : Submodule ℂ (WithLp 2 (E × F))}
    {u v a b : E} (hu : IsGenerator G u a) (hv : IsGenerator G v b) :
    ⟪a, v⟫_ℂ = ⟪u, b⟫_ℂ := by
  obtain ⟨d, hd, ha⟩ := hu
  obtain ⟨e, he, hb⟩ := hv
  calc
    ⟪a, v⟫_ℂ = ⟪d, e⟫_ℂ := ha _ he
    _ = (starRingEnd ℂ) ⟪e, d⟫_ℂ := (inner_conj_symm d e).symm
    _ = (starRingEnd ℂ) ⟪b, u⟫_ℂ := congrArg (starRingEnd ℂ) (hb _ hd).symm
    _ = _ := inner_conj_symm u b

/-- Bounded residual estimate, allowing the initial scalar to have no graph derivative. -/
theorem heat_residual_le {G : Submodule ℂ (WithLp 2 (E × F))}
    [CompleteSpace F] (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (hP : IsFormCalculus G P)
    (u : ℝ → E) (hu : Continuous u) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hres : ∀ s ∈ Set.Ioo 0 t, ∃ a r : E, IsGenerator G (u s) a ∧
      HasDerivAt u (r - a) s ∧ ‖r‖ ≤ M) :
    ‖u t - Spectrum.heat P t (u 0)‖ ≤ t * M := by
  let H := Spectrum.heat P
  obtain ⟨hcont, _, hcontr, _⟩ := SpectrumHeatSemigroup.proof E F G P hP
  have hzero : H 0 = 1 := by
    unfold H Spectrum.heat
    rw [show Spectrum.heatSymbol 0 = fun _ => 1 by funext r; simp [Spectrum.heatSymbol]]
    exact hP.calculus.one
  let v := u t - H t (u 0)
  let k (s : ℝ) := ⟪H (t - s) v, u s⟫_ℂ
  have hk : Continuous k := ((hcont v).comp (continuous_const.sub continuous_id)).inner hu
  have hder (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) t) :
      ∃ b : ℂ, HasDerivAt k b s ∧ ‖b‖ ≤ ‖v‖ * M := by
    obtain ⟨a, r, ha, hdu, hr⟩ := hres s hs
    obtain ⟨d, _, _, _, hb, hdb⟩ := SpectrumSmoothing.proof E F G P hP (t - s) v
      (sub_pos.mpr hs.2)
    let b := P (fun z => (z : ℂ) * Spectrum.heatSymbol (t - s) z) v
    have hH : HasDerivAt (fun y : ℝ => H (t - y) v) b s := by
      have h := hdb.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      simpa [H, b, Function.comp_def] using h
    have hdk := hH.inner ℂ hdu
    change HasDerivAt k (⟪H (t - s) v, r - a⟫_ℂ + ⟪b, u s⟫_ℂ) s at hdk
    rw [inner_sub_right, generator_inner hb ha, sub_add_cancel] at hdk
    refine ⟨_, hdk, (norm_inner_le_norm _ _).trans ?_⟩
    exact mul_le_mul ((H (t - s)).le_opNorm v |>.trans
      (by simpa using mul_le_mul_of_nonneg_right (hcontr (t - s)).2 (norm_nonneg v)))
      hr (norm_nonneg _) (norm_nonneg _)
  choose b hb hbound using hder
  let C : NNReal := ⟨‖v‖ * M, mul_nonneg (norm_nonneg _) hM⟩
  have hLip : LipschitzOnWith C k (Set.Ioo 0 t) :=
    (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => if hx : x ∈ Set.Ioo 0 t then b x hx else 0)
      (fun x hx => by simpa only [dite_eq_left hx] using (hb x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [dite_eq_left hx]
        exact_mod_cast hbound x hx)
  have hc := hLip.closure hk.continuousOn
  rw [closure_Ioo ht.ne] at hc
  have hle := hc.dist_le_mul t (Set.right_mem_Icc.mpr ht.le) 0 (Set.left_mem_Icc.mpr ht.le)
  have hh : IsSelfAdjoint (H t) := (hcontr t).1.isSelfAdjoint
  have hpair : k t - k 0 = ⟪v, v⟫_ℂ := by
    simp only [k, sub_self, sub_zero, hzero, one_apply_eq_self]
    rw [← ContinuousLinearMap.adjoint_inner_right, hh.adjoint_eq, ← inner_sub_right]
  have hnorm : ‖k t - k 0‖ ≤ ‖v‖ * M * t := by
    change dist (k t) (k 0) ≤ (‖v‖ * M) * dist t 0 at hle
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht] using hle
  rw [hpair, inner_self_eq_norm_sq_to_K] at hnorm
  rw [norm_pow] at hnorm
  change ‖((‖v‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hnorm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hnorm
  change ‖v‖ ≤ _
  by_cases hz : ‖v‖ = 0
  · rw [hz]; positivity
  · apply le_of_mul_le_mul_left (a := ‖v‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith [hnorm]

end SigmaModel.FreeHeat

