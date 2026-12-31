module

public import SigmaModel.Proofs.Pin.SourceModerate.Calculus
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! Ambient rotation derivatives of the uncut coefficient, as used before clipping in L4411. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore Filter
open scoped Topology

noncomputable section

open Classical in
/-- The differential in one fixed plane at one joint site. -/
def ambientRotation {I : Type} [Fintype I] {n : ℕ} (a : LiftLabel I n)
    (f : (I → Amb n) → ℝ) (u : I → Amb n) : ℝ :=
  fderiv ℝ f u (siteGenerator a.1 (planeGenerator a.2) u)

private theorem siteGenerator_bound {I : Type} [Fintype I] {n : ℕ}
    (a : LiftLabel I n) :
    ‖(by classical exact siteGenerator a.1 (planeGenerator a.2))‖ ≤
      ‖planeGenerator a.2‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i = a.1
  · subst i
    simpa [siteGenerator, ContinuousLinearMap.single_apply] using
      ((planeGenerator a.2).le_opNorm (u a.1)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u a.1) (norm_nonneg _))
  · simp [siteGenerator, ContinuousLinearMap.single_apply, hi]
    positivity

/-- One rotation costs one ambient derivative and a constant uniform in the number of sites. -/
theorem ambientRotation_jet (n r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {I : Type} [Fintype I] (a : LiftLabel I n)
      (f : (I → Amb n) → ℝ) (q : Config I n) {B : ℝ},
      LiftFlatScore.JetAt (r+1) f (ambientConfig q) B →
      LiftFlatScore.JetAt r (ambientRotation a f) (ambientConfig q) (C*B) := by
  classical
  let P := 1 + ∑ a : RotPlane n, ‖planeGenerator a‖
  have hP : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨2^r * P, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hP, ?_⟩
  intro I _ a f q B hf
  let A := siteGenerator a.1 (planeGenerator a.2)
  have hA : ‖A‖ ≤ P := (siteGenerator_bound a).trans
    ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a.2)).trans (by
      dsimp [P]; linarith))
  have hq : ‖ambientConfig q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => by simp [ambientConfig]
  have hv := jet_linear_at r A (ambientConfig q) hA
    ((A.le_opNorm _).trans ((mul_le_mul hA hq (norm_nonneg _) (by linarith)).trans_eq
      (mul_one P)))
  have h := jet_apply (jet_fderiv hf) hv
  refine h.mono ?_
  ring_nf
  exact le_rfl

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

private theorem curve_trace {I : Type} [Fintype I]
    (γ : ℝ → Config I n) (q : Config I n) (v : I → Amb n)
    (f : (I → Amb n) → ℝ) (F : Config I n → ℝ)
    (hγ : γ 0 = q) (hd : HasDerivAt (fun t => ambientConfig (γ t)) v 0)
    (hf : DifferentiableAt ℝ f (ambientConfig q))
    (he : ∀ᶠ p in 𝓝 q, f (ambientConfig p) = F p) :
    HasDerivAt (fun t => F (γ t)) (fderiv ℝ f (ambientConfig q) v) 0 := by
  have ht : Tendsto γ (𝓝 0) (𝓝 q) := by
    rw [← hγ]
    apply tendsto_pi_nhds.mpr
    intro i
    apply (tendsto_subtype_rng).mpr
    exact ((continuous_apply i).continuousAt.tendsto.comp hd.continuousAt.tendsto)
  have hh : HasFDerivAt f (fderiv ℝ f (ambientConfig q)) (ambientConfig (γ 0)) := by
    rw [hγ]
    exact hf.hasFDerivAt
  have he' : (fun p => f (ambientConfig p)) =ᶠ[𝓝 q] F := he
  exact (hh.comp_hasDerivAt 0 hd).congr_of_eventuallyEq (he'.comp_tendsto ht).symm

/-- Input rotation at fixed output, computed using an ambient germ on the joint carrier. -/
theorem basis_left_trace (a : LiftLabel X n) (q : Config X n) (V : Config Y n)
    (f : (X ⊕ Y → Amb n) → ℝ) (F : Config X n → Config Y n → ℝ)
    (hf : DifferentiableAt ℝ f (ambientConfig (Sum.elim q V)))
    (he : ∀ᶠ p in 𝓝 (Sum.elim q V), f (ambientConfig p) = F (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    liftBasisDeriv a (fun q' => F q' V) q =
      ambientRotation (Sum.inl a.1, a.2) f (ambientConfig (Sum.elim q V)) := by
  classical
  let R := planeGenerator a.2
  let γ t := Sum.elim (LocScore.siteCurve a.1 R q t) V
  have hγ : γ 0 = Sum.elim q V := by
    dsimp only [γ]
    rw [show LocScore.siteCurve a.1 R q 0 = q from
      LocScore.siteCurve_zero a.1 (Harmonics.plane_skew a.2) q]
  have hd : HasDerivAt (fun t => ambientConfig (γ t))
      (@siteGenerator (X ⊕ Y) _ (Classical.decEq _) _ (Sum.inl a.1) R
        (ambientConfig (Sum.elim q V))) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i with
    | inl x =>
      by_cases hx : x = a.1 <;>
        simpa [γ, R, ambientConfig, siteGenerator, ContinuousLinearMap.single_apply,
          Pi.single_apply, hx] using
          LocScore.hasDerivAt_siteCurve a.1 (Harmonics.plane_skew a.2) q x
    | inr y =>
      simpa [γ, ambientConfig, siteGenerator, ContinuousLinearMap.single_apply] using
        (hasDerivAt_const (x := (0 : ℝ)) (V y : Amb n))
  have h := curve_trace γ _ _ f (fun p => F (p ∘ Sum.inl) (p ∘ Sum.inr)) hγ hd hf he
  apply LocScore.wordDeriv_singleton
  simpa [γ, Function.comp_def, ambientRotation, R] using h

/-- Output rotation at fixed input, computed using an ambient germ on the joint carrier. -/
theorem basis_right_trace (a : LiftLabel Y n) (q : Config X n) (V : Config Y n)
    (f : (X ⊕ Y → Amb n) → ℝ) (F : Config X n → Config Y n → ℝ)
    (hf : DifferentiableAt ℝ f (ambientConfig (Sum.elim q V)))
    (he : ∀ᶠ p in 𝓝 (Sum.elim q V), f (ambientConfig p) = F (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    liftBasisDeriv a (F q) V =
      ambientRotation (Sum.inr a.1, a.2) f (ambientConfig (Sum.elim q V)) := by
  classical
  let R := planeGenerator a.2
  let γ t := Sum.elim q (LocScore.siteCurve a.1 R V t)
  have hγ : γ 0 = Sum.elim q V := by
    dsimp only [γ]
    rw [show LocScore.siteCurve a.1 R V 0 = V from
      LocScore.siteCurve_zero a.1 (Harmonics.plane_skew a.2) V]
  have hd : HasDerivAt (fun t => ambientConfig (γ t))
      (@siteGenerator (X ⊕ Y) _ (Classical.decEq _) _ (Sum.inr a.1) R
        (ambientConfig (Sum.elim q V))) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i with
    | inl x =>
      simpa [γ, ambientConfig, siteGenerator, ContinuousLinearMap.single_apply] using
        (hasDerivAt_const (x := (0 : ℝ)) (q x : Amb n))
    | inr y =>
      by_cases hy : y = a.1 <;>
        simpa [γ, R, ambientConfig, siteGenerator, ContinuousLinearMap.single_apply,
          Pi.single_apply, hy] using
          LocScore.hasDerivAt_siteCurve a.1 (Harmonics.plane_skew a.2) V y
  have h := curve_trace γ _ _ f (fun p => F (p ∘ Sum.inl) (p ∘ Sum.inr)) hγ hd hf he
  apply LocScore.wordDeriv_singleton
  simpa [γ, Function.comp_def, ambientRotation, R] using h

end

end SigmaModel.PinSourceModerateProof
