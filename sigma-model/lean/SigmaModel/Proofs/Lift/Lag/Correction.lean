module

public import SigmaModel.Proofs.Lift.Lag.EdgeWeights
public import SigmaModel.Proofs.Lift.Lag.MixedNorm
public import SigmaModel.Proofs.Lift.Lag.Duhamel
public import SigmaModel.Proofs.Lift.Lag.Field

/-! The mixed-norm bounds for one-step corrections (L4258, L4274, L4283). -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModel.LiftLag

open Bg.MixedNorm (squareNorm)

noncomputable section

/-- Convert a finite weighted pointwise majorant to an entrywise norm bound. -/
theorem lpNorm_weighted_sum_le {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    (K : I → ℝ≥0) (z : I → Ω → ℝ)
    (hz : ∀ i, MemLp (z i) (ENNReal.ofReal p) μ)
    (h : ∀ᵐ q ∂μ, ‖f q‖ ≤ ∑ i, (K i : ℝ) * z i q) :
    lpNorm f (ENNReal.ofReal p) μ ≤ ∑ i, (K i : ℝ) * lpNorm (z i) (ENNReal.ofReal p) μ := by
  let F (i : I) : Ω → ℝ := (K i : ℝ) • z i
  have hF (i : I) := (hz i).const_smul (K i : ℝ)
  have hsum : MemLp (∑ i, F i) (ENNReal.ofReal p) μ := by
    rw [show (∑ i, F i) = (fun x => ∑ i, F i x) from
      funext fun x => Finset.sum_apply x Finset.univ F]
    exact memLp_finsetSum Finset.univ (fun i _ => hF i)
  have hae : ∀ᵐ q ∂μ, ‖f q‖ ≤ ‖(∑ i, F i) q‖ := by
    filter_upwards [h] with q hq
    exact hq.trans (by
      simp only [Finset.sum_apply, F, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      exact le_abs_self _)
  calc
    _ ≤ lpNorm (∑ i, F i) (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hsum.eLpNorm_ne_top (eLpNorm_mono_ae hf hae)
    _ ≤ ∑ i, lpNorm (F i) (ENNReal.ofReal p) μ :=
      lpNorm_sum_le (fun i _ => hF i) (by simpa using hp)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [F, lpNorm_const_smul]

/-- Weighted edge Schur with separate moments for the leading and rare-event terms. -/
theorem weighted_edge_bound {Ω I J E F : Type} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {p q : ℝ} (hp : 1 ≤ p)
    (K : J → I → ℝ≥0) (f : I → Ω → E) (v : J → Ω → F) (z : J → Ω → ℝ)
    {r c A B t : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hrow : ∀ j, ∑ i, (K j i : ℝ) ≤ r) (hcol : ∀ i, ∑ j, (K j i : ℝ) ≤ c)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hmem : ∀ j i, MemLp (fun ω => z j ω * ‖f i ω‖) (ENNReal.ofReal p) μ)
    (hz : ∀ j i, lpNorm (fun ω => z j ω * ‖f i ω‖) (ENNReal.ofReal p) μ ≤
      A * lpNorm (f i) (ENNReal.ofReal p) μ + B * lpNorm (f i) (ENNReal.ofReal q) μ)
    (hpt : ∀ j ω, ‖v j ω‖ ≤ t * z j ω * ∑ i, (K j i : ℝ) * ‖f i ω‖) :
    squareNorm μ p v ≤ t * Real.sqrt (r*c) *
      (A * squareNorm μ p f + B * squareNorm μ q f) := by
  have hb (j : J) : lpNorm (v j) (ENNReal.ofReal p) μ ≤
      ∑ i, (K j i : ℝ) * ((t*A) * lpNorm (f i) (ENNReal.ofReal p) μ +
        (t*B) * lpNorm (f i) (ENNReal.ofReal q) μ) := by
    let u (i : I) : Ω → ℝ := t • (fun ω => z j ω * ‖f i ω‖)
    have hu (i : I) := (hmem j i).const_smul t
    refine (lpNorm_weighted_sum_le hp (hv j) (K j) u hu (ae_of_all _ fun ω => ?_)).trans ?_
    · refine (hpt j ω).trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [u, Pi.smul_apply, smul_eq_mul]
      ring
    · apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (K j i).coe_nonneg
      rw [show lpNorm (u i) (ENNReal.ofReal p) μ =
          t * lpNorm (fun ω => z j ω * ‖f i ω‖) (ENNReal.ofReal p) μ by
        simp [u, lpNorm_const_smul, abs_of_nonneg ht]]
      calc
        _ ≤ t * (A * lpNorm (f i) (ENNReal.ofReal p) μ +
            B * lpNorm (f i) (ENNReal.ofReal q) μ) := mul_le_mul_of_nonneg_left (hz j i) ht
        _ = _ := by ring
  refine (schur_two_moments μ p q K f v hr (mul_nonneg ht hA)
    (mul_nonneg ht hB) hrow hcol hb).trans_eq ?_
  ring

/-- Real-norm version of a two-moment ENNReal estimate. -/
theorem two_moment_toReal {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p q A B : ℝ} {f : Ω → E} {g : Ω → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfq : MemLp f (ENNReal.ofReal q) μ)
    (h : eLpNorm g (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal A * eLpNorm (fun ω => ‖f ω‖) (ENNReal.ofReal p) μ +
      ENNReal.ofReal B * eLpNorm (fun ω => ‖f ω‖) (ENNReal.ofReal q) μ) :
    lpNorm g (ENNReal.ofReal p) μ ≤ A * lpNorm f (ENNReal.ofReal p) μ +
      B * lpNorm f (ENNReal.ofReal q) μ := by
  have hp' : eLpNorm (fun ω => ‖f ω‖) (ENNReal.ofReal p) μ =
      eLpNorm f (ENNReal.ofReal p) μ := eLpNorm_norm f hf.aestronglyMeasurable
  have hq' : eLpNorm (fun ω => ‖f ω‖) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal q) μ := eLpNorm_norm f hfq.aestronglyMeasurable
  rw [hp', hq'] at h
  have h₁ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
    (a := ENNReal.ofReal A)
  have h₂ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfq.eLpNorm_ne_top
    (a := ENNReal.ofReal B)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) h
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB] at ht
  simpa only [toReal_eLpNorm] using ht

end

end SigmaModel.LiftLag
