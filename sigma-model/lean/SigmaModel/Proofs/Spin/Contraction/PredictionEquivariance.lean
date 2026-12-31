module

public import SigmaModel.Proofs.Spin.Contraction.LawRotation
public import SigmaModel.Proofs.Spin.Contraction.Continuation
public import SigmaModel.Proofs.Spin.Contraction.FixedPoleTest
public import SigmaModel.Proofs.Spin.Contraction.PotentialCore
import Mathlib.Analysis.Convex.Integral

/-!
# Symmetric traceless range and equivariance of the lifted prediction

L3450. The realized law respects the full orthogonal action and the
output predictor preserves the harmonic tensor subspace.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped Matrix

private theorem integral_mem_symTraceless {X : Type*} [MeasurableSpace X] {n l : ℕ}
    (μ : Measure X) (f : X → Tensor n l) (hf : ∀ z, f z ∈ symTraceless n l) :
    (∫ z, f z ∂μ) ∈ symTraceless n l := by
  by_cases hi : Integrable f μ
  · let P := (symTraceless n l).starProjection
    have he : P (∫ z, f z ∂μ) = ∫ z, f z ∂μ := by
      rw [← P.integral_comp_comm hi]
      apply integral_congr_ae
      exact ae_of_all _ fun z => Submodule.starProjection_eq_self_iff.mpr (hf z)
    rw [← he]
    exact Submodule.starProjection_apply_mem _ _
  · rw [integral_undef hi]
    exact (symTraceless n l).zero_mem

/-- The realized prediction on the lifted output sphere is equivariant,
provided the source is globally extended near the sphere. -/
theorem lifted_prediction_equivariant {L r n l : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (A : ℕ → ℝ) (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b)
    (hσ : 0 < D.σ) (hclip : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (ambientConfig q) = D.action q)
    (ha : ∀ R q, D.action (rotConfig R q) = D.action q)
    (o : Lattice) {S S' : Finset Lattice} (Y : S')
    (f : (S → Amb n) → Tensor n l) (hf : ContDiff ℝ 1 f) (heq : SpinEquivariant f)
    (Q : (S' → Amb n) → Tensor n l)
    (hQ : ∀ V, Q (ambientConfig V) = D.predictOn g o Y f V) :
    SpinEquivariant Q := by
  classical
  let X := spinAux L r
  let atIn (x : S) := (X.per 0).proj (x.1 - g.mat *ᵥ g.index o)
  let atOut (y : X.Grp 1) : S' :=
    let t := g.index o + (X.per 1).lift y
    if h : t ∈ S' then ⟨t, h⟩ else Y
  let pull (q : X.Grp 0 → Amb n) : S → Amb n := fun x => q (atIn x)
  let F (q : Config (X.Grp 0) n) := f (ambientConfig q ∘ atIn)
  let V₀ (V : Config S' n) : Config (X.Grp 1) n := fun y => V (atOut y)
  have hQ' (V : Config S' n) : Q (ambientConfig V) = D.predict g F (V₀ V) := by
    rw [hQ]
    unfold SpinAuxiliary.predictOn
    dsimp only [F, atIn, V₀, X, Function.comp_def]
    congr 1
    funext y
    dsimp only [atOut, X]
    split <;> simp_all
  constructor
  · intro V
    rw [hQ']
    unfold SpinAuxiliary.predict spinChartPredict
    apply integral_mem_symTraceless
    intro z
    exact heq.1 _
  · intro R V
    rw [hQ', hQ']
    have hrot : V₀ (rotConfig R V) = rotConfig R (V₀ V) := rfl
    rw [hrot]
    let hpole : Sph n := rotConfig R (V₀ V) 0
    apply predict_rotate D g R (V₀ V) F (fun q => heq.2 R (fun x => q (atIn x))) (ha R)
      hσ (hclip.trans_lt (by norm_num))
    · let V' := rotConfig R (V₀ V)
      let t := fun z : X.Grp 0 × Fin n → ℝ =>
        (ambientConfig V', ambientClipped D.σ ((V' 0 : Amb n), z))
      have ht : Continuous t := continuous_const.prodMk
        ((ambientClipped_smooth hσ).continuous.comp (continuous_const.prodMk continuous_id))
      have hmem (z : X.Grp 0 × Fin n → ℝ) : t z ∈ potentialCoreDomain D g :=
        potentialCoreCompact_subset_domain D g hn hreg hb (hclip.trans_lt (by norm_num))
          (clipped_core_mem D hσ V' z)
      have H := (potentialCore_smooth D g hn hreg hb hU).continuousOn.comp_continuous ht hmem
      exact (H.congr fun z => corePotential_agrees D g U hUa V' z hσ
        (hclip.trans_lt (by norm_num))).measurable
    · have hpull : ContDiff ℝ 1 pull :=
        contDiff_pi.mpr fun x => contDiff_apply ℝ _ (atIn x)
      obtain ⟨hF, _⟩ := chart_source_bounded hpole hσ hclip (f ∘ pull) (hf.comp hpull)
      change StronglyMeasurable (fun z => (f ∘ pull)
        (ambientConfig (spinChartReadAmbient hpole (spinNoise D.b) D.σ z)))
      exact hF.continuous.stronglyMeasurable

end SigmaModel.SpinContraction
