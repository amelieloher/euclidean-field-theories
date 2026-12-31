module

public import SigmaModel.Statements.Exp.WeightContinuity
public import SigmaModel.Statements.Exp.Local
import SigmaModel.Proofs.Exp.WeightMixed.SampleShift
import SigmaModel.Proofs.Exp.Invariant.Sample
import SigmaModel.Proofs.Exp.ReferenceWindows.Scales

/-! # WeightMixedDomain (L7080–L7092)



-/

public section

open MeasureTheory

namespace SigmaModel

/-- The uniform integrand bound also controls the mixed integral after a measurable
translation of the Gaussian variables. -/
theorem WeightMixedDomain.proof_of (h : IntegrandBounded.Stmt) : WeightMixedDomain.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := h n Cl hn hCl
  refine ⟨max L₀ 1, P₀, fun L hL σ U a _ => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ U
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K₁, hK₁, h⟩ := h Kc hKc
  refine ⟨K₁, hK₁, fun K hK P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨max H₀ 2, lt_max_of_lt_right one_lt_two, ?_⟩
  intro H hH k hk G G' _ _ g T T' C τ hτ
  refine ⟨1, one_pos, ?_⟩
  intro X X' hg hX hX' hnear 𝕜 _ F Kf δ κ Y Y' hY hY' hv V hV B m' σ'
  have hL' : 1 ≤ L := (le_max_right _ _).trans hL
  have hH' : 1 ≤ H := one_le_two.trans ((le_max_right _ _).trans hH)
  have hheight : 0 < stepH n L H k :=
    ExpReferenceWindows.height_pos (ExpReferenceWindows.gamma_nonneg hn hL') hH'
  have hb : 0 < X.b := (half_pos hheight).trans_le hX.strength.1
  have hε : X.eps ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hb)).ne'
  have hYr : Y.IsRegular 8 K₁ δ κ true :=
    { hY with long := hY.long.mono (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)) }
  have key := h H ((le_max_left _ _).trans hH) k hk X hX 𝕜 G G' Y 8 δ κ rfl hYr
  obtain ⟨O', S', a', rfl⟩ : ∃ O' S' a', X' = { X with O := O', S := S', poly := a' } :=
    ⟨_, _, _, hnear.same⟩
  obtain ⟨hmeas, M, hM⟩ := key C B V (Y'.choice B m' σ') hv subset_rfl hV
  let shift (p : Config (Y.fixed B m') n × (Y.free B m' × Fin n → ℝ)) :
      Config (Y.fixed B m') n × (Y.free B m' × Fin n → ℝ) :=
    (p.1, fun j => p.2 j + X.eps⁻¹ *
      (Y'.mu ⟨B, m', V, Y.withFixed B m' V p.1⟩ j.1 -
        Y.mu ⟨B, m', V, Y.withFixed B m' V p.1⟩ j.1) j.2)
  have hs : Measurable shift := by
    refine measurable_fst.prodMk (Measurable.of_eval fun j => ?_)
    have hf : Measurable (fun p : Config (Y.fixed B m') n × (Y.free B m' × Fin n → ℝ) =>
        Y.withFixed B m' V p.1) :=
      ExpInvariant.measurable_withFixed Y B m' measurable_const measurable_fst
    have h1 := ExpInvariant.measurable_mu Y' B m' (V := fun _ => V) hf measurable_const (j.1 : G)
    have h2 := ExpInvariant.measurable_mu Y B m' (V := fun _ => V) hf measurable_const (j.1 : G)
    have h3 : Measurable fun v : Amb n => v j.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j.2).continuous.measurable
    exact ((measurable_pi_apply j).comp measurable_snd).add ((h3.comp (h1.sub h2)).const_mul _)
  have hcomp := hmeas.comp hs
  have hfun : (fun p : Config (Y'.fixed B m') n × (Y'.free B m' × Fin n → ℝ) =>
      Y.integrand B C V (Y'.choice B m' σ') (Y'.sample B m' V p.1 p.2)) =
      (fun p : Config (Y.fixed B m') n × (Y.free B m' × Fin n → ℝ) =>
        Y.integrand B C V (Y'.choice B m' σ') (Y.sample B m' V p.1 p.2)) ∘ shift := by
    funext p
    exact congrArg (Y.integrand B C V (Y'.choice B m' σ'))
      (WeightMixedDomain.sample_eq_shift X O' S' a' T T' F Kf hε B m' V p.1 p.2)
  have : IsProbabilityMeasure (Y'.noise n B m') := ExpInvariant.probability_noise Y' B m'
  have : IsProbabilityMeasure (productUnif (Y'.fixed B m') n) := by
    have := isProbabilityMeasure_sphUnif (show 0 < n by omega)
    unfold productUnif
    infer_instance
  rw [hfun]
  exact Integrable.of_bound hcomp.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => hM _)

end SigmaModel
