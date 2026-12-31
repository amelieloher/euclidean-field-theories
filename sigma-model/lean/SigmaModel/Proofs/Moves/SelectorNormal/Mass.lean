module

public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Jet bounds of an integral over marks (P2:L1760, the bound for the mass m_j of L1752)

If the integrands have jet bounds on unit configurations which are uniform in the mark, their
integral against a probability law is smooth and keeps the bounds. The derivatives are taken under
the integral on the set of fields with all lengths above 1/2, and homogeneity gives the whole chart.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactSelectorNormalization

variable {X : Type*} [Fintype X] {n : ℕ}

/-- Fields with every length above one half. -/
private def longFields (X : Type*) (n : ℕ) : Set (X → Amb n) := {v | ∀ x, 1 / 2 < ‖v x‖}

private theorem isOpen_longFields : IsOpen (longFields X n) := by
  have h : longFields X n = ⋂ x, {v : X → Amb n | 1 / 2 < ‖v x‖} := by
    ext v
    simp [longFields]
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (continuous_apply x).norm

omit [Fintype X] in
private theorem longFields_ne_zero {v : X → Amb n} (hv : v ∈ longFields X n) (x : X) : v x ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) (hv x))

omit [Fintype X] in
private theorem longFields_subset : longFields X n ⊆ ambientChart (univ : Set (Config X n)) :=
  fun _ hv => ⟨longFields_ne_zero hv, trivial⟩

omit [Fintype X] in
private theorem coe_mem_longFields (q : Config X n) :
    (fun x => (q x : Amb n)) ∈ longFields X n := fun x => by
  rw [norm_eq_of_mem_sphere (q x)]
  norm_num

/-- A jet bound on unit configurations gives one on long fields. -/
private theorem jet_le_long {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Config X n → E) (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart univ))
    {m : ℕ} {D : ℝ}
    (hD : ∀ q : Config X n,
      ‖iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))‖ ≤ D)
    {v : X → Amb n} (hv : v ∈ longFields X n) :
    ‖iteratedFDeriv ℝ m (normalizedExtension U) v‖ ≤ 2 ^ m * D := by
  obtain ⟨q, -, he⟩ := CompactLocalCentres.iteratedFDeriv_normalizedExtension_at U univ isOpen_univ
    hU v (longFields_subset hv) m
  have hs : ‖(CompactLocalCentres.scaleSites (fun x => ‖v x‖⁻¹) :
      (X → Amb n) →L[ℝ] (X → Amb n))‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [CompactLocalCentres.scaleSites_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have h2 : ‖v x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_trans (by norm_num) (hv x)) (by norm_num)]
      exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).le.trans (hv x).le
    exact mul_le_mul h2 (norm_le_pi_norm w x) (norm_nonneg _) (by norm_num)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD q)
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm (2 ^ m)]
  exact mul_le_mul (hD q) (pow_le_pow_left₀ (norm_nonneg _) hs m)
    (pow_nonneg (norm_nonneg _) _) hD0

/-- Differentiation under the integral over marks: jet bounds which are uniform in the mark pass
to the average. -/
theorem smoothBound_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (w : Ω → Config X n → ℝ) (hmeas : ∀ q, Measurable fun z => w z q)
    (hw : ∀ k : ℕ, ∃ D : ℝ, ∀ z, smoothBound (w z) k D) (k : ℕ) (B : ℝ)
    (hB : ∀ z, smoothBound (w z) k B) :
    smoothBound (fun q => ∫ z, w z q ∂ν) k B := by
  set F : (X → Amb n) → Ω → ℝ := fun v z => normalizedExtension (w z) v with hF
  have hmean : normalizedExtension (fun q => ∫ z, w z q ∂ν) = fun v => ∫ z, F v z ∂ν := by
    funext v
    simp only [hF, normalizedExtension]
    split_ifs
    · rfl
    · rw [integral_zero]
  have hsm : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (F · z) (ambientChart univ) := fun z => (hB z).1
  have hFm : ∀ v ∈ longFields X n, AEStronglyMeasurable (F v) ν := by
    intro v hv
    have he : F v = fun z => w z (fun x => unitSpin (v x) (longFields_ne_zero hv x)) := by
      funext z
      exact dite_eq_left (longFields_ne_zero hv)
    rw [he]
    exact (hmeas _).aestronglyMeasurable
  have hint : ∀ m : ℕ, ContDiffOn ℝ m (fun v => ∫ z, F v z ∂ν) (longFields X n) ∧
      ∀ v ∈ longFields X n,
        iteratedFDeriv ℝ m (fun v => ∫ z, F v z ∂ν) v = ∫ z, iteratedFDeriv ℝ m (F · z) v ∂ν := by
    intro m
    obtain ⟨D, hD⟩ := hw m
    have hs : ∀ᵐ z ∂ν, ContDiffOn ℝ m (F · z) (longFields X n) :=
      Filter.Eventually.of_forall fun z =>
        ((hsm z).mono longFields_subset).of_le (by exact_mod_cast le_top)
    have hdom : ∀ᵐ z ∂ν, ContDiffOn ℝ m (F · z) (longFields X n) ∧
        ∀ v ∈ longFields X n, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (F · z) v‖ ≤ 2 ^ m * max D 0 := by
      refine hs.mono fun z hz => ⟨hz, fun v hv j hj => ?_⟩
      refine (jet_le_long (w z) (hsm z) (D := max D 0)
        (fun q => ((hD z).2 q j hj).trans (le_max_left _ _)) hv).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (le_max_right _ _)
    have hm := Bg.IteratedFDerivMeasurable.proof ν m (longFields X n) F isOpen_longFields hFm hs
    obtain ⟨h1, h2⟩ := Bg.ParametricIntegralJet.proof ν m (longFields X n) F
      (fun _ => 2 ^ m * max D 0) isOpen_longFields (integrable_const _) hm hdom
    exact ⟨h1, fun v hv => ((h2 v hv).1 m le_rfl).2⟩
  have hlong : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => ∫ z, F v z ∂ν) (longFields X n) :=
    contDiffOn_infty.mpr fun m => (hint m).1
  rw [smoothBound, hmean]
  refine ⟨?_, fun q j hj => ?_⟩
  · let h : (X → Amb n) → (X → Amb n) := fun v x => ‖v x‖⁻¹ • v x
    have hh : ContDiffOn ℝ (⊤ : ℕ∞) h (ambientChart (univ : Set (Config X n))) := by
      intro v hv
      obtain ⟨hnz, -⟩ := hv
      refine (contDiffAt_pi.mpr fun x => ?_).contDiffWithinAt
      have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : X → Amb n => v x) v :=
        (contDiff_apply ℝ (Amb n) x).contDiffAt
      exact ((hx.norm ℝ (hnz x)).inv (norm_ne_zero_iff.mpr (hnz x))).smul hx
    have hmaps : MapsTo h (ambientChart (univ : Set (Config X n))) (longFields X n) := by
      intro v hv x
      obtain ⟨hnz, -⟩ := hv
      simp only [h, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz x))]
      norm_num
    refine (hlong.comp hh hmaps).congr fun v hv => ?_
    obtain ⟨hnz, -⟩ := hv
    simp only [Function.comp_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (CompactLocalCentres.normalizedExtension_pos_scale (w z) v _
        fun x => inv_pos.mpr (norm_pos_iff.mpr (hnz x))).symm)
  · rw [(hint j).2 _ (coe_mem_longFields q)]
    refine (norm_integral_le_of_norm_le_const (C := B)
      (Filter.Eventually.of_forall fun z => (hB z).2 q j hj)).trans_eq ?_
    simp

end SigmaModel.CompactSelectorNormalization
