module

public import Phi44.Proofs.P1.W2.CellPhase
import Mathlib.MeasureTheory.Function.Floor

/-! The finite cell partition and its Fourier identity, paper lines 3381–3385 and 3413–3421. -/

public noncomputable section

open MeasureTheory Set

namespace Phi44.Proofs.W2

local notation "Space" => Fin 4 → ℝ

private def cellIndex (R : ℝ) (x : Space) : Site := fun i => ⌊R * x i⌋

private theorem measurable_cellIndex (R : ℝ) : Measurable (cellIndex R) :=
  Measurable.of_eval fun i => by
    change Measurable (fun x : Space => ⌊R * x i⌋)
    exact ((measurable_const.mul (measurable_pi_apply i) :
      Measurable (fun x : Space => R * x i))).floor

private theorem finiteCells {K : Set Space} (hK : IsCompact K) (R : ℝ) :
    ∃ S : Finset Site, ∀ x ∈ K, cellIndex R x ∈ S := by
  obtain ⟨M, _, hM⟩ := hK.isBounded.exists_pos_norm_lt
  let D : Set Site := {y | ∀ i, y i ∈ Set.Icc ⌊-(|R| * M)⌋ ⌊|R| * M⌋}
  have hD : D.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine ⟨hD.toFinset, fun x hx => hD.mem_toFinset.mpr fun i => ?_⟩
  have h : |R * x i| ≤ |R| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans (hM x hx).le) (abs_nonneg _)
  exact ⟨Int.floor_le_floor (abs_le.mp h).1, Int.floor_le_floor (abs_le.mp h).2⟩

private theorem integral_cells {𝕜 : Type*} [RCLike 𝕜] {f : Space → 𝕜}
    (hf : Integrable f) (R : ℝ) (S : Finset Site)
    (hS : ∀ x, f x ≠ 0 → cellIndex R x ∈ S) (a : Site → 𝕜) :
    Integrable (fun x => a (cellIndex R x) * f x) ∧
    (∫ x, a (cellIndex R x) * f x) =
      ∑ y ∈ S, a y * ∫ x in cellIndex R ⁻¹' {y}, f x := by
  classical
  let B (y : Site) := cellIndex R ⁻¹' {y}
  have hm (y : Site) : MeasurableSet (B y) :=
    measurable_cellIndex R (measurableSet_singleton y)
  have he : (fun x => a (cellIndex R x) * f x) =
      fun x => ∑ y ∈ S, (B y).indicator (fun z => a y * f z) x := by
    funext x
    by_cases hx : f x = 0
    · simp [hx, Set.indicator_apply]
    have hi := hS x hx
    rw [Finset.sum_eq_single_of_mem _ hi]
    · rw [indicator_of_mem (by rfl : x ∈ B (cellIndex R x))]
    · intro y _ hy
      exact indicator_of_notMem (fun h => hy h.symm) _
  have hi (y : Site) : Integrable ((B y).indicator (fun z => a y * f z)) :=
    (hf.const_mul _).indicator (hm y)
  rw [he, integral_finsetSum _ (fun y _ => hi y)]
  refine ⟨integrable_finsetSum _ (fun y _ => hi y), Finset.sum_congr rfl fun y _ => ?_⟩
  rw [integral_indicator (hm y), integral_const_mul]

private theorem phase_identity (R : ℝ) (p x : Space) :
    momentumDot p (cellIndex R x) =
      ∑ i, p i * (R * x i) - ∑ i, p i * Int.fract (R * x i) := by
  unfold momentumDot cellIndex Int.fract
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Finite cell integration for compactly supported integrable functions.
The same cells represent every field pairing and every Fourier frequency. -/
theorem exists_cellIntegral (R : ℝ) {f : Space → ℂ}
    (hf : Integrable f) (hc : HasCompactSupport f) :
    ∃ S : Finset Site, ∃ v : Site → ℂ,
      (∀ a : Site → ℂ, Integrable (fun x => a (fun i => ⌊R * x i⌋) * f x) ∧
        (∫ x, a (fun i => ⌊R * x i⌋) * f x) = ∑ y ∈ S, a y * v y) ∧
      ∀ p : Space,
        (∑ y ∈ S, Complex.exp (-(Complex.I * (momentumDot p y : ℂ))) * v y) =
          ∫ x, Complex.exp (-(Complex.I * ((∑ i, p i * (R * x i) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((∑ i, p i * Int.fract (R * x i) : ℝ) : ℂ)) * f x := by
  obtain ⟨S, hS⟩ := finiteCells hc R
  let v (y : Site) := ∫ x in cellIndex R ⁻¹' {y}, f x
  have hs : ∀ x, f x ≠ 0 → cellIndex R x ∈ S :=
    fun x hx => hS x (subset_tsupport _ hx)
  refine ⟨S, v, fun a => integral_cells hf R S hs a, fun p => ?_⟩
  rw [← (integral_cells hf R S hs (fun y => Complex.exp (-(Complex.I * (momentumDot p y : ℂ))))).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Complex.exp_add, phase_identity, Complex.ofReal_sub]
  congr 2
  ring

/-- The real cell weights of a bump give its rescaled field pairing and
approximate its Fourier transform with the error of paper line 3421. -/
theorem exists_realCellWeights {R : ℝ} (hR : 0 < R) {u : Space → ℝ}
    (hu : Integrable u) (hc : HasCompactSupport u) :
    ∃ v : Site →₀ ℝ,
      (∀ φ : Field, Integrable (fun x => rescaledField R φ x * u x) ∧
        (∫ x, rescaledField R φ x * u x) = finsuppPairing v φ) ∧
      ∀ q : Space,
        ‖(R⁻¹ : ℝ) • latticeFourier v (fun i => q i / R) - fourierR4 u q‖ ≤
          (2 * euclidNorm q / R) * ∫ x, |u x| := by
  classical
  obtain ⟨S, hS⟩ := finiteCells hc R
  let w (y : Site) := ∫ x in cellIndex R ⁻¹' {y}, u x
  let v : Site →₀ ℝ := Finsupp.onFinset S (fun y => R * w y) fun y hy => by
    by_contra hn
    have hz : ∀ x ∈ cellIndex R ⁻¹' {y}, u x = 0 := by
      intro x hx
      by_contra hux
      have he : cellIndex R x = y := hx
      exact hn (he ▸ hS x (subset_tsupport _ hux))
    exact hy (by rw [show w y = 0 from setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero])
  have hv (y : Site) : v y = R * w y := rfl
  have hvS : v.support ⊆ S := Finsupp.support_onFinset_subset
  have hs : ∀ x, u x ≠ 0 → cellIndex R x ∈ S :=
    fun x hx => hS x (subset_tsupport _ hx)
  refine ⟨v, fun φ => ?_, fun q => ?_⟩
  · obtain ⟨hi, he⟩ := integral_cells hu R S hs (fun y => R * φ y)
    refine ⟨hi, he.trans ?_⟩
    unfold finsuppPairing Finsupp.sum
    rw [Finset.sum_subset hvS]
    · exact Finset.sum_congr rfl fun y _ => by rw [hv]; ring
    · intro y _ hy
      simp only [Finsupp.notMem_support_iff.mp hy, zero_mul]
  · let p : Space := fun i => q i / R
    let a (y : Site) := Complex.exp (-(Complex.I * (momentumDot p y : ℂ)))
    have hh := integral_cells (Complex.ofRealCLM.integrable_comp hu) R S
      (fun x hx => hs x (fun h => hx (by simp [h]))) a
    have hvf : latticeFourier v p = ∑ y ∈ S, (v y : ℂ) * a y := by
      unfold latticeFourier Finsupp.sum
      refine Finset.sum_subset hvS fun y _ hy => ?_
      simp only [Finsupp.notMem_support_iff.mp hy, Complex.ofReal_zero, zero_mul]
    have hsum : (R⁻¹ : ℝ) • latticeFourier v p =
        ∫ x, a (cellIndex R x) * (u x : ℂ) := by
      rw [hvf, Finset.smul_sum]
      change _ = ∫ x, a (cellIndex R x) * Complex.ofRealCLM (u x)
      rw [hh.2]
      apply Finset.sum_congr rfl
      intro y _
      change (R⁻¹ : ℝ) • ((v y : ℂ) * a y) =
        a y * ∫ x in cellIndex R ⁻¹' {y}, (u x : ℂ)
      have hw : (∫ x in cellIndex R ⁻¹' {y}, (u x : ℂ)) = (w y : ℂ) :=
        integral_ofReal (f := u)
      rw [hv, hw, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hRc, one_mul, mul_comm]
    have hphase (x : Space) : momentumDot p (cellIndex R x) =
        (∑ i, q i * x i) - cellPhase R q x := by
      rw [phase_identity, cellPhase, Finset.sum_div]
      dsimp [p]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by field_simp
      · exact Finset.sum_congr rfl fun i _ => by ring
    change ‖(R⁻¹ : ℝ) • latticeFourier v p - fourierR4 u q‖ ≤ _
    rw [hsum]
    convert (cellFourier_error hR hu q).2 using 3
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [a, fourierIntegrand]
    rw [hphase, Complex.ofReal_sub, mul_sub, neg_sub, sub_eq_add_neg, Complex.exp_add]
    ring

end Phi44.Proofs.W2
