module

public import KPZ.Proofs.Sec09a.ForecastTwo.Packing
import KPZ.Proofs.Sec09a.ForecastTwo.ListTests
import KPZ.Proofs.Sec09a.ForecastTwo.Regions
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Moments of the middle tests

For Step 3 of the proof of Lemma 9.11, the middle slab is independent of the exterior.
Far-apart tests in one residue class are independent even before the
exterior conditioning, since they use disjoint enlarged disks.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private abbrev Lattice := Fin 2 → ℤ

/-- The spatially local noise region for a confined middle test. -/
@[expose] public def forecastTwo_diskRegion (a b : ℝ) (i : ℕ) (R d : ℝ) (l : Fin 2 → ℤ) :
    Set (ℝ × Plane) :=
  {p | p.1 ∈ Icc (a + 1) (b - 1) ∩ Icc a b ∧
    ‖p.2 - forecastTwo_center i l‖ ≤ R * (2 : ℝ) ^ i + d / 8}

/-- A regional function has the same expectation given independent exterior
noise, and its integral over any exterior event is its mean times that event's mass. -/
public theorem forecastTwo_freeze_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {f : Ω → ℝ} (hf : Measurable[m₁] f) (hi : Integrable f P) :
    (condExp m₂ P f =ᵐ[P] fun _ => ∫ ω, f ω ∂P) ∧
      ∀ A, MeasurableSet[m₂] A → (∫ ω in A, f ω ∂P) = P.real A * ∫ ω, f ω ∂P := by
  let : MeasurableSpace Ω := mΩ
  have he := condExp_indep_eq h₁ h₂ hf.stronglyMeasurable hind
  refine ⟨he, fun A hA => ?_⟩
  rw [← setIntegral_condExp h₂ hi hA,
    integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, smul_eq_mul]

/-- At time `k` tests in disjoint disks of one colour are orthogonal,
also on every event of the past. -/
public theorem forecastTwo_middle_statistics {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (k a b : ℝ) (hk : 0 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (i M : ℕ) (hM : 0 < M) {R d : ℝ} (hd : d ≤ 1) (hm : 2 * R + 1 < (M : ℝ))
    {K : Ω → Finset (Fin 2 → ℤ)} (hK : Measurable[noiseSigma ξ (timeSlab 0 k)] K)
    {n : ℝ} (hcard : ∀ ω, ((K ω).card : ℝ) ≤ n)
    (f : (Fin 2 → ℤ) → Ω → ℝ)
    (hfm : ∀ l, Measurable[noiseSigma ξ (forecastTwo_diskRegion a b i R d l)] (f l))
    (hf01 : ∀ l ω, f l ω = 0 ∨ f l ω = 1) :
    let V (ω : Ω) := ∑ l ∈ K ω, (f l ω - ∫ w, f l w ∂P)
    Measurable[noiseSigma ξ (timeSlab 0 b)] V ∧ MemLp V 2 P ∧
      condExp (noiseSigma ξ (timeSlab 0 k)) P V =ᵐ[P] 0 ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (M : ℝ) ^ 2 * n := by
  intro V
  let m := noiseSigma ξ (timeSlab 0 k)
  let A := timeSlab (a + 1) (b - 1)
  let mA := noiseSigma ξ A
  let Rg := forecastTwo_diskRegion a b i R d
  let : MeasurableSpace Ω := mΩ
  let F (l : Lattice) (ω : Ω) := f l ω - ∫ w, f l w ∂P
  have hrsub (l : Lattice) : Rg l ⊆ A := fun _ h => ⟨h.1.1, mem_univ _⟩
  have hmA : mA ≤ mΩ := Foundations.Regional.noiseSigma_le hξ
  have hmp : m ≤ mΩ := Foundations.Regional.noiseSigma_le hξ
  have hFm (l : Lattice) : Measurable[noiseSigma ξ (Rg l)] (F l) := (hfm l).sub_const _
  have hFA (l : Lattice) : Measurable[mA] (F l) :=
    (hFm l).mono (Foundations.Regional.noiseSigma_mono (hrsub l)) le_rfl
  have hfM (l : Lattice) : Measurable (f l) :=
    (hfm l).mono (Foundations.Regional.noiseSigma_le hξ) le_rfl
  have hf2 (l : Lattice) : MemLp (f l) 2 P := MemLp.of_bound (hfM l).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rcases hf01 l ω with h | h <;> simp [h])
  have hF2 (l : Lattice) : MemLp (F l) 2 P := (hf2 l).sub (memLp_const _)
  have hmean (l : Lattice) : (∫ ω, F l ω ∂P) = 0 := by
    unfold F
    rw [integral_sub ((hf2 l).integrable one_le_two) (integrable_const _), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hβ (l : Lattice) : 0 ≤ (∫ ω, f l ω ∂P) ∧ (∫ ω, f l ω ∂P) ≤ 1 := by
    have H₀ (ω : Ω) : 0 ≤ f l ω := by rcases hf01 l ω with h | h <;> simp [h]
    have H₁ (ω : Ω) : f l ω ≤ (fun _ => (1 : ℝ)) ω := by
      rcases hf01 l ω with h | h <;> simp [h]
    refine ⟨integral_nonneg H₀, ?_⟩
    simpa [Measure.real] using integral_mono ((hf2 l).integrable one_le_two) (integrable_const 1) H₁
  have hbound (l : Lattice) (ω : Ω) : |F l ω| ≤ 1 := by
    apply abs_le.mpr
    change -1 ≤ f l ω - _ ∧ f l ω - _ ≤ 1
    rcases hf01 l ω with h | h <;> constructor <;> linarith only [h, (hβ l).1, (hβ l).2]
  have hmi : Indep mA m P :=
    (forecastTwo_indep_regions hξ (forecastTwo_slab_overlap (a := 0)
      (b := k) (c := a + 1) (d := b - 1) (by linarith))).symm
  have hcent (l : Lattice) (B : Set Ω) (hB : MeasurableSet[m] B) :
      ∫ ω in B, F l ω ∂P = 0 := by
    rw [(forecastTwo_freeze_mean hmA hmp hmi (hFA l) ((hF2 l).integrable one_le_two)).2 B hB,
      hmean, mul_zero]
  have horth (l l' : Lattice) (hne : l ≠ l')
      (hcol : forecastTwo_color M hM l = forecastTwo_color M hM l')
      (B : Set Ω) (hB : MeasurableSet[m] B) :
      (∫ ω in B, F l ω * F l' ω ∂P) = 0 := by
    have hdis : Rg l ∩ Rg l' = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hl, hl'⟩
      exact (Set.disjoint_left.mp (forecastTwo_disjoint_disks i M hM hd hm hne hcol))
        (show p.2 ∈ Metric.closedBall (forecastTwo_center i l) _ from hl.2)
        (show p.2 ∈ Metric.closedBall (forecastTwo_center i l') _ from hl'.2)
    have hInd := forecastTwo_indep_regions (A := Rg l) (B := Rg l') hξ (by rw [hdis]; exact measure_empty)
    have hIndF : IndepFun (F l) (F l') P :=
      (Indep_iff _ _ _).mpr fun A B hA hB => (Indep_iff _ _ _).mp hInd A B
        ((hFm l).comap_le _ hA) ((hFm l').comap_le _ hB)
    have hz : (∫ ω, (F l * F l') ω ∂P) = 0 := by
      rw [hIndF.integral_mul_eq_mul_integral (hF2 l).aestronglyMeasurable (hF2 l').aestronglyMeasurable,
        hmean, zero_mul]
    change (∫ ω in B, (F l * F l') ω ∂P) = 0
    rw [(forecastTwo_freeze_mean hmA hmp hmi ((hFA l).mul (hFA l'))
      ((hF2 l).integrable_mul (hF2 l'))).2 B hB, hz, mul_zero]
  obtain ⟨_, hV2, hV0, hVvar⟩ :=
    forecastTwo_list_test_bounds hmp hK hcard
      (fun l => (hFm l).mono (Foundations.Regional.noiseSigma_le hξ) le_rfl) hbound hcent
      (forecastTwo_color M hM) horth
  have hmb : m ≤ noiseSigma ξ (timeSlab 0 b) := by
    apply Foundations.Regional.noiseSigma_mono
    intro p hp
    exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  have hVB : Measurable[noiseSigma ξ (timeSlab 0 b)] V := by
    let mB := noiseSigma ξ (timeSlab 0 b)
    have hmb' : mA ≤ mB := by
      apply Foundations.Regional.noiseSigma_mono
      intro p hp
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    let : MeasurableSpace Ω := mB
    let Ψ (q : Finset Lattice × Ω) := ∑ l ∈ q.1, F l q.2
    have hΨ : Measurable Ψ := measurable_from_prod_countable_right
      (fun Q => Finset.measurable_sum Q (fun l _ => (hFA l).mono hmb' le_rfl))
    exact hΨ.comp ((hK.mono hmb le_rfl).prodMk measurable_id)
  refine ⟨hVB, hV2, hV0, ?_⟩
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow] using hVvar

end KPZ
