module

import KPZ.Proofs.Sec09a.ForecastOne.Lattice
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import KPZ.Proofs.Sec09a.LongFlat.TestMoments
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KPZ.Proofs.Common.Independence

/-!
# Uniform divergence of the size

Step 1 of the proof of Lemma 9.13. The match probability is bounded below
uniformly, and the variance of each test is bounded using the positions and velocities in its list.
-/

public section

open MeasureTheory ProbabilityTheory Bornology
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem indepSlabTests (hξ : IsWhiteNoise ⊤ ξ P) {V : ℕ → Ω → ℝ}
    (hV : ∀ j : ℕ, Measurable[noiseSigma ξ (timeSlab ((j : ℝ) + 1 / 4) (j + 3 / 4))] (V j)) :
    Pairwise fun i j => IndepFun (V i) (V j) P := by
  intro i j hij
  have hd : Disjoint (timeSlab ((i : ℝ) + 1 / 4) (i + 3 / 4))
      (timeSlab ((j : ℝ) + 1 / 4) (j + 3 / 4)) := by
    refine Set.disjoint_left.2 fun p hi hj => ?_
    have hi' : (i : ℝ) + 1 / 4 ≤ p.1 ∧ p.1 ≤ i + 3 / 4 := hi.1
    have hj' : (j : ℝ) + 1 / 4 ≤ p.1 ∧ p.1 ≤ j + 3 / 4 := hj.1
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith only [hi'.2, hj'.1, h']
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith only [hj'.2, hi'.1, h']
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le (KPZ.indep_noiseSigma_of_disjoint hξ hd) (hV i).comap_le (hV
    j).comap_le

private theorem boxCardBound {R : ℝ} (hR : 1 ≤ R) :
    ((latticeBox ⌊R + 1 / 2⌋).card : ℝ) ≤ 16 * R ^ 2 := by
  have hm : (0 : ℤ) ≤ ⌊R + 1 / 2⌋ := Int.floor_nonneg.2 (by linarith)
  have hlo : (0 : ℝ) ≤ 2 * (⌊R + 1 / 2⌋ : ℤ) + 1 := by exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  rw [latticeBoxCard hm]
  calc
    (2 * (⌊R + 1 / 2⌋ : ℤ) + 1 : ℝ) ^ 2 ≤ (4 * R) ^ 2 := by
      exact pow_le_pow_left₀ hlo (by linarith [Int.floor_le (R + 1 / 2)]) 2
    _ = _ := by ring

/-- Step 1, in the form `log(T/2) ≤ K A(T)^5` for integer `T ≥ 4`. -/
theorem logarithmBoundOfLocalTests (htest : LocalTest.Stmt) (htails : SampledPathTails.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T : ℕ, 4 ≤ T →
    Real.log ((T : ℝ) / 2) ≤ K * twoEndedGrowthSize η d v P ξ T ^ 5 := by
  classical
  obtain ⟨C, c, hC, hc, htest⟩ := htest η Cw hCw
  obtain ⟨D, hD, hmatch⟩ := localTestMatchProbability htails
  let a := c * (1 / 2 : ℝ) ^ 4
  let B₀ := C * (32 * D ^ 2) ^ 3
  have ha : 0 < a := by dsimp only [a]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀ / a ^ 2, by positivity, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw T hT
  let F := twoEndedHeight η d v ξ 0 T 0 0
  let A := twoEndedGrowthSize η d v P ξ T
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hTr : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hF : MemLp F 2 P := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le
    le_top Ω P ξ hξ.toIsWhiteNoise 0 T (by linarith) 0 0 2 (by norm_num)
  let I : Set ℝ := Set.Icc 1 (T - 1 : ℝ)
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hI : IsActiveSet I := by
    refine ⟨{I}, ?_, by simp⟩
    intro K hK
    obtain rfl : K = I := Finset.mem_singleton.1 hK
    exact ⟨Set.ordConnected_Icc, isCompact_Icc.isBounded⟩
  have hmass : ∀ᵐ ω ∂P, 0 < mass η d v ξ I 0 T ν ω ∧ mass η d v ξ I 0 T ν ω < ⊤ := by
    filter_upwards [fixedEndpointMass (η := η) hw.d_pos hw.v_pos.le hξ (by linarith : 2 ≤ (T : ℝ))]
      with ω hω
    simpa only [twoEndedMass, zero_add] using And.intro hω.1 hω.2.1
  have hlog : (fun ω => Real.log (mass η d v ξ I 0 T ν ω).toReal) =ᵐ[P] F := by
    filter_upwards [fixedEndpointMass (η := η) hw.d_pos hw.v_pos.le hξ (by linarith : 2 ≤ (T : ℝ))]
      with ω hω
    simpa only [twoEndedMass, zero_add] using hω.2.2
  have hν : endpointSigma ν = ⊥ := MeasurableSpace.comap_const (Measure.dirac (0, 0) : Measure (Plane × Plane))
  have hSingle (j : ℕ) (hj : 1 ≤ j) (hjT : j ≤ T / 2) :
      ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab (j + 1 / 4) (j + 3 / 4))] V ∧
        MemLp V 2 P ∧ (∫ ω, V ω ∂P) = 0 ∧
        variance V P ≤ (B₀ * A ^ 3) * j ∧ a ≤ (∫ ω, F ω * V ω ∂P) := by
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjTr : 2 * (j : ℝ) ≤ T := by
      exact_mod_cast (show 2 * j ≤ T by omega)
    obtain ⟨f, hfm, _, hf⟩ := htest ⊤ le_top Ω P ξ hξ d v hw j
    let R₁ := D * Real.sqrt A * Real.sqrt (2 * j)
    let R₂ := D * Real.sqrt A * Real.sqrt 2
    let L₁ := latticeBox ⌊R₁ + 1 / 2⌋
    let L₂ := latticeBox ⌊R₂ + 1 / 2⌋
    let L := L₁.product L₂
    have hsub : Set.Icc (j : ℝ) (j + 1) ⊆ I := by
      intro u hu
      exact ⟨hjr.trans hu.1, hu.2.trans (by linarith)⟩
    have hsub' : Set.Icc (j : ℝ) (j + 1) ⊆ Set.Icc 0 T := by
      intro u hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hind : Indep (endpointSigma ν ⊔ noiseSigma ξ (timeSlab j (j + 1))ᶜ)
        (noiseSigma ξ (timeSlab j (j + 1))) P := by
      rw [hν, bot_sup_eq]
      exact KPZ.indep_noiseSigma_of_disjoint hξ.toIsWhiteNoise disjoint_compl_left
    let m (_ : Unit) := endpointSigma ν ⊔ noiseSigma ξ (timeSlab (j + 1 / 4) (j + 3 / 4))ᶜ
    have hK : IsRandomFinsetIn P
        (endpointSigma ν ⊔ noiseSigma ξ (timeSlab (j + 1 / 4) (j + 3 / 4))ᶜ)
        (fun _ => L) := by
      intro E
      by_cases he : L = E
      · exact ⟨Set.univ, MeasurableSet.univ, by simp [he]⟩
      · exact ⟨∅, @MeasurableSet.empty Ω (m ()), by simp [he]⟩
    have hc₁ : (L.image Prod.fst).card ≤ L₁.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_product.1 hxy).1
    have hc₂ : (L.image Prod.snd).card ≤ L₂.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_product.1 hxy).2
    have hlocal := hf I 0 T ν inferInstance hI (by linarith) hsub hsub' hind hmass
      (hF.ae_eq hlog.symm) L₁.card L₂.card (fun _ => L) hK (fun _ => hc₁) (fun _ => hc₂)
      (fun _ i _ i' _ hne => ForecastOne.separated hne)
    let V : Ω → ℝ := fun ω => ∑ i ∈ L, (f i ω - ∫ ω', f i ω' ∂P)
    have hVm : Measurable[noiseSigma ξ (timeSlab (j + 1 / 4) (j + 3 / 4))] V :=
      Finset.measurable_sum _ fun i _ => (hfm i).sub_const _
    have hVlp : MemLp V 2 P := (memLp_two_iff_integrable_sq
      (hVm.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl).aestronglyMeasurable).2
      hlocal.2.1
    have hm : m () ≤ mΩ := by
      dsimp only [m]
      rw [hν, bot_sup_eq]
      exact Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
    have hVmean : ∫ ω, V ω ∂P = 0 := by
      rw [← integral_condExp (f := V) hm]
      have hcent : condExp (m ()) P V =ᵐ[P] (fun _ => (0 : ℝ)) := hlocal.2.2.2.1
      rw [integral_congr_ae hcent, integral_zero]
    have hsecond : variance V P ≤ C * L₁.card * (L₂.card : ℝ) ^ 2 := by
      rw [variance_eq_integral hVlp.aemeasurable, hVmean]
      simp only [sub_zero]
      rw [← integral_condExp (f := fun ω => V ω ^ 2) hm]
      exact (integral_mono_ae integrable_condExp (integrable_const _) hlocal.2.2.2.2.1).trans
        (by simp)
    have hR₁ : 1 ≤ R₁ := by
      have hA' := Real.one_le_sqrt.2 hA
      have hj' := Real.one_le_sqrt.2 (show 1 ≤ 2 * (j : ℝ) by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hA') hj'
    have hR₂ : 1 ≤ R₂ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD (Real.one_le_sqrt.2 hA))
        (Real.one_le_sqrt.2 (by norm_num))
    have hL₁ : (L₁.card : ℝ) ≤ 32 * D ^ 2 * A * j := by
      refine (boxCardBound hR₁).trans_eq ?_
      dsimp only [R₁]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ A), Real.sq_sqrt (by positivity)]
      ring
    have hL₂ : (L₂.card : ℝ) ≤ 32 * D ^ 2 * A := by
      refine (boxCardBound hR₂).trans_eq ?_
      dsimp only [R₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ A), Real.sq_sqrt (by norm_num)]
      ring
    have hcov := hlocal.2.2.2.2.2
    have hcongr : (fun ω => V ω * Real.log (mass η d v ξ I 0 T ν ω).toReal) =ᵐ[P]
        fun ω => V ω * F ω := hlog.mono fun ω hω => congrArg (V ω * ·) hω
    rw [integral_congr_ae hcongr] at hcov
    have hp := hmatch η d v hw.d_pos hw.v_pos Ω P ξ hξ T j hjr hjTr
    change 1 / 2 ≤ (sampledLaw η d v P ξ I 0 T ν).real _ at hp
    refine ⟨V, hVm, hVlp, hVmean, hsecond.trans ?_, ?_⟩
    · calc
        C * L₁.card * (L₂.card : ℝ) ^ 2 ≤
            C * (32 * D ^ 2 * A * j) * (32 * D ^ 2 * A) ^ 2 := by gcongr
        _ = _ := by dsimp only [B₀]; ring
    · have hmono := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 4) hc.le
      rw [show (fun ω => F ω * V ω) = (fun ω => V ω * F ω) from funext fun _ => mul_comm _ _]
      exact hmono.trans hcov
  let S := Finset.Icc 1 (T / 2)
  have hEach (j : ℕ) :
      ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab (j + 1 / 4) (j + 3 / 4))] V ∧
        (j ∈ S → MemLp V 2 P ∧ (∫ ω, V ω ∂P) = 0 ∧
          variance V P ≤ (B₀ * A ^ 3) * j ∧ a ≤ (∫ ω, F ω * V ω ∂P)) := by
    by_cases hj : j ∈ S
    · obtain ⟨V, hm, hp, hz, hv, hc⟩ := hSingle j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      exact ⟨V, hm, fun _ => ⟨hp, hz, hv, hc⟩⟩
    · exact ⟨fun _ => 0, measurable_const, fun hj' => (hj hj').elim⟩
  choose V hVm hV using hEach
  have hweighted := weightedLocalTestCovariance hF
    (fun j hj => Nat.zero_lt_of_lt (Finset.mem_Icc.1 hj).1) (fun j hj => (hV j hj).1)
    (fun j hj => (hV j hj).2.1) (fun _ _ _ _ hij => indepSlabTests hξ.toIsWhiteNoise hVm hij)
    (fun j hj => (hV j hj).2.2.1) (fun j hj => (hV j hj).2.2.2)
  let H := ∑ j ∈ S, (j : ℝ)⁻¹
  have hHlog : Real.log ((T : ℝ) / 2) ≤ H := by
    have hfloor : ⌊(T : ℝ) / 2⌋₊ = T / 2 := Nat.floor_div_eq_div T 2
    simpa only [hfloor, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, H, S]
      using log_le_harmonic_floor ((T : ℝ) / 2) (by positivity)
  have hH : 0 < H := (Real.log_pos (by linarith)).trans_le hHlog
  have hAvar : Real.sqrt (variance F P) ≤ A := by
    change Real.sqrt (variance F P) ≤ 1 + Real.sqrt (variance F P)
    linarith
  have hweighted' : a * H ≤ A * Real.sqrt (B₀ * A ^ 3 * H) :=
    hweighted.trans (mul_le_mul_of_nonneg_right hAvar (Real.sqrt_nonneg _))
  have hsquare := pow_le_pow_left₀ (mul_nonneg ha.le hH.le) hweighted' 2
  change (a * H) ^ 2 ≤ (A * Real.sqrt (B₀ * A ^ 3 * H)) ^ 2 at hsquare
  rw [mul_pow a, mul_pow A, Real.sq_sqrt (by positivity : 0 ≤ B₀ * A ^ 3 * H)] at hsquare
  have hcancel : a ^ 2 * H ≤ B₀ * A ^ 5 := by
    apply le_of_mul_le_mul_right _ hH
    convert hsquare using 1 <;> ring
  apply hHlog.trans
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos ha)).2 (by linarith only [hcancel])

end KPZ.LongFlat
