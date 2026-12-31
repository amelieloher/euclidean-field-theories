module

public import KPZ.Proofs.Sec10.Localisation.Free
public import KPZ.Statements.Sec10.Stationary
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec10.Stationary.Scales
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Closed.FoundationsFlowBasic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Scale comparisons and the stationary estimate on the final free segment,
Step 1 of the proof of Proposition 10.5. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

public theorem growth_compare {A : ℝ → ℝ} {G δ : ℝ}
    (hA : ∀ t, 1 ≤ A t) (hG : 1 ≤ G) (hδ : 0 < δ)
    (hg : ∀ S T : ℝ, 2 ≤ S → S ≤ T →
      G⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ G * Real.sqrt (T / S))
    {S T : ℝ} (hS : 2 ≤ S) (hT : 2 ≤ T) (hST : S ≤ 2 * T) :
    A S ≤ 2 * G * A T ∧ Real.sqrt (S * A S) ≤ 2 * G * Real.sqrt (T * A T) := by
  have hG₀ := zero_lt_one.trans_le hG
  have hA₀ x := zero_lt_one.trans_le (hA x)
  obtain ⟨hlo, _, _, _⟩ := KPZ.StationaryProof.stationary_scale_comparison hA hG hδ hg
  have hsize : A S ≤ 2 * G * A T := by
    rcases le_total S T with h | h
    · exact (hlo S T hS h).1.trans (by nlinarith only [mul_nonneg hG₀.le (hA₀ T).le])
    have hroot : Real.sqrt (S / T) ≤ 2 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, (div_le_iff₀ (by linarith)).2 (by linarith)⟩
    exact (div_le_iff₀ (hA₀ T)).1 ((hg T S hT h).2.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hroot hG₀.le]))
  refine ⟨hsize, (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_⟩
  have hSA := mul_nonneg (show 0 ≤ S by linarith) (hA₀ S).le
  have hTA := mul_nonneg (show 0 ≤ T by linarith) (hA₀ T).le
  rw [mul_pow, Real.sq_sqrt hSA, Real.sq_sqrt hTA]
  calc
    _ ≤ (2 * T) * (2 * G * A T) := mul_le_mul hST hsize (hA₀ S).le (by positivity)
    _ = 4 * G * (T * A T) := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_right hG hG₀.le]) hTA

private theorem free_increment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {s q K B : ℝ} (hq : 1 ≤ q) {V H : Ω → Height} (y : Plane)
    (hn₁ : eLpNorm (fun ω => smoothedHeight s (V ω) y - smoothedHeight 1 (H ω) y - K)
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal B)
    (hn₂ : eLpNorm (fun ω => smoothedHeight (2 * s) (V ω) y - smoothedHeight 1 (H ω) y - K)
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    eLpNorm (fun ω => smoothedHeight (2 * s) (V ω) y - smoothedHeight s (V ω) y)
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal (2 * B) := by
  let V₁ := fun ω => smoothedHeight s (V ω) y - smoothedHeight 1 (H ω) y - K
  let V₂ := fun ω => smoothedHeight (2 * s) (V ω) y - smoothedHeight 1 (H ω) y - K
  have he : (fun ω => smoothedHeight (2 * s) (V ω) y - smoothedHeight s (V ω) y) = V₂ - V₁ := by
    funext ω
    simp only [Pi.sub_apply, V₁, V₂]
    ring
  rw [he]
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  refine (eLpNorm_sub_le (f := V₂) (g := V₁) (μ := P) hp).trans ?_
  rw [two_mul, ENNReal.ofReal_add hB hB]
  exact add_le_add hn₂ hn₁

/-- Step 1, with the excursion restricted to the free time segment. -/
public theorem stationary_free_end (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H : Ωl → Height, Measurable H → Pl.map H = μ →
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξl (Ici 0 ×ˢ univ)) Pl →
    ∀ t b : ℝ, 0 ≤ t → 1 ≤ b →
    K * growthRadius η d v P ξ (max (t + b) 2) ≤ l.toReal →
    ∀ y : Plane, ∃ ν : Kernel Ωl (Plane × Plane), IsMarkovKernel ν ∧
      (∀ᵐ ω ∂Pl, ν ω = (maximiser (t + b) (H ω) y).prod (Measure.dirac y)) ∧
      let L := sampledLaw η d v Pl ξl (Icc 0 t) 0 (t + b) ν
      IsProbabilityMeasure L ∧ ∀ M : ℝ, 1 ≤ M →
        L (Prod.snd ⁻¹' segmentExcursion t (t + b) (M * growthRadius η d v P ξ (max (t + b) 2)) y) ≤
          ENNReal.ofReal (C * M ^ (-q)) := by
  obtain ⟨G, δ, hG, hδ, hRat⟩ := KPZ.StationaryProof.stationary_growth_ratios η Cw hw₁
  obtain ⟨K, hK, hHeight⟩ := stationaryHeightBounds η Cw hw₁
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  refine ⟨K * (2 * G), one_le_mul_of_one_le_of_one_le hK (by linarith), ?_⟩
  intro q hq
  obtain ⟨B, hB, hHeight⟩ := hHeight q hq
  have hB₀ : 0 ≤ 2 * (B * (2 * G)) := by positivity
  obtain ⟨C, hC, hBridge⟩ := annealed_free_end q (2 * (B * (2 * G))) (by linarith) hB₀
  refine ⟨C, hC, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind t b ht hb hside y
  let T := max (t + b) 2
  let A := twoEndedGrowthSize η d v P ξ
  let r := growthRadius η d v P ξ
  let V := fun ω => flow η d v ξl 0 t (H ω) ω
  have hA (s : ℝ) : 1 ≤ A s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ (s : ℝ) : 0 < A s := zero_lt_one.trans_le (hA s)
  have hT : 2 ≤ T := le_max_right _ _
  have htT : t + b ≤ T := le_max_left _ _
  have hTb : 0 < b := by linarith
  have htr : 0 < r T := Real.sqrt_pos.2 (mul_pos (by linarith) (hA₀ T))
  have hr₂ : (r T) ^ 2 = T * A T := Real.sq_sqrt (mul_nonneg (by linarith) (hA₀ T).le)
  have hBr : b ≤ (r T) ^ 2 := by
    rw [hr₂]
    exact (show b ≤ T by linarith).trans (le_mul_of_one_le_right (by linarith) (hA T))
  have heligible (s : ℝ) (hs : 2 ≤ s) (h : s ≤ 2 * T) :
      A s ≤ 2 * G * A T ∧ K * r s ≤ l.toReal := by
    have hc := growth_compare hA hG hδ (hRat Ω P ξ hξ d v hw) hs hT h
    refine ⟨hc.1, ?_⟩
    have hc' : r s ≤ 2 * G * r T := hc.2
    exact (mul_le_mul_of_nonneg_left hc' (zero_le_one.trans hK)).trans
      ((le_of_eq (mul_assoc K (2 * G) (r T)).symm).trans hside)
  have hSmooth (s : ℝ) (hs : 1 ≤ s) (h : s ≤ 2 * T) :
      let X := fun ω => smoothedHeight s (V ω) y - smoothedHeight 1 (H ω) y -
        velocity η d v P ξ * t
      MemLp X (ENNReal.ofReal q) Pl ∧ eLpNorm X (ENNReal.ofReal q) Pl ≤
        ENNReal.ofReal (B * (2 * G) * A T) := by
    let u := max t (max s 2)
    have hu : 2 ≤ u := (le_max_right s 2).trans (le_max_right t _)
    have huT : u ≤ 2 * T := max_le (by linarith) (max_le h (by linarith))
    obtain ⟨hAu, hside'⟩ := heligible u hu huT
    obtain ⟨hm, hn⟩ := (hHeight l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H
      hH hmap hind y).2 t s ht hs hside'
    exact ⟨hm, hn.trans (ENNReal.ofReal_le_ofReal
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hAu hB.le))⟩
  obtain ⟨_, hn₁⟩ := hSmooth b hb (by linarith)
  obtain ⟨_, hn₂⟩ := hSmooth (2 * b) (by linarith) (by linarith)
  have hdim : A T ≤ (r T) ^ 2 / b := by
    rw [hr₂, le_div_iff₀ hTb]
    rw [mul_comm (A T) b]
    exact mul_le_mul_of_nonneg_right (show b ≤ T by linarith) (hA₀ T).le
  have hX : eLpNorm (fun ω => smoothedHeight (2 * b) (V ω) y - smoothedHeight b (V ω) y)
      (ENNReal.ofReal q) Pl ≤ ENNReal.ofReal (2 * (B * (2 * G)) * ((r T) ^ 2 / b)) := by
    refine (free_increment hq y hn₁ hn₂ (mul_nonneg (by positivity) (hA₀ T).le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc 2 (B * (2 * G)) (A T)]
    exact mul_le_mul_of_nonneg_left hdim hB₀
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  obtain ⟨ν, hν, hνeq⟩ := endpoint_version hl hlt (show 0 < t + b by linarith) y hH hper
  have hV : Measurable V := Foundations.StationaryProof.measurable_random_flow
    hw.d_pos hw.v_pos.le hdl hξl ht hH
  have hVp : ∀ᵐ ω ∂Pl, IsPeriodic l (V ω) := by
    have hf := (flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt Ωl Pl ξl hξl 0 t ht).2.2.1
    filter_upwards [hf, hper] with ω hω hHp
    exact (hω _ hHp).1
  obtain ⟨hprob, he⟩ := free_end_law hlt hξl hw.d_pos hw.v_pos.le hdl ht hTb y hH hper ν hν
    (by simpa only [sub_zero] using hνeq)
  refine ⟨ν, hν, hνeq, hprob, ?_⟩
  intro M hM
  rw [he]
  exact hBridge hl hlt (t := t) hTb htr hBr y hV hVp hX M hM

end KPZ.LocalisationProof
