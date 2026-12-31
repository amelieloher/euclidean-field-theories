module

public import KPZ.Statements.Sec08.Tails
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec08.SampledPath.Increments
import KPZ.Proofs.Sec09a.AfterNewMax.Square

/-!
# Lemma 9.16: the sampled path is in the square at the cut time

From the proof of Lemma 9.16: "The free bridge variance at `t-s` is at most `s`
per coordinate. By Lemma 8.3 the disk of radius `ρ = D√(sh)` about zero contains `Y_{t-s}`
with probability at least `0.95` for fixed large `D`." Here: a square, in the two coordinates
(each is an affine function of the path with the bridge variance `s'(t-s')/t ≤ t-s'`), through the
first part of Lemma 8.3 (`Foundations.SampledPathTails`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval InnerProductSpace

namespace KPZ.AfterNewMax

/-- One coordinate of the path at the time `s'` is a normalised affine function with Gaussian
tails: `P_*[|Y^i_{s'}| > z √(m A)] ≤ C e^{-cz²}` with `m = t - s'` and `A = A(t)`, given that
the path starts at `0` almost surely. -/
theorem coord_tail : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {η : Mollifier} {d v : ℝ}, 0 < d → 0 < v → ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ},
    IsRegularWhiteNoise ⊤ ξ P → ∀ {s' t : ℝ}, 0 < s' → s' + 2 ≤ t →
    (∀ᵐ p ∂(heightSampledLaw η d v P ξ t), p.2 0 = 0) → ∀ (i : Fin 2) {h : ℝ},
    twoEndedGrowthSize η d v P ξ t ≤ h → ∀ {z : ℝ}, 0 ≤ z →
    heightSampledLaw η d v P ξ t {p | z * Real.sqrt ((t - s') * h) < |p.2 s' i|} ≤
      ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
  obtain ⟨C, c, hC, hc, H⟩ := KPZ.sampledPathTails
  refine ⟨C, c, hC, hc, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ s' t hs' hst hends i h hA z hz
  have ht0 : 0 < t := by linarith
  have hθ0 : 0 ≤ s' / t := div_nonneg hs'.le ht0.le
  have hθ1 : s' / t ≤ 1 := (div_le_one ht0).2 (by linarith)
  let θ : unitInterval := ⟨s' / t, hθ0, hθ1⟩
  have hθpos : 0 < (θ : ℝ) := div_pos hs' ht0
  have hθlt : (θ : ℝ) < 1 := (div_lt_one ht0).2 (by linarith)
  have hθt : (θ : ℝ) * t = s' := div_mul_cancel₀ s' ht0.ne'
  set sg2 : ℝ := (t - 0) * ((θ : ℝ) - 0) * (1 - ((θ : ℝ) - 0)) with hsg2
  have hsg2pos : 0 < sg2 := by
    rw [hsg2]
    have : 0 < 1 - ((θ : ℝ) - 0) := by linarith
    positivity
  set sg : ℝ := Real.sqrt sg2 with hsg
  have hsgpos : 0 < sg := Real.sqrt_pos.2 hsg2pos
  have hsgsq : sg ^ 2 = sg2 := Real.sq_sqrt hsg2pos.le
  obtain ⟨r, a, c₀, hf⟩ := SampledPath.centered_increment_affine 0 t 0 0 0 θ i sg⁻¹
  have hinc := SampledPath.bridge_centered_increment (s := 0) (t := t) ht0 0 0
    (0 : unitInterval) θ (by exact_mod_cast hθ0) i
  simp only at hinc
  have hmean : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge 0 t 0 0) = 0 := by
    simp_rw [hf, integral_const_mul]
    have h0 := hinc.1
    simp only [Set.Icc.coe_zero] at h0
    rw [h0, mul_zero]
  have hvar : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge 0 t 0 0) = 1 := by
    simp_rw [hf, mul_pow, integral_const_mul]
    have h0 := hinc.2
    simp only [Set.Icc.coe_zero] at h0
    rw [h0, inv_pow, hsgsq, ← hsg2]
    exact inv_mul_cancel₀ hsg2pos.ne'
  have hmain := (H η d v ⊤ hd hv le_top Ω P ξ hξ 0 t (by linarith) 0 0).1 2 r a c₀ hmean hvar z hz
  have hm0 : heightSampledLaw η d v P ξ t = sampledLaw η d v P ξ (Set.Icc (0 + 1) (t - 1)) 0 t
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) := by
    simp [heightSampledLaw]
  have hsg_le : sg ≤ Real.sqrt (t - s') := by
    apply Real.sqrt_le_sqrt
    have h1 : sg2 = (θ : ℝ) * (t * (1 - θ)) := by rw [hsg2]; ring
    have h2 : t - s' = t * (1 - θ) := by rw [← hθt]; ring
    rw [h1, h2]
    have : 0 ≤ t * (1 - (θ : ℝ)) := by
      have : 0 ≤ 1 - (θ : ℝ) := by linarith
      positivity
    nlinarith
  rw [hm0] at hends ⊢
  refine le_trans (measure_mono_ae ?_) hmain
  filter_upwards [hends] with p hp hmem
  have hmem' : z * Real.sqrt ((t - s') * h) < |p.2 s' i| := hmem
  show z * Real.sqrt (twoEndedGrowthSize η d v P ξ (t - 0)) < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|
  rw [hf p.2]
  have hc1 : SampledPath.centeredPath 0 t 0 0 p.2 θ i = p.2 s' i := by
    simp [SampledPath.centeredPath, hθt]
  have hc0 : SampledPath.centeredPath 0 t 0 0 p.2 0 i = 0 := by
    simp [SampledPath.centeredPath, hp]
  rw [hc1, hc0, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hsgpos), sub_zero]
  rw [lt_inv_mul_iff₀ hsgpos]
  have hsA : Real.sqrt (twoEndedGrowthSize η d v P ξ t) ≤ Real.sqrt h := Real.sqrt_le_sqrt hA
  calc sg * (z * Real.sqrt (twoEndedGrowthSize η d v P ξ t))
      = z * (Real.sqrt (twoEndedGrowthSize η d v P ξ t) * sg) := by ring
    _ ≤ z * (Real.sqrt h * Real.sqrt (t - s')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsA hsg_le hsgpos.le (Real.sqrt_nonneg _)) hz
    _ = z * Real.sqrt ((t - s') * h) := by
        rw [Real.sqrt_mul (by linarith : 0 ≤ t - s'), mul_comm (Real.sqrt h)]
    _ < _ := hmem'

/-- The path leaves the square of side `2D√((t-s')h)` at time `s'` with probability at most
`2Ce^{-cD²}`. -/
theorem outside_square : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {η : Mollifier} {d v : ℝ}, 0 < d → 0 < v → ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ},
    IsRegularWhiteNoise ⊤ ξ P → ∀ {s' t : ℝ}, 0 < s' → s' + 2 ≤ t →
    (∀ᵐ p ∂(heightSampledLaw η d v P ξ t), p.2 0 = 0) → ∀ {h : ℝ},
    twoEndedGrowthSize η d v P ξ t ≤ h → ∀ {D : ℝ}, 0 ≤ D →
    heightSampledLaw η d v P ξ t
        {p | p.2 s' ∉ closedSquare (0 : Plane) (2 * D * Real.sqrt ((t - s') * h))} ≤
      ENNReal.ofReal (2 * (C * Real.exp (-c * D ^ 2))) := by
  obtain ⟨C, c, hC, hc, H⟩ := coord_tail
  refine ⟨C, c, hC, hc, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ s' t hs' hst hends h hA D hD
  have h0 := H hd hv hξ hs' hst hends 0 hA hD
  have h1 := H hd hv hξ hs' hst hends 1 hA hD
  have hsub : {p : Ω × Path | p.2 s' ∉ closedSquare (0 : Plane) (2 * D * Real.sqrt ((t - s') * h))} ⊆
      {p | D * Real.sqrt ((t - s') * h) < |p.2 s' 0|} ∪
        {p | D * Real.sqrt ((t - s') * h) < |p.2 s' 1|} := by
    intro p hp
    simp only [closedSquare, Set.mem_ofPred_eq, not_forall, not_le, PiLp.zero_apply, sub_zero] at hp
    obtain ⟨j, hj⟩ := hp
    fin_cases j
    · exact Or.inl (by simpa [mul_assoc, mul_div_assoc] using hj)
    · exact Or.inr (by simpa [mul_assoc, mul_div_assoc] using hj)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * D ^ 2)) + ENNReal.ofReal (C * Real.exp (-c * D ^ 2)) :=
        add_le_add h0 h1
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end KPZ.AfterNewMax
