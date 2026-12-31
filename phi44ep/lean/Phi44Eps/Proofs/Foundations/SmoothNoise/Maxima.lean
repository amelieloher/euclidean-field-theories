module

public import Phi44Eps.Proofs.Foundations.SmoothNoise.Fields
import Phi44Eps.Proofs.Foundations.SmoothNoise.Chaining
import Mathlib.Analysis.PSeries

/-!
# Maxima of the continuous fields over `[a,b]` and a unit ball

The moments of the maxima are bounded by constants which depend only on `K`, `L`, the number of derivatives and the order. A
weighted sum over the points of `ℤ³` gives the growth of the fields in `z`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SmoothNoise

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℝ} {G : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ}

/-- Moments of the order `4l` of the maxima, `l > 4`. -/
public theorem exists_maximum_moment (K : ℕ → ℝ) (L : ℝ) (n l : ℕ) (hl : 4 < l) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ) (G : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ), b - a ≤ L →
      IsNoiseField K L a b P G → ∀ α : List (Fin 3), α.length = n → ∀ z₀ : Space,
      ∃ B : Ω → ℝ≥0∞, Measurable B ∧ ∫⁻ ω, B ω ∂P ≤ C ∧
        ∀ ω, ∀ r ∈ Icc a b, ∀ z ∈ Metric.closedBall z₀ 1, ‖G α (glue r z) ω‖ₑ ^ (4 * l) ≤ B ω := by
  obtain ⟨C, hC, h⟩ := exists_sup_moment 4 l hl
  let R : ℝ := max L 0 + 2
  have hR : 2 ≤ R := le_add_of_nonneg_left (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  let M : ℝ≥0∞ := (ENNReal.ofReal (modulus K L n R * R) ^ (2 * l) + ENNReal.ofReal (size K L n) ^ (2 * l)) * gaussianMoment (4 * l)
  have hM : M ≠ ⊤ := by
    have := gaussianMoment_ne_top (4 * l)
    finiteness
  refine ⟨C * M, ENNReal.mul_ne_top hC hM, ?_⟩
  intro Ω _ P a b G hL hG α hα z₀
  let v₀ : Fin 4 → ℝ := Fin.cons a fun i => z₀ i - 1
  let X (s : Fin 4 → ℝ) : Ω → ℝ := G α (v₀ + R • s)
  have e4 : 4 * l = 2 * (2 * l) := by ring
  obtain ⟨B, hBm, hB, hBX⟩ := h Ω P X M (fun s => hG.measurable α _) (fun s hs t ht => by
    have hd : dist (v₀ + R • s) (v₀ + R • t) = R * dist s t := by
      rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR0.le]
    have hst : dist s t ≤ 1 := by
      refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
      rw [Real.dist_eq, abs_le]
      have h1 : 0 ≤ s i := hs.1 i
      have h2 : s i ≤ 1 := hs.2 i
      have h3 : 0 ≤ t i := ht.1 i
      have h4 : t i ≤ 1 := ht.2 i
      constructor <;> linarith
    have hm := hG.moment_sub α (v₀ + R • s) (v₀ + R • t) (2 * l) R (by rw [hd]; nlinarith)
    rw [← e4, hα, hd, ← mul_assoc, ENNReal.ofReal_mul' dist_nonneg, mul_pow] at hm
    refine hm.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_left (mul_le_mul_left le_self_add _) _) (by
    have hm := hG.moment α (v₀ + R • 0) (2 * l)
    rw [← e4, hα] at hm
    exact hm.trans (mul_le_mul_left le_add_self _))
  refine ⟨B, hBm, hB, fun ω r hr z hz => ?_⟩
  let s : Fin 4 → ℝ := R⁻¹ • (glue r z - v₀)
  have hs : v₀ + R • s = glue r z := by
    simp only [s, smul_inv_smul₀ hR0.ne', add_sub_cancel]
  have hrange (i : Fin 4) : 0 ≤ (glue r z - v₀) i ∧ (glue r z - v₀) i ≤ R := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change 0 ≤ r - a ∧ r - a ≤ R
      have := le_max_left L 0
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · change 0 ≤ z i - (z₀ i - 1) ∧ z i - (z₀ i - 1) ≤ R
      have h1 : |z i - z₀ i| ≤ 1 := (PiLp.norm_apply_le (z - z₀) i).trans (by simpa [dist_eq_norm] using hz)
      rw [abs_le] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hsm : s ∈ Icc (0 : Fin 4 → ℝ) 1 := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.2 hR0.le) (hrange i).1, fun i => ?_⟩
    change R⁻¹ * (glue r z - v₀) i ≤ 1
    rw [inv_mul_le_iff₀ hR0, mul_one]
    exact (hrange i).2
  have hc : ContinuousOn (fun s => X s ω) (Icc 0 1) :=
    ((hG.continuous α ω).comp (continuous_const.add (continuous_id.const_smul R))).continuousOn
  have := hBX ω hc s hsm
  rwa [show X s = G α (glue r z) by simp only [X, hs]] at this

/-- The weights `(1+|m|)^{-2}`, `m ∈ ℤ`. -/
private noncomputable def weight (m : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |(m : ℝ)|) ^ 2)⁻¹

private theorem tsum_weight_ne_top : ∑' m, weight m ≠ ⊤ := by
  have hs : Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
    have h : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
    refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => 1 / (m : ℝ) ^ 2) h ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
    have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
    rw [Real.norm_of_nonneg (by positivity), one_div, ← sq_abs (m : ℝ)]
    gcongr
    linarith
  exact hs.tsum_ofReal_ne_top

/-- The point of the lattice. -/
private noncomputable def latticePoint (m : ℤ × ℤ × ℤ) : Space := WithLp.toLp 2 ![(m.1 : ℝ), m.2.1, m.2.2]

private theorem exists_latticePoint (z : Space) : ∃ m : ℤ × ℤ × ℤ, z ∈ Metric.closedBall (latticePoint m) 1 ∧
    |(m.1 : ℝ)| ≤ 1 + ‖z‖ ∧ |(m.2.1 : ℝ)| ≤ 1 + ‖z‖ ∧ |(m.2.2 : ℝ)| ≤ 1 + ‖z‖ := by
  refine ⟨(round (z 0), round (z 1), round (z 2)), ?_, ?_⟩
  · have h (x : ℝ) : (x - round x) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      have := abs_sub_round x
      nlinarith [abs_nonneg (x - round x)]
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    change (z 0 - round (z 0)) ^ 2 + (z 1 - round (z 1)) ^ 2 + (z 2 - round (z 2)) ^ 2 ≤ 1
    linarith [h (z 0), h (z 1), h (z 2)]
  · have h (i : Fin 3) : |(round (z i) : ℝ)| ≤ 1 + ‖z‖ := by
      have h1 := abs_sub_round (z i)
      have h2 : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have h3 := abs_sub_abs_le_abs_sub (round (z i) : ℝ) (z i)
      rw [abs_sub_comm] at h3
      linarith
    exact ⟨h 0, h 1, h 2⟩

/-- Every field grows at most linearly. -/
public theorem ae_linear_growth {K : ℕ → ℝ} {L : ℝ} (hL : b - a ≤ L) (hG : IsNoiseField K L a b P G) (α : List (Fin 3)) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 ≤ c ∧ ∀ r ∈ Icc a b, ∀ z, |G α (glue r z) ω| ≤ c * (1 + ‖z‖) := by
  obtain ⟨C, hC, h⟩ := exists_maximum_moment K L α.length 5 (by norm_num)
  choose B hBm hB hBG using fun m : ℤ × ℤ × ℤ => h Ω P a b G hL hG α rfl (latticePoint m)
  let S (ω : Ω) : ℝ≥0∞ := ∑' m : ℤ × ℤ × ℤ, weight m.1 * (weight m.2.1 * weight m.2.2) * B m ω
  have hSm : Measurable S := Measurable.tsum fun m => (hBm m).const_mul _
  have hS : ∫⁻ ω, S ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun m => ((hBm m).const_mul _).aemeasurable]
    have hsum : ∑' m : ℤ × ℤ × ℤ, weight m.1 * (weight m.2.1 * weight m.2.2) ≠ ⊤ := by
      simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top tsum_weight_ne_top (ENNReal.mul_ne_top tsum_weight_ne_top tsum_weight_ne_top)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hC) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [lintegral_const_mul _ (hBm m)]
    gcongr
    exact hB m
  filter_upwards [ae_lt_top hSm hS] with ω hω
  let A : ℝ := (S ω).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨2 * (1 + A), by positivity, fun r hr z => ?_⟩
  obtain ⟨m, hz, h0, h1, h2⟩ := exists_latticePoint z
  set t := 1 + ‖z‖ with ht
  have ht1 : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
  have hb := hBG m ω r hr z hz
  have hterm : weight m.1 * (weight m.2.1 * weight m.2.2) * B m ω ≤ S ω :=
    ENNReal.le_tsum (f := fun m : ℤ × ℤ × ℤ => weight m.1 * (weight m.2.1 * weight m.2.2) * B m ω) m
  have hw (k : ℤ) (hk : |(k : ℝ)| ≤ t) : ENNReal.ofReal ((2 * t) ^ 2)⁻¹ ≤ weight k := by
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    linarith
  set x := |G α (glue r z) ω| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hreal : ((2 * t) ^ 2)⁻¹ * (((2 * t) ^ 2)⁻¹ * ((2 * t) ^ 2)⁻¹) * x ^ 20 ≤ A := by
    rw [← ENNReal.ofReal_le_ofReal_iff hA, ENNReal.ofReal_toReal hω.ne, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx0]
    refine le_trans ?_ hterm
    have hx' : ENNReal.ofReal x = ‖G α (glue r z) ω‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    rw [hx']
    gcongr
    · exact hw _ h0
    · exact hw _ h1
    · exact hw _ h2
  have h6 : x ^ 20 ≤ A * (2 * t) ^ 6 := by
    have ht0 : 0 < (2 * t) ^ 6 := by positivity
    rw [← div_le_iff₀ ht0]
    refine le_of_eq_of_le ?_ hreal
    field_simp
  refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by positivity) (h6.trans ?_)
  have h20 : (2 * t) ^ 6 ≤ (2 * t) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA20 : A ≤ (1 + A) ^ 20 := (by linarith : A ≤ 1 + A).trans (le_self_pow₀ (by linarith) (by norm_num))
  calc
    A * (2 * t) ^ 6 ≤ (1 + A) ^ 20 * (2 * t) ^ 20 := by gcongr
    _ = _ := by rw [← mul_pow]; congr 1; ring

end Phi44Eps.Proofs.SmoothNoise
