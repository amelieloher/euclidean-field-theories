module

public import Phi44.Proofs.S1011.Block.Geometry
public import Phi44.Proofs.S1011.Block.BoundaryMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The finite-torus comparison with the spin block

The boundary variance is exact at line 3777. We use its square root
bounded by a constant times `ℓ⁻¹` at line 3779, which still decays
exponentially in the level.
-/

noncomputable section

open MeasureTheory Matrix Filter
open scoped Matrix ENNReal

namespace Phi44.Proofs

/-- Turn the sixth integral of a measurable observable from (S3) into an `L⁶` bound. -/
public theorem block_memLp_six_of_enorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : Measurable U) (C : ℝ)
    (h : (∫⁻ x, ‖U x‖ₑ ^ (6 : ℝ) ∂μ) ^ (1 / (6 : ℝ)) ≤ ENNReal.ofReal C) :
    MemLp U 6 μ ∧ eLpNorm U 6 μ ≤ ENNReal.ofReal C := by
  have he : eLpNorm U 6 μ = (∫⁻ x, ‖U x‖ₑ ^ (6 : ℝ) ∂μ) ^ (1 / (6 : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hU.aestronglyMeasurable]
    rfl
  rw [← he] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

private theorem sixth_from_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (h : MemLp U 6 μ) :
    eLpNorm U 6 μ = ENNReal.ofReal ((∫ x, U x ^ 6 ∂μ) ^ ((6 : ℝ)⁻¹)) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  have he (x : ℝ) : |x| ^ (6 : ℝ) = x ^ (6 : ℝ) := by
    change |x| ^ ((6 : ℕ) : ℝ) = x ^ ((6 : ℕ) : ℝ)
    rw [Real.rpow_natCast, Real.rpow_natCast, Even.pow_abs (by decide : Even 6)]
  simp only [Real.norm_eq_abs, he]
  have he' (x : ℝ) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := Real.rpow_natCast x 6
  simp only [he']

/-- A bound on the seminorm controls the actual sixth moment. -/
public theorem block_sixth_bound_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (h : MemLp U 6 μ) {B : ℝ} (hB : 0 ≤ B)
    (hn : eLpNorm U 6 μ ≤ ENNReal.ofReal B) : (∫ x, U x ^ 6 ∂μ) ≤ B ^ 6 := by
  have ha : 0 ≤ (∫ x, U x ^ 6 ∂μ) := integral_nonneg fun x => (show Even (6 : ℕ) by decide).pow_nonneg _
  rw [sixth_from_norm h, ENNReal.ofReal_le_ofReal_iff hB] at hn
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg ha _) hn 6
  rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul ha] at hp
  norm_num at hp
  exact hp

/-- Bounds on sixth moments preserve the order of the seminorms. -/
public theorem block_eLpNorm_of_sixth_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (h : MemLp U 6 μ) {B : ℝ} (hB : 0 ≤ B)
    (hn : (∫ x, U x ^ 6 ∂μ) ≤ B ^ 6) : eLpNorm U 6 μ ≤ ENNReal.ofReal B := by
  have ha : 0 ≤ (∫ x, U x ^ 6 ∂μ) := integral_nonneg fun x => (show Even (6 : ℕ) by decide).pow_nonneg _
  rw [sixth_from_norm h]
  apply ENNReal.ofReal_le_ofReal
  have hp := Real.rpow_le_rpow ha hn (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB] at hp
  norm_num at hp
  simpa only [one_div] using hp

private theorem dot_memLp {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} {p : ℝ≥0∞}
    (h : ∀ i : X, MemLp (fun φ => φ i) p μ) (w : X → ℝ) :
    MemLp (fun φ => w ⬝ᵥ φ) p μ := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun i _ => (h i).const_mul _

private theorem dot_eLpNorm {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i : X, eLpNorm (fun φ => φ i) p μ ≤ ENNReal.ofReal B) (w : X → ℝ) :
    eLpNorm (fun φ => w ⬝ᵥ φ) p μ ≤ ENNReal.ofReal ((∑ i, |w i|) * B) := by
  let f (i : X) (φ : X → ℝ) := w i * φ i
  have hf : (fun φ => w ⬝ᵥ φ) = ∑ i, f i := by
    funext φ
    simp only [dotProduct, Finset.sum_apply, f]
  rw [hf, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) hb)]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : f i = w i • (fun φ : X → ℝ => φ i) := rfl
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact h i

private theorem laplacian_transpose {L : ℕ} [NeZero L] : (laplacian L)ᵀ = laplacian L := by
  ext x y
  simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (x = y + unitSite k) ↔ (y = x - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (x = y - unitSite k) ↔ (y = x + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := x) (b := y)]

/-- A bound on the smoothed block's sixth moment and (S3) yield the finite-torus
cumulant comparison by the boundary variance estimate. -/
public theorem block_spin_cum4_comparison (hIR : InfraredBound.Stmt) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N] (_hs : Odd s) (_hN : 1 < N)
      (_hEven : Even (s * N)) (g mass : ℝ), 0 < g →
      let μ := torusGibbs (s * N) mass g
      let S (φ : TorusField (s * N)) := (blockAvg s N *ᵥ φ) 0
      let U (φ : TorusField (s * N)) := (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) 0
      IsProbabilityMeasure μ →
      (∀ i : TorusSite (s * N), MemLp (fun φ => φ i) 6 μ ∧
        eLpNorm (fun φ => φ i) 6 μ ≤ ENNReal.ofReal B) →
      (∫ φ, U φ ^ 6 ∂μ) ≤ B ^ 6 →
      |cum4 μ U - cum4 μ S| ≤ C / s := by
  let H := (2 * B) ^ 6
  let C := 3 * (8 * Real.sqrt H + 24 * (1 + H) * Real.sqrt (1 + H))
  refine ⟨C, by unfold C H; positivity, ?_⟩
  intro s N _ _ hs hN hEven g mass hg μ S U hprob hspin hU
  let : IsProbabilityMeasure μ := hprob
  let w : TorusField (s * N) := (blockAvg s N)ᵀ *ᵥ Pi.single 0 1
  let v : TorusField (s * N) := (-laplacian (s * N)) *ᵥ w
  let D (φ : TorusField (s * N)) : ℝ := ((64 : ℝ)⁻¹) * (v ⬝ᵥ φ)
  have he (φ : TorusField (s * N)) : S φ = w ⬝ᵥ φ := by
    change (blockAvg s N *ᵥ φ) 0 = _
    rw [show (blockAvg s N *ᵥ φ) 0 = Pi.single 0 1 ⬝ᵥ (blockAvg s N *ᵥ φ) from
      (single_one_dotProduct _ _).symm, dotProduct_mulVec]
    dsimp only [w]
    rw [Matrix.mulVec_transpose]
  have hUeq (φ : TorusField (s * N)) : U φ = w ⬝ᵥ (smoothing (s * N) *ᵥ φ) :=
    he (smoothing (s * N) *ᵥ φ)
  have hD (φ : TorusField (s * N)) : S φ - U φ = D φ := by
    rw [he, hUeq, smoothing, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_mulVec]
    have ht : w ᵥ* laplacian (s * N) = laplacian (s * N) *ᵥ w := by
      rw [← Matrix.mulVec_transpose, laplacian_transpose]
    rw [ht]
    simp only [D, v, neg_mulVec, neg_dotProduct]
    ring
  have hUlp : MemLp U 6 μ := by
    have hh := dot_memLp (fun i => (hspin i).1)
      ((smoothing (s * N))ᵀ *ᵥ w)
    have hEq : U = (fun φ => ((smoothing (s * N))ᵀ *ᵥ w) ⬝ᵥ φ) := by
      funext φ
      rw [hUeq, dotProduct_mulVec, Matrix.mulVec_transpose]
    exact hEq.symm ▸ hh
  have hSlp : MemLp S 6 μ := by
    rw [funext he]
    exact dot_memLp (fun i => (hspin i).1) w
  have hDl : eLpNorm D 6 μ ≤ ENNReal.ofReal B := by
    have hd := dot_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 6) hB.le (fun i => (hspin i).2) v
    have hsum : ∑ i, |v i| ≤ 16 := BlockGeometry.blockBoundary_abs_sum hN hs
    have heD : D = (64 : ℝ)⁻¹ • (fun φ => v ⬝ᵥ φ) := rfl
    rw [heD, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hm : ENNReal.ofReal ((64 : ℝ)⁻¹) * eLpNorm (fun φ => v ⬝ᵥ φ) 6 μ ≤
      ENNReal.ofReal ((64 : ℝ)⁻¹) * ENNReal.ofReal ((∑ i, |v i|) * B) := by gcongr
    refine hm.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hsum hB.le, hB])
  have hSn : eLpNorm S 6 μ ≤ ENNReal.ofReal (2 * B) := by
    have hES : S = U + D := funext fun φ => by
      change S φ = U φ + D φ
      linarith only [hD φ]
    rw [hES]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add
      (block_eLpNorm_of_sixth_bound hUlp hB.le hU) hDl).trans_eq ?_)
    rw [← ENNReal.ofReal_add hB.le hB.le, two_mul]
  have hS6 : (∫ φ, S φ ^ 6 ∂μ) ≤ H := block_sixth_bound_of_eLpNorm hSlp (by positivity) hSn
  have hU6 : (∫ φ, U φ ^ 6 ∂μ) ≤ H :=
    hU.trans (pow_le_pow_left₀ hB.le (by linarith only [hB]) 6)
  have hn := BlockGeometry.blockBoundary_secondMoment hIR hN hs hEven hg mass
  change (∫⁻ φ, ENNReal.ofReal ((v ⬝ᵥ φ) ^ 2) ∂μ) ≤ _ at hn
  have hvar : (∫ φ, (v ⬝ᵥ φ) ^ 2 ∂μ) ≤ 8 * ((s : ℝ) ^ 3)⁻¹ := by
    have hp : AEStronglyMeasurable (fun φ => (v ⬝ᵥ φ) ^ 2) μ :=
      (dot_memLp (fun i => (hspin i).1) v).aestronglyMeasurable.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hp,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * ((s : ℝ) ^ 3)⁻¹)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  have hvar' : (∫ φ, (U φ - S φ) ^ 2 ∂μ) ≤ (3 / (s : ℝ)) ^ 2 := by
    have hh (φ : TorusField (s * N)) : (U φ - S φ) ^ 2 = D φ ^ 2 := by rw [← hD φ]; ring
    simp_rw [hh, D, mul_pow, integral_const_mul]
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
    have hpow : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hs1
    calc
      _ ≤ ((64 : ℝ)⁻¹) ^ 2 * (8 * ((s : ℝ) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      _ ≤ ((64 : ℝ)⁻¹) ^ 2 * (8 * ((s : ℝ) ^ 2)⁻¹) := by
        gcongr
      _ ≤ _ := by
        rw [div_pow, div_eq_mul_inv, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num
  have hsq := (Real.sqrt_le_sqrt hvar').trans_eq (Real.sqrt_sq (by positivity))
  refine (block_cum4_comparison hUlp hSlp (by positivity : 0 ≤ H) hU6 hS6).trans ?_
  unfold C
  rw [show 3 * (8 * Real.sqrt H + 24 * (1 + H) * Real.sqrt (1 + H)) / s =
      (8 * Real.sqrt H + 24 * (1 + H) * Real.sqrt (1 + H)) * (3 / s) by ring]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

end Phi44.Proofs
