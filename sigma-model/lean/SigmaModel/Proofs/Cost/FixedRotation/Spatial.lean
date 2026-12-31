module

public import SigmaModel.Proofs.Cost.FixedRotation.Support
public import SigmaModel.Proofs.Cost.PathLength.Moments
public import SigmaModel.Proofs.Cost.Copied.Fields

/-! Convert the spatial moment in L4924 to the mixed counting norm in L4985. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.CostFixedRotation

open CostPathLength Bg.MixedNorm CostLiftOne

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "g" => fun _ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

theorem size_eq {i : ℕ} (F : FutureArray X n J i) (q : Ξ) (x : (X).Grp i) :
    ‖liftAtSite (F.coeff q) x‖ = Real.sqrt (∑ τ : Bg.RotPlane n, F.coeff q (x,τ)^2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [liftAtSite, Real.norm_eq_abs, sq_abs]

theorem size_squareNorm {i : ℕ} (F : FutureArray X n J i) (μ : Measure Ξ)
    [IsFiniteMeasure μ] (p : ℝ) :
    squareNorm μ p (fun x q => ‖liftAtSite (F.coeff q) x‖) =
      squareNorm μ p (fun x q => liftAtSite (F.coeff q) x) := by
  unfold squareNorm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [lpNorm_norm (F.size_memLp μ p x).aestronglyMeasurable]

omit [NeZero L] in
theorem spatial_mixed (hL : 0 < L) (hc : (X).IsCompatible g J)
    {k : ℕ} (hk : k ≤ J) (F : FutureArray X n J k) (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (q : ℝ) (hq : 2 ≤ q) (Q : Finset G) (hQ : Q.Nonempty)
    (hS : (X).pinDescendants g k F.sites ⊆ (Q : Set G)) :
    let A := costSpatialMoment μ (2*q) Q (fun x ω =>
      ‖liftAtSite (F.coeff ω) (owner (φ := φ) (L := L) k x)‖)
    A ≠ ∞ ∧ squareNorm μ (2*q) (fun x ω => liftAtSite (F.coeff ω) x) ≤
      Real.sqrt Q.card / (L : ℝ)^k * A.toReal := by
  intro A
  let f (x : G) (ω : Ξ) := ‖liftAtSite (F.coeff ω) (owner (φ := φ) (L := L) k x)‖
  have hf (x : G) : MemLp (f x) (ENNReal.ofReal (2*q)) μ :=
    (F.size_memLp μ (2*q) _).norm
  have hAe : A = ((Q.card : ℝ≥0∞)⁻¹ *
      ∑ x ∈ Q, eLpNorm (f x) (ENNReal.ofReal (2*q)) μ ^ (2*q)) ^ (2*q)⁻¹ :=
    costSpatialMoment_eq (by positivity) Q f fun x _ => (hf x).aestronglyMeasurable
  have hQ0 : (Q.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hQ.card_ne_zero
  have hA : A ≠ ∞ := by
    rw [hAe]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr hQ0
    · apply ENNReal.sum_ne_top.mpr
      intro x _
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (hf x).eLpNorm_ne_top
  refine ⟨hA, ?_⟩
  have h := spatial_square_mean (μ := μ) (p := q/2) (by linarith) Q hQ f
    (fun x _ => (hf x).aestronglyMeasurable)
  rw [show 4*(q/2) = 2*q by ring] at h
  change (Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, eLpNorm (f x) (ENNReal.ofReal (2*q)) μ ^ 2 ≤
    A^2 at h
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => ENNReal.pow_ne_top (hf x).eLpNorm_ne_top),
    ENNReal.toReal_pow] at h'
  simp_rw [ENNReal.toReal_pow, toReal_eLpNorm] at h'
  have ho (x : G) (hx : x ∉ Q) : f x = 0 := by
    funext ω
    have hn : owner (φ := φ) (L := L) k x ∉ F.sites := fun h => hx (hS h)
    have he : liftAtSite (F.coeff ω) (owner (φ := φ) (L := L) k x) = 0 := by
      apply WithLp.ofLp_injective 2
      funext τ
      exact F.vanish_off ω (_,τ) hn
    simp [f,he]
  have hs : ∑ x ∈ Q, lpNorm (f x) (ENNReal.ofReal (2*q)) μ ^ 2 =
      (L : ℝ)^(2*k) * ∑ y, lpNorm (fun ω => ‖liftAtSite (F.coeff ω) y‖)
        (ENNReal.ofReal (2*q)) μ ^ 2 := by
    rw [← sum_ancestorAt hL hc hk (fun y =>
      lpNorm (fun ω => ‖liftAtSite (F.coeff ω) y‖) (ENNReal.ofReal (2*q)) μ ^ 2)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    change lpNorm (f x) (ENNReal.ofReal (2*q)) μ ^ 2 = 0
    rw [ho x hx]
    simp
  rw [hs] at h'
  rw [← size_squareNorm F μ]
  unfold squareNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hQ' : 0 < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  rw [inv_mul_eq_div] at h'
  have hh := (div_le_iff₀ hQ').mp h'
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Nat.mul_comm k 2]
  simpa only [mul_comm] using hh

end SigmaModel.CostFixedRotation
