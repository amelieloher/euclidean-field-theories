module

public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Graph
public import SigmaModel.Proofs.Stable.Positivity.TorusLaw
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Magnetic fields with a common axis on the torus, for `TiltMicroscopicUpper`

P2:L5261–5270. The field at a site is `a y • e + z • b y` with `b y` orthogonal to the unit
vector `e`, `a y ≥ 0` and `r ‖b y‖ ≤ a y`. The transform of the torus law does not vanish for
`|Im z| < r`, and for real `|y| < r` the transform along `a y • e + i y • b y` is a limit of
even real-rooted polynomials. Both follow from the graph statements after a rotation which
moves `± e` to the longitudinal axis. The torus law is centred.
-/

public section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace SigmaModel.TiltMicroscopicUpper

/-- A linear isometry which moves the unit vector `e` to the longitudinal axis. -/
private theorem exists_rotation {d : ℕ} (e : Amb (d + 1)) (he : ‖e‖ = 1) :
    ∃ A : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1),
      ∀ v : Amb (d + 1), ⟪e, v⟫ = (A v) 0 := by
  have hn : ‖e‖ = ‖EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)‖ := by
    simp [he]
  refine ⟨(ℝ ∙ (e - EuclideanSpace.single 0 1))ᗮ.reflection, fun v => ?_⟩
  rw [← LinearIsometryEquiv.inner_map_map (ℝ ∙ (e - EuclideanSpace.single 0 1))ᗮ.reflection,
    Submodule.reflection_sub hn, EuclideanSpace.inner_single_left]
  simp

/-- The scalar product after the rotation, split into the longitudinal and the transverse
part. -/
private theorem inner_split {d : ℕ} (A : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1))
    (b v : Amb (d + 1)) :
    ⟪b, v⟫ = (A b) 0 * (A v) 0 + ∑ k : Fin d, (A b) k.succ * (A v) k.succ := by
  rw [← A.inner_map_map, PiLp.inner_apply, Fin.sum_univ_succ]
  congr 1
  · simp [mul_comm]
  · exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

private theorem sum_sq_succ {d : ℕ} (A : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1))
    (b : Amb (d + 1)) (h : (A b) 0 = 0) (c : ℝ) :
    ∑ k : Fin d, (c * (A b) k.succ) ^ 2 = c ^ 2 * ‖b‖ ^ 2 := by
  rw [← A.norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, h]
  simp only [mul_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Finset.mul_sum]

private theorem continuous_rotConfig {ι : Type*} {n : ℕ} (A : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (rotConfig A : Config ι n → Config ι n) :=
  continuous_pi fun x => Continuous.subtype_mk
    (A.continuous.comp (continuous_subtype_val.comp (continuous_apply x))) _

variable {R : ℕ} [NeZero R]

/-- Rotation invariance of the integrals against the torus law. -/
private theorem integral_rotConfig {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (β : ℝ) (e : Sph n) (A : Amb n ≃ₗᵢ[ℝ] Amb n)
    (f : Config (Site R R) n → E) (hf : Continuous f) :
    ∫ q, f (rotConfig A q) ∂torusLaw β R R n = ∫ q, f q ∂torusLaw β R R n := by
  have hmap : (torusLaw β R R n).map (rotConfig A) = torusLaw β R R n :=
    (Bg.CondLawRotation.proof n R R β ∅ (fun _ => e) A).2.2
  conv_rhs => rw [← hmap]
  rw [integral_map (continuous_rotConfig A).measurable.aemeasurable
    hf.aestronglyMeasurable]

/-- The torus law is centred, P2:L5282. -/
theorem torus_integral_inner_eq_zero {n : ℕ} (β : ℝ) (e : Sph n) (v : Amb n)
    (y : Site R R) : ∫ q, ⟪v, (q y : Amb n)⟫ ∂torusLaw β R R n = 0 := by
  have hc : Continuous fun q : Config (Site R R) n => ⟪v, (q y : Amb n)⟫ :=
    continuous_const.inner (continuous_subtype_val.comp (continuous_apply y))
  have h := integral_rotConfig β e (LinearIsometryEquiv.neg ℝ) _ hc
  have hn : ∀ q : Config (Site R R) n,
      ⟪v, (rotConfig (LinearIsometryEquiv.neg ℝ) q y : Amb n)⟫ = -⟪v, (q y : Amb n)⟫ :=
    fun q => inner_neg_right _ _
  simp only [hn, integral_neg] at h
  linarith

variable {d : ℕ} (hd : 2 ≤ d) (hR : 3 ≤ R) {β : ℝ} (hβ : 0 ≤ β) (e : Sph (d + 1))
  (a : Site R R → ℝ) (b : Site R R → Amb (d + 1)) (ha : ∀ y, 0 ≤ a y)
  (hb : ∀ y, ⟪(e : Amb (d + 1)), b y⟫ = 0) {r : ℝ} (hab : ∀ y, r * ‖b y‖ ≤ a y)

include hd hR hβ ha hb hab

/-- The transform of the torus law does not vanish near the real axis, P2:L5263–5265. -/
theorem torus_transform_ne_zero (z : ℂ) (hz : |z.im| < r) :
    ∫ q, Complex.exp (((∑ y, a y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫ : ℝ) : ℂ) +
        z * ((∑ y, ⟪b y, (q y : Amb (d + 1))⟫ : ℝ) : ℂ))
      ∂torusLaw β R R (d + 1) ≠ 0 := by
  obtain ⟨hg, hlaw⟩ := RotorTorusLaw.proof (d + 1) (Nat.succ_pos d) R R hR hR β hβ
  obtain ⟨A, hA⟩ := exists_rotation (-(e : Amb (d + 1)))
    (by rw [norm_neg, norm_eq_of_mem_sphere])
  have hA0 (v : Amb (d + 1)) : (A v) 0 = -⟪(e : Amb (d + 1)), v⟫ := by
    rw [← hA, inner_neg_left]
  have hb0 (y : Site R R) : (A (b y)) 0 = 0 := by rw [hA0, hb, neg_zero]
  let ζ : Site R R × Fin (d + 1) → ℂ := fun k =>
    Fin.cases (motive := fun _ => ℂ) (Complex.I * a k.1)
      (fun j => z * ((A (b k.1)) j.succ : ℂ)) k.2
  have hζ0 (y : Site R R) : ζ (y, 0) = Complex.I * a y := rfl
  have hζs (y : Site R R) (j : Fin d) : ζ (y, j.succ) = z * ((A (b y)) j.succ : ℂ) := by
    simp [ζ]
  have hcone : ∀ y : Site R R, (∀ k : Fin (d + 1), ζ (y, k) = 0) ∨
      (0 < (ζ (y, 0)).im ∧ ∑ k : Fin d, (ζ (y, k.succ)).im ^ 2 < (ζ (y, 0)).im ^ 2) := by
    intro y
    rcases (ha y).eq_or_lt with h | h
    · have hby : b y = 0 := by
        have h1 := hab y
        rw [← h] at h1
        by_contra hne
        exact absurd h1 (not_le.2 (mul_pos ((abs_nonneg _).trans_lt hz) (norm_pos_iff.2 hne)))
      refine Or.inl fun k => ?_
      induction k using Fin.cases with
      | zero => rw [hζ0, ← h]; simp
      | succ j => rw [hζs, hby, map_zero]; simp
    refine Or.inr ⟨by rw [hζ0]; simpa using h, ?_⟩
    have him (k : Fin d) : (ζ (y, k.succ)).im = z.im * (A (b y)) k.succ := by
      rw [hζs, Complex.im_mul_ofReal]
    have h0 : (ζ (y, 0)).im = a y := by rw [hζ0]; simp
    simp only [him, h0]
    rw [sum_sq_succ A (b y) (hb0 y), ← sq_abs z.im, ← mul_pow]
    refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
    rcases eq_or_ne (b y) 0 with hby | hby
    · rw [hby, norm_zero, mul_zero]
      exact h
    exact (mul_lt_mul_of_pos_right hz (norm_pos_iff.2 hby)).trans_le (hab y)
  have hne := normalizedTransform_ne_zero _ hg hd ζ hcone
  rw [(RotorTransformNormalization.proof d (Site R R) _ ζ).2, hlaw] at hne
  have hcont : Continuous fun q : Config (Site R R) (d + 1) => Complex.exp (rotorSource ζ q) := by
    unfold rotorSource
    fun_prop
  rw [← integral_rotConfig β e A _ hcont] at hne
  refine fun h => hne (Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)) h)
  refine congrArg Complex.exp ?_
  dsimp only [rotorSource]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : (rotConfig A q y : Amb (d + 1)) = A (q y) := rfl
  simp only [h0, hζ0, hζs]
  rw [inner_split A (b y), hb0, hA0, zero_mul, zero_add, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  · push_cast
    linear_combination (-((a y : ℂ) * ((⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫ : ℝ) : ℂ))) *
      Complex.I_mul_I
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

/-- Real-rooted approximants on the imaginary segment, P2:L5268–5270. -/
theorem torus_approximants (y₀ : ℝ) (hy : |y₀| < r) :
    ∃ p : ℕ → Polynomial ℝ,
      (∀ j, (p j).eval 0 = 1 ∧
        (∀ z : ℂ, Polynomial.aeval (-z) (p j) = Polynomial.aeval z (p j)) ∧
        ∀ z : ℂ, Polynomial.aeval z (p j) = 0 → z.im = 0) ∧
      TendstoLocallyUniformly (fun j z => Polynomial.aeval z (p j))
        (fun s : ℂ => ∫ q, Complex.exp (Complex.I * s *
          (((∑ y, a y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫ : ℝ) : ℂ) +
            Complex.I * y₀ * ((∑ y, ⟪b y, (q y : Amb (d + 1))⟫ : ℝ) : ℂ)))
          ∂torusLaw β R R (d + 1)) atTop := by
  obtain ⟨hg, hlaw⟩ := RotorTorusLaw.proof (d + 1) (Nat.succ_pos d) R R hR hR β hβ
  obtain ⟨A, hA⟩ := exists_rotation (e : Amb (d + 1)) (by rw [norm_eq_of_mem_sphere])
  have hb0 (y : Site R R) : (A (b y)) 0 = 0 := by rw [← hA, hb]
  let v : Site R R × Fin (d + 1) → ℝ := fun k =>
    Fin.cases (motive := fun _ => ℝ) (a k.1) (fun j => -y₀ * (A (b k.1)) j.succ) k.2
  have hv0 (y : Site R R) : v (y, 0) = a y := rfl
  have hvs (y : Site R R) (j : Fin d) : v (y, j.succ) = -y₀ * (A (b y)) j.succ := by
    simp [v]
  have hcone : ∀ y : Site R R, (∀ k : Fin (d + 1), v (y, k) = 0) ∨
      (0 < v (y, 0) ∧ ∑ k : Fin d, v (y, k.succ) ^ 2 < v (y, 0) ^ 2) := by
    intro y
    rcases (ha y).eq_or_lt with h | h
    · have hby : b y = 0 := by
        have h1 := hab y
        rw [← h] at h1
        by_contra hne
        exact absurd h1 (not_le.2 (mul_pos ((abs_nonneg _).trans_lt hy) (norm_pos_iff.2 hne)))
      refine Or.inl fun k => ?_
      induction k using Fin.cases with
      | zero => rw [hv0, ← h]
      | succ j => rw [hvs, hby, map_zero]; simp
    refine Or.inr ⟨by rwa [hv0], ?_⟩
    simp only [hvs, hv0]
    rw [sum_sq_succ A (b y) (hb0 y), neg_sq, ← sq_abs y₀, ← mul_pow]
    refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
    rcases eq_or_ne (b y) 0 with hby | hby
    · rw [hby, norm_zero, mul_zero]
      exact h
    exact (mul_lt_mul_of_pos_right hy (norm_pos_iff.2 hby)).trans_le (hab y)
  obtain ⟨p, hp, hlim⟩ := exists_line_approximants _ hg hd v hcone
  refine ⟨p, hp, ?_⟩
  refine (congrArg (fun F => TendstoLocallyUniformly
    (fun j z => Polynomial.aeval z (p j)) F atTop) (funext fun s => ?_)).mp hlim
  rw [(RotorTransformNormalization.proof d (Site R R) _ _).2, hlaw]
  have hcont : Continuous fun q : Config (Site R R) (d + 1) =>
      Complex.exp (rotorSource (fun k => s * (v k : ℂ)) q) := by
    unfold rotorSource
    fun_prop
  rw [← integral_rotConfig β e A _ hcont]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  refine congrArg Complex.exp ?_
  dsimp only [rotorSource]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : (rotConfig A q y : Amb (d + 1)) = A (q y) := rfl
  simp only [h0, hv0, hvs]
  rw [inner_split A (b y), hb0, hA, zero_mul, zero_add, Complex.ofReal_sum, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · push_cast
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    linear_combination (-(s * y₀ * ((A (b y)) k.succ : ℂ) * ((A (q y)) k.succ : ℂ))) *
      Complex.I_mul_I

end SigmaModel.TiltMicroscopicUpper
