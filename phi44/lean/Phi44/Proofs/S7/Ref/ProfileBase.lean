module

public import Phi44.Proofs.S7.Ref.ProfileReal
public import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.Stiffness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Level-zero profile estimates

Paper line 671. The folded profile is sampled on the coarse torus,
and the coarse distance is converted back to the scaled fine distance.
-/

open Complex

namespace Phi44.Proofs

/-- Level-zero conditional means, stiffness derivatives, and individual
fine differences decay with the scaled fine distance. -/
public theorem condMean_zero_decay (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hpoisson : TorusPoissonSummation.Stmt) (hcontour : ContourShift.periodic.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (x : TorusSite (b ^ m * N)) (y : TorusSite N),
        let s : ℝ := (b : ℝ) ^ m
        let R := Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / s)
        |condMean b 0 m N ν t x y| ≤ K * s⁻¹ * R ∧
        |deriv (fun a => condMean b 0 m N a t x y) ν| ≤ K * s⁻¹ * R ∧
        ∀ i, |condMean b 0 m N ν t (x + unitSite i) y - condMean b 0 m N ν t x y| ≤
          K * (s ^ 2)⁻¹ * R := by
  obtain ⟨r, hr, K, hK, hkernel⟩ := refProfileKernel_decay hpoisson hcontour
  refine ⟨r / 2, half_pos hr, K * Real.exp (2 * r), by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν hν t ht x y
  simp only [← Nat.cast_pow]
  let s := b ^ m
  simp only [Nat.cast_pow (α := ℝ) (b ^ m) 2]
  let S : ℝ := (s : ℝ)
  let R := Real.exp (-(r / 2) * torusDist x (scaleSite s y) / S)
  change |condMean b 0 m N ν t x y| ≤ K * Real.exp (2 * r) * S⁻¹ * R ∧
    |deriv (fun a => condMean b 0 m N a t x y) ν| ≤ K * Real.exp (2 * r) * S⁻¹ * R ∧
    ∀ i, |condMean b 0 m N ν t (x + unitSite i) y - condMean b 0 m N ν t x y| ≤
      K * Real.exp (2 * r) * (S ^ 2)⁻¹ * R
  obtain ⟨u, d, hx, hd, hxdu⟩ := profileOffset_exists x
  have hdist := profileDistance_le x u y hxdu
  have hR : Real.exp (-r * torusDist u y) ≤ Real.exp (2 * r) * R := by
    dsimp only [R]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left hdist hr.le]
  let F (i : Option (Fin 4)) (a : ℂ) := refProfileKernel s N (tau b m) a t d i u y
  have hF (i : Option (Fin 4)) :
      DifferentiableAt ℂ (F i) ν ∧
      ‖F i ν‖ ≤ K * (Real.exp (2 * r) * R) ∧ ‖deriv (F i) ν‖ ≤ K * (Real.exp (2 * r) * R) := by
    have H := hkernel s N hodd.pow (tau b m) (tau_mem_Icc hb m) ν hν t ⟨ht.1.le, ht.2⟩ d hd i u y
    have h := mul_le_mul_of_nonneg_left hR hK.le
    exact ⟨H.1, H.2.1.trans h, H.2.2.trans h⟩
  have hval (a : ℝ) (ha' : a ∈ Set.Icc (1 / 2 : ℝ) 2) :
      (s : ℂ)⁻¹ * F none a = (condMean b 0 m N a t x y : ℂ) :=
    refProfileKernel_ofReal hp ha hf hb hodd hN m ha' ht x u y d hx
  have hdif (i : Fin 4) : (((s : ℂ) ^ 2)⁻¹ * F (some i) ν) =
      ((condMean b 0 m N ν t (x + unitSite i) y - condMean b 0 m N ν t x y : ℝ) : ℂ) :=
    refProfileKernel_difference_ofReal hp ha hf hb hodd hN m hν ht x u y d hx i
  have hS : 0 < S := Nat.cast_pos.mpr (NeZero.pos s)
  refine ⟨?_, ?_, fun i => ?_⟩
  · have hh := congrArg norm (hval ν hν)
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_real, Real.norm_eq_abs] at hh
    rw [← hh]
    exact (mul_le_mul_of_nonneg_left (hF none).2.1 (inv_nonneg.mpr hS.le)).trans_eq (by ring)
  · let G (a : ℂ) := (s : ℂ)⁻¹ * F none a
    have hG : HasDerivAt G ((s : ℂ)⁻¹ * deriv (F none) ν) (ν : ℂ) :=
      (hF none).1.hasDerivAt.const_mul _
    have hrG := hG.real_of_complex.hasDerivWithinAt (s := Set.Icc (1 / 2 : ℝ) 2)
    have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
    have hrJ := (condMean_differentiableAt_stiffness b 0 m N (Nat.zero_le m) ν t hνpos ht.1 x y).hasDerivAt
    have he (a : ℝ) (ha' : a ∈ Set.Icc (1 / 2 : ℝ) 2) : (G a).re = condMean b 0 m N a t x y := by
      unfold G
      rw [hval a ha', ofReal_re]
    have hu := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 2) ν hν
    have hh := hrG.congr_of_mem (fun a ha' => (he a ha').symm) hν
    rw [← hrJ.hasDerivWithinAt.derivWithin hu, hh.derivWithin hu]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hF none).2.2 (inv_nonneg.mpr hS.le)).trans_eq (by ring)
  · have hh := congrArg norm (hdif i)
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_real, Real.norm_eq_abs] at hh
    rw [← hh]
    exact (mul_le_mul_of_nonneg_left (hF (some i)).2.1 (inv_nonneg.mpr (sq_nonneg S))).trans_eq (by ring)

end Phi44.Proofs
