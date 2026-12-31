module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Defs.S8a.StepObjectsZ4
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44.Proofs.S8a.Z4Totals.Series
import Phi44.Proofs.S8a.Z4Totals.Mesh
import Phi44.Proofs.S8a.Z4Totals.KernelSums
import Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# The mass-derivative moment on a stiffness interval

Differentiate the conditional-mean contraction and sum its weighted kernel.
The convolution estimate uses the mesh-scale exponential sum to cancel the
powers of the block width (paper line 1758).
-/

namespace Phi44.Proofs.Z4Totals

private theorem product_exp {s : ℕ} [NeZero s] {a : ℝ} (ha : 0 < a) (x y : Site) :
    Real.exp (-a * (siteNorm x / (s : ℝ))) *
      Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ))) ≤
    Real.exp (-(a / 2) * siteNorm y) * Real.exp (-(a / 2) * (siteNorm x / (s : ℝ))) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hy := refZ4_siteNorm_sub_le ((s : ℤ) • y) x 0
  rw [sub_zero, sub_zero, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm _ x] at hy
  have hh : siteNorm y ≤ siteNorm x / (s : ℝ) + siteNorm (x - (s : ℤ) • y) / (s : ℝ) := by
    rw [← add_div, le_div_iff₀ hs, mul_comm, add_comm]
    exact hy
  have h0 := div_nonneg (refZ4_siteNorm_nonneg (x - (s : ℤ) • y)) hs.le
  nlinarith only [mul_le_mul_of_nonneg_left hh ha.le, mul_nonneg ha.le h0]

private theorem weighted_contraction {s : ℕ} [NeZero s] {a A B : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hmesh : Summable (fun x : Site => Real.exp (-(a / 2) * (siteNorm x / (s : ℝ)))) ∧
      ∑' x : Site, Real.exp (-(a / 2) * (siteNorm x / (s : ℝ))) ≤ (s : ℝ) ^ 4 * B)
    {I : Set ℝ} (hI : Convex ℝ I)
    {J : ℝ → Site → Site → ℝ} {K : ℝ → Site → ℝ}
    (hJ : ∀ u ∈ I, ∀ x y, DifferentiableAt ℝ (fun v => J v x y) u ∧
      |J u x y| + |deriv (fun v => J v x y) u| ≤
        A * (s : ℝ)⁻¹ * Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ))))
    (hK : ∀ u ∈ I, ∀ y, K u y = ((s : ℝ) ^ 2)⁻¹ * ∑' x, J u x 0 * J u x y) :
    ∀ u ∈ I, ∀ y, ∃ D : ℝ, HasDerivWithinAt (fun v => K v y) D I u ∧
      |K u y| ≤ (A ^ 2 * B) * Real.exp (-(a / 2) * siteNorm y) ∧
      |D| ≤ (2 * A ^ 2 * B) * Real.exp (-(a / 2) * siteNorm y) := by
  intro u hu y
  let W (x : Site) := (A * (s : ℝ)⁻¹) ^ 2 * Real.exp (-(a / 2) * siteNorm y) *
      Real.exp (-(a / 2) * (siteNorm x / (s : ℝ)))
  let f (x : Site) (v : ℝ) := J v x 0 * J v x y
  let f' (x : Site) (v : ℝ) := deriv (fun w => J w x 0) v * J v x y +
    J v x 0 * deriv (fun w => J w x y) v
  have hW : Summable W := hmesh.1.mul_left _
  have hp (v : ℝ) (hv : v ∈ I) (x : Site) :
      ‖f x v‖ ≤ W x ∧ ‖f' x v‖ ≤ 2 * W x := by
    have hh (z : Site) : |J v x z| ≤ A * (s : ℝ)⁻¹ *
        Real.exp (-a * (siteNorm (x - (s : ℤ) • z) / (s : ℝ))) ∧
        |deriv (fun w => J w x z) v| ≤ A * (s : ℝ)⁻¹ *
        Real.exp (-a * (siteNorm (x - (s : ℤ) • z) / (s : ℝ))) := by
      have h := (hJ v hv x z).2
      exact ⟨by linarith only [h, abs_nonneg (deriv (fun w => J w x z) v)], by linarith only [h, abs_nonneg (J v x z)]⟩
    have hprod {p q : ℝ} (hp : |p| ≤ A * (s : ℝ)⁻¹ * Real.exp (-a * (siteNorm x / (s : ℝ))))
        (hq : |q| ≤ A * (s : ℝ)⁻¹ * Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ)))) :
        |p * q| ≤ W x := by
      rw [abs_mul]
      refine (mul_le_mul hp hq (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = (A * (s : ℝ)⁻¹) ^ 2 * (Real.exp (-a * (siteNorm x / (s : ℝ))) *
          Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ)))) := by ring
        _ ≤ _ := by
          unfold W
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (product_exp (s := s) ha x y) (sq_nonneg _)
    obtain ⟨hx, hx'⟩ := hh 0
    simp only [smul_zero, sub_zero] at hx hx'
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨hprod hx (hh y).1, ?_⟩
    unfold f'
    linarith only [abs_add_le (deriv (fun w => J w x 0) v * J v x y)
      (J v x 0 * deriv (fun w => J w x y) v), hprod hx' (hh y).1, hprod hx (hh y).2]
  have hf (v : ℝ) (hv : v ∈ I) : Summable fun x => f x v :=
    hW.of_norm_bounded fun x => (hp v hv x).1
  have hfd := hasDerivWithinAt_tsum_on_convex (f := f) (f' := f') hI hu (hW.mul_left 2) hf
    (fun x v hv => (((hJ v hv x 0).1.hasDerivAt.mul (hJ v hv x y).1.hasDerivAt)).hasDerivWithinAt)
    (fun x v hv => (hp v hv x).2)
  let d := ((s : ℝ) ^ 2)⁻¹
  have hd : 0 ≤ d := by positivity
  have hWsum : d * (∑' x, W x) ≤ A ^ 2 * B * Real.exp (-(a / 2) * siteNorm y) := by
    change d * (∑' x, _ * Real.exp (-(a / 2) * (siteNorm x / (s : ℝ)))) ≤ _
    rw [tsum_mul_left, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hmesh.2 (by positivity)).trans_eq ?_
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    dsimp [d]
    field_simp [hs]
  refine ⟨d * ∑' x, f' x u, (hfd.const_mul d).congr (fun v hv => hK v hv y) (hK u hu y), ?_, ?_⟩
  · rw [hK u hu y, abs_mul, abs_of_nonneg hd]
    have h' := hW.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => (hp u hu x).1)
    have hle := (norm_tsum_le_tsum_norm h').trans (h'.tsum_le_tsum (fun x => (hp u hu x).1) hW)
    rw [Real.norm_eq_abs] at hle
    exact (mul_le_mul_of_nonneg_left hle hd).trans hWsum
  · rw [abs_mul, abs_of_nonneg hd]
    have h' := (hW.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => (hp u hu x).2)
    have hle := mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm h').trans (h'.tsum_le_tsum (fun x => (hp u hu x).2) (hW.mul_left 2))) hd
    rw [tsum_mul_left, Real.norm_eq_abs] at hle
    linarith only [hle, hWsum]

/-- The mass moment and its stiffness derivative within the full allowed
stiffness interval have an absolute bound. -/
public theorem mass_moment_within (h : GaussianReference.onZ4.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ D : ℝ, HasDerivWithinAt (fun v => secondMomentZ4 (refInvDerivTZ4 b m v t)) D
        (Set.Icc (1 / 2 : ℝ) 2) ν ∧
        |secondMomentZ4 (refInvDerivTZ4 b m ν t)| + |D| ≤ B := by
  obtain ⟨a, ha, C, hC, h⟩ := h
  obtain ⟨B, hB, hmesh⟩ := scaled_exp_sum (half_pos ha)
  let E (y : Site) := Real.exp (-(a / 2) * siteNorm y)
  let S := ∑' y : Site, (y 0 : ℝ) ^ 2 * E y
  have hS : Summable (fun y : Site => (y 0 : ℝ) ^ 2 * E y) :=
    weighted_summable zero_le_one (half_pos ha) (fun y => by simp [E])
  have hS₀ : 0 ≤ S := tsum_nonneg fun _ => by dsimp [E]; positivity
  refine ⟨3 * (C ^ 2 * B) * S + 1, by positivity, ?_⟩
  intro b _ hb ho m ν hν t ht
  let J (u : ℝ) := condMeanZ4 b 0 m u t
  let K (u : ℝ) := refInvDerivTZ4 b m u t
  have hh (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) := h b hb ho m u hu t ht
  have hJ (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
      DifferentiableAt ℝ (fun v => J v x y) u ∧
      |J u x y| + |deriv (fun v => J v x y) u| ≤
        C * ((b ^ m : ℕ) : ℝ)⁻¹ *
          Real.exp (-a * (siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / ((b ^ m : ℕ) : ℝ))) := by
    obtain ⟨_, _, hd, _, _, hprof, _⟩ := hh u hu
    refine ⟨hd 0 (Nat.zero_le m) x y, ?_⟩
    have H := hprof 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero] at H
    rw [Nat.cast_pow]
    rw [show -a * (siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / (b : ℝ) ^ m) =
      -a * siteNorm (x - ((b ^ m : ℕ) : ℤ) • y) / (b : ℝ) ^ m by ring]
    exact (le_add_of_nonneg_right (by positivity)).trans H
  have hK (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (y : Site) :
      K u y = ((((b ^ m : ℕ) : ℝ)) ^ 2)⁻¹ * ∑' x, J u x 0 * J u x y := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hcon, _⟩ := hh u hu
    simpa only [K, J, refInvDerivTZ4, sub_zero, Nat.cast_pow, mul_comm (condMeanZ4 b 0 m u t _ y)] using
      (hcon y 0).2.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hc := weighted_contraction ha hC.le hB.le (hmesh (b ^ m)) (convex_Icc _ _) hJ hK
  choose D hD hvalue hderiv using hc
  let M := C ^ 2 * B
  have hM : 0 ≤ M := by positivity
  have H (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (y : Site) :
      ‖(y 0 : ℝ) ^ 2 * K u y‖ ≤ M * ((y 0 : ℝ) ^ 2 * E y) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hvalue u hu y) (sq_nonneg _)
  have H' (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (y : Site) :
      ‖(y 0 : ℝ) ^ 2 * D u hu y‖ ≤ (2 * M) * ((y 0 : ℝ) ^ 2 * E y) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by convert hderiv u hu y using 1; unfold M; ring) (sq_nonneg _)
  let D₀ (u : ℝ) (y : Site) := if hu : u ∈ Set.Icc (1 / 2 : ℝ) 2 then D u hu y else 0
  have hD₀ (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (y : Site) : D₀ u y = D u hu y :=
    dite_eq_left hu
  have hdiff := hasDerivWithinAt_tsum_on_convex
    (f := fun y u => (y 0 : ℝ) ^ 2 * K u y) (f' := fun y u => (y 0 : ℝ) ^ 2 * D₀ u y)
    (convex_Icc _ _) hν (hS.mul_left (2 * M))
    (fun u hu => (hS.mul_left M).of_norm_bounded (H u hu))
    (fun y u hu => by rw [hD₀ u hu y]; exact (hD u hu y).const_mul _)
    (fun y u hu => by rw [hD₀ u hu y]; exact H' u hu y)
  let d := ∑' y : Site, (y 0 : ℝ) ^ 2 * D₀ ν y
  refine ⟨d, hdiff, ?_⟩
  have hbound {f : Site → ℝ} {a : ℝ} (hf : ∀ y, ‖f y‖ ≤ a * ((y 0 : ℝ) ^ 2 * E y)) :
      |∑' y, f y| ≤ a * S := by
    have H₁ := (hS.mul_left a).of_nonneg_of_le (fun _ => norm_nonneg _) hf
    have H₂ := (norm_tsum_le_tsum_norm H₁).trans (H₁.tsum_le_tsum hf (hS.mul_left a))
    simpa only [Real.norm_eq_abs, tsum_mul_left] using H₂
  have e₁ : |secondMomentZ4 (K ν)| ≤ M * S := hbound (H ν hν)
  have e₂ : |d| ≤ 2 * M * S := hbound (fun y => by rw [hD₀ ν hν y]; exact H' ν hν y)
  linarith only [e₁, e₂]

end Phi44.Proofs.Z4Totals
