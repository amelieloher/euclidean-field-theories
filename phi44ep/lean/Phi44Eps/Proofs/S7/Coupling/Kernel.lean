module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Rescaled heat kernel tests

The bounded Lipschitz extension used in the proof of Proposition 7.7,
paper lines 2044–2048, from the lattice estimates at lines 969–974.
-/

public noncomputable section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Coupling

/-- The kernel in rescaled units, evaluated at a lattice argument. -/
@[expose] def scaledKernel (R : ℝ) (x : Site) : ℝ := R ^ 3 * smoothingKernel R x

theorem scaledKernel_nonneg {R : ℝ} (hR : 0 ≤ R) (x : Site) : 0 ≤ scaledKernel R x :=
  mul_nonneg (pow_nonneg hR _) (Kernels.heatKernel_nonneg (sq_nonneg R) x)

theorem scaledSite_norm {R : ℝ} (hR : 0 < R) (x : Site) :
    ‖scaledSite R x‖ = siteNorm x / R := by
  rw [scaledSite, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le),
    siteNorm, div_eq_mul_inv, mul_comm]

theorem scaledSite_add_eq (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_add]

private theorem scaledSite_sub_eq (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_sub]

private theorem scaledSite_inj {R : ℝ} (hR : 0 < R) : Function.Injective (scaledSite R) := by
  intro x y h
  funext k
  have he := congrArg (fun z : Space => z k) h
  simpa [scaledSite, siteToSpace, hR.ne'] using he

private theorem abs_step_le {F : Site → ℝ} {D : ℝ}
    (hF : ∀ (i : Fin 3) x, |F (x + Pi.single i 1) - F x| ≤ D)
    (i : Fin 3) (x : Site) (a : ℤ) :
    |F (x + Pi.single i a) - F x| ≤ D * |(a : ℝ)| := by
  have hnat (x : Site) (n : ℕ) :
      |F (x + Pi.single i (n : ℤ)) - F x| ≤ D * (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, Pi.single_add, ← add_assoc, mul_add, mul_one]
      exact (abs_sub_le _ _ _).trans (add_le_add (hF i _) ih) |>.trans_eq (add_comm _ _)
  have haabs : |(a : ℝ)| = (a.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [haabs]
  obtain ha | ha := Int.natAbs_eq a
  · simpa only [← ha] using hnat x a.natAbs
  · have e : x + Pi.single i a + Pi.single i (a.natAbs : ℤ) = x := by
      rw [add_assoc, ← Pi.single_add, show a + (a.natAbs : ℤ) = 0 by omega, Pi.single_zero, add_zero]
    have hb := hnat (x + Pi.single i a) a.natAbs
    rwa [e, abs_sub_comm] at hb

private theorem abs_lattice_sub_le {F : Site → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ (i : Fin 3) x, |F (x + Pi.single i 1) - F x| ≤ D) (x y : Site) :
    |F x - F y| ≤ (3 * D) * siteNorm (x - y) := by
  let d := x - y
  have hsum (s : Finset (Fin 3)) :
      |F (y + ∑ i ∈ s, Pi.single i (d i)) - F y| ≤ D * ∑ i ∈ s, |(d i : ℝ)| := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, ← add_assoc, add_right_comm y, mul_add]
      exact (abs_sub_le _ _ _).trans <| add_le_add (abs_step_le hF i _ _) ih
  have he : (∑ i : Fin 3, Pi.single i (d i)) = d := Finset.univ_sum_single d
  have h := hsum univ
  rw [he, show y + d = x by dsimp [d]; abel] at h
  refine h.trans ?_
  calc
    _ ≤ D * ∑ _i : Fin 3, siteNorm d :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => KernelBounds.abs_coord_le_siteNorm d i) hD
    _ = _ := by simp [d]; ring

private theorem heat_upper_and_step :
    ∃ B > (0 : ℝ), ∀ R : ℝ, 1 ≤ R →
      (∀ x, |scaledKernel R x| ≤ B) ∧
      ∀ (i : Fin 3) x, |scaledKernel R (x + Pi.single i 1) - scaledKernel R x| ≤ B / R := by
  obtain ⟨B₀, h₀⟩ := heatKernelBounds.1 0 1 one_pos
  obtain ⟨B₁, h₁⟩ := heatKernelBounds.1 1 1 one_pos
  let B := 1 + |B₀| + |B₁|
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₀ : B₀ ≤ B := by dsimp [B]; linarith only [le_abs_self B₀, abs_nonneg B₁]
  have hB₁ : B₁ ≤ B := by dsimp [B]; linarith only [le_abs_self B₁, abs_nonneg B₀]
  refine ⟨B, hB, fun R hR => ?_⟩
  have hR0 := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R + 1 by positivity)]
  have he (x : Site) : Real.exp (-(1 * siteNorm x / √(R ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold siteNorm; positivity))
  have hp₃ : (R ^ 2) ^ (-(3 / 2) : ℝ) = (R ^ 3)⁻¹ := by
    rw [KernelBounds.sq_rpow hR0, show 2 * (-(3 / 2) : ℝ) = -3 by norm_num,
      Real.rpow_neg hR0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp₄ : (R ^ 2) ^ (-(4 / 2) : ℝ) = (R ^ 4)⁻¹ := by
    rw [KernelBounds.sq_rpow hR0, show 2 * (-(4 / 2) : ℝ) = -4 by norm_num,
      Real.rpow_neg hR0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · intro x
    have hh := h₀ (R ^ 2) hR2 x [] rfl
    simp only [iteratedLatticeDiff, List.foldr_nil, Nat.cast_zero, add_zero, hp₃] at hh
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₀ (by positivity : 0 ≤ (R ^ 3)⁻¹)) (Real.exp_pos (-(1 * siteNorm x / √(R ^ 2)))).le
    rw [scaledKernel, smoothingKernel, abs_mul, abs_of_pos (pow_pos hR0 _)]
    calc
      _ ≤ R ^ 3 * (B * (R ^ 3)⁻¹ * Real.exp (-(1 * siteNorm x / √(R ^ 2)))) :=
        mul_le_mul_of_nonneg_left (hh.trans hb) (pow_nonneg hR0.le _)
      _ = B * Real.exp (-(1 * siteNorm x / √(R ^ 2))) := by field_simp
      _ ≤ B := mul_le_of_le_one_right hB.le (he x)
  · intro i x
    have hh := h₁ (R ^ 2) hR2 x [i] rfl
    simp only [iteratedLatticeDiff, List.foldr_cons, List.foldr_nil, Nat.cast_one, latticeDiff] at hh
    rw [show (3 : ℝ) + 1 = 4 by norm_num, hp₄] at hh
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₁ (by positivity : 0 ≤ (R ^ 4)⁻¹)) (Real.exp_pos (-(1 * siteNorm x / √(R ^ 2)))).le
    simp only [scaledKernel, smoothingKernel, ← mul_sub, abs_mul, abs_of_pos (pow_pos hR0 _)]
    calc
      _ ≤ R ^ 3 * (B * (R ^ 4)⁻¹ * Real.exp (-(1 * siteNorm x / √(R ^ 2)))) :=
        mul_le_mul_of_nonneg_left (hh.trans hb) (pow_nonneg hR0.le _)
      _ = (B / R) * Real.exp (-(1 * siteNorm x / √(R ^ 2))) := by field_simp
      _ ≤ B / R := mul_le_of_le_one_right (by positivity) (he x)

/-- A bounded Lipschitz extension, with a single absolute constant for both bounds. -/
theorem exists_scaledKernel_test :
    ∃ D : NNReal, 0 < D ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ f : Space → ℝ, LipschitzWith D f ∧ (∀ z, |f z| ≤ (D : ℝ)) ∧
        ∀ x, f (scaledSite R x) = scaledKernel R x := by
  classical
  obtain ⟨B, hB, h⟩ := heat_upper_and_step
  let D : NNReal := ⟨3 * B, by positivity⟩
  refine ⟨D, by change 0 < 3 * B; positivity, fun R hR => ?_⟩
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨hb, hs⟩ := h R hR
  let F (z : Space) := if hz : z ∈ Set.range (scaledSite R) then scaledKernel R (Classical.choose hz) else 0
  have he (x : Site) : F (scaledSite R x) = scaledKernel R x := by
    have hx : scaledSite R x ∈ Set.range (scaledSite R) := ⟨x, rfl⟩
    simp only [F, dite_eq_left hx, scaledSite_inj hR0 (Classical.choose_spec hx)]
  have hl : LipschitzOnWith D F (Set.range (scaledSite R)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [he x, he y, Real.dist_eq, dist_eq_norm, ← scaledSite_sub_eq, scaledSite_norm hR0]
    refine (abs_lattice_sub_le (div_nonneg hB.le hR0.le) hs x y).trans_eq ?_
    change 3 * (B / R) * siteNorm (x - y) = (3 * B) * (siteNorm (x - y) / R)
    ring
  obtain ⟨G, hG, hEq⟩ := hl.extend_real
  refine ⟨fun z => max (min (G z) B) 0, (hG.min_const B).max_const 0, ?_, ?_⟩
  · intro z
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (min_le_right _ _) hB.le).trans (by change B ≤ 3 * B; linarith only [hB])
  · intro x
    change max (min (G (scaledSite R x)) B) 0 = scaledKernel R x
    rw [← hEq (Set.mem_range_self x), he, min_eq_left ((le_abs_self _).trans (hb x)),
      max_eq_left (scaledKernel_nonneg hR0.le x)]

/-- A positive kernel lower bound on each fixed ball in the scaled coordinates. -/
theorem exists_scaledKernel_lower (a : ℝ) (ha : 0 < a) :
    ∃ r ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ R ≥ r, ∀ x : Site,
      ‖scaledSite R x‖ ≤ a → c ≤ scaledKernel R x := by
  obtain ⟨c, hc, C, h⟩ := heatKernelBounds.2.1 a ha
  let r := max 1 C
  refine ⟨r, le_max_left _ _, c, hc, fun R hR x hx => ?_⟩
  have h1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 := zero_lt_one.trans_le h1
  have hsq : R ≤ R ^ 2 := by nlinarith only [mul_nonneg hR0.le (sub_nonneg.mpr h1)]
  have ht := h (R ^ 2) (h1.trans hsq) ((le_max_right _ _).trans (hR.trans hsq)) x
  rw [Real.sqrt_sq hR0.le] at ht
  specialize ht ((div_le_iff₀ hR0).mp ((scaledSite_norm hR0 x).symm ▸ hx))
  rw [KernelBounds.sq_rpow hR0, show 2 * (-(3 / 2) : ℝ) = -3 by norm_num,
    Real.rpow_neg hR0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht
  calc
    c = R ^ 3 * (c * (R ^ 3)⁻¹) := by field_simp
    _ ≤ scaledKernel R x := mul_le_mul_of_nonneg_left ht (pow_nonneg hR0.le _)

end Phi44Eps.Proofs.Coupling
