module

public import Phi44Eps.Proofs.S9.LinearEquation.Laws
public import Phi44Eps.Proofs.S9.LinearEquation.Represent
public import Phi44Eps.Proofs.S9.Transfer.Rapid
import Phi44Eps.Proofs.S9.LinearEquation.Tail
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The directions of a family decay fast

The directions of a family (`IsFamily`), as functions on the lattice of one law, decay exponentially. So the series of the derivatives of `log Z` in these directions converge and may be rearranged (`rapid_family`). This is used for the forcing, paper `paper/phi44eps.tex`,
line 3180.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open Transfer

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

theorem fast_of_exp {F : Site → ℝ} {C c M : ℝ} (hc : 0 < c) (hM : 0 < M) (h : ∀ x, |F x| ≤ C * Real.exp (-(c * ‖scaledSite M x‖))) : Fast F := by
  intro n
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (Real.exp_pos _)
  refine ⟨C * (n.factorial * ((c * M⁻¹)⁻¹) ^ n * Real.exp (c * M⁻¹)), by positivity, fun x => (h x).trans ?_⟩
  have h1 := exp_le_pow (c := c * M⁻¹) (by positivity) (norm_nonneg (siteToSpace x) : 0 ≤ siteNorm x) n
  have h2 : c * ‖scaledSite M x‖ = c * M⁻¹ * siteNorm x := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, mul_assoc]
    rfl
  rw [h2, mul_assoc C]
  exact mul_le_mul_of_nonneg_left h1 hC

private theorem fast_direction (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (H : IsGoodLength ε N g lam r) {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (haq : IsFamily a q) (i : Fin 2) (s : Fin l) :
    Fast (lawSource ε N O i (direction ε r a q s)) := by
  obtain ⟨A, c, hc, ha⟩ := haq.decay
  have hM := one_pos.trans_le (H.one_le i)
  have hν : 0 < (N i * r) ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hM _
  set ν := (N i * r) ^ (-((3 + alphaExp ε) / 2))
  have hint := integrable_tail (half_pos hc)
  refine fast_of_exp (C := |A| * ν * Real.exp (c / 2) * ∫ b : Space, Real.exp (-(c / 2 * ‖b‖))) (half_pos hc) hM fun x => ?_
  rw [lawSource_direction O i (H.pos_law i) H.pos]
  set p := O i (scaledSite (N i * r) x) with hp
  have hn : ‖scaledSite (N i * r) x‖ = ‖p‖ := ((O i).norm_map _).symm
  rw [hn]
  have h1 (b : Space) : ‖a s b * unitSource ε (N i * r) (q s b ∘ O i) x‖ ≤ |A| * ν * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖p‖)) * Real.exp (-(c / 2 * ‖b‖)) := by
    have h2 : unitSource ε (N i * r) (q s b ∘ O i) x = ν * q s b p := rfl
    rw [h2, Real.norm_eq_abs]
    by_cases h3 : ‖p - b‖ ≤ 1
    · have h4 := KernelNorm.unitTest_abs_le (haq.test s b) p
      have h5 : ‖p‖ ≤ 1 + ‖b‖ := by
        have : ‖p‖ ≤ ‖p - b‖ + ‖b‖ := by simpa using norm_add_le (p - b) b
        linarith
      have h6 : Real.exp (-(c * ‖b‖)) ≤ Real.exp (c / 2) * Real.exp (-(c / 2 * ‖p‖)) * Real.exp (-(c / 2 * ‖b‖)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left h5 (half_pos hc).le
        linarith
      rw [abs_mul, abs_mul, abs_of_pos hν]
      calc _ ≤ (|A| * Real.exp (-(c * ‖b‖))) * (ν * 1) :=
            mul_le_mul ((ha s b).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)) (mul_le_mul_of_nonneg_left h4 hν.le) (mul_nonneg hν.le (abs_nonneg _)) (by positivity)
        _ = |A| * ν * Real.exp (-(c * ‖b‖)) := by ring
        _ ≤ |A| * ν * (Real.exp (c / 2) * Real.exp (-(c / 2 * ‖p‖)) * Real.exp (-(c / 2 * ‖b‖))) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    · rw [(haq.test s b).eq_zero p (not_le.1 h3), mul_zero, mul_zero, abs_zero]
      positivity
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall h1)).trans_eq ?_
  rw [integral_const_mul]
  ring

theorem rapid_family (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (H : IsGoodLength ε N g lam r) (hC : HasCumulants ε N g lam r K c) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {f : Space → ℝ} (hf : IsC2Source f)
    {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (haq : IsFamily a q) (i : Fin 2) :
    Rapid (lawJet ε N g lam i r) (lawSource ε N O i (scaled ε r f)) fun s => lawSource ε N O i (direction ε r a q s) where
  bound m hm n := by
    obtain ⟨C, Cl, cl, h⟩ := hC.bounds i
    obtain ⟨C', h1⟩ := h.jetBound hε (b := N i * r) (Set.singleton_subset_iff.2 ⟨H.one_le i, le_rfl⟩) hm n
    exact ⟨C', h1 _ rfl⟩
  source := by
    rw [lawSource_scaled O i (H.pos_law i) H.pos]
    exact isSource_unitSource (H.one_le i) (source_rotate (O i) hf)
  fast s := fast_direction O H haq i s

/-- A function with an exponential bound, as a function on the lattice. -/
theorem fast_scaled (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (H : IsGoodLength ε N g lam r) {u : Space → ℝ} {E : ℝ} {z : Space} (hu : ∀ w, |u w| ≤ E * Real.exp (-‖z - w‖)) (i : Fin 2) : Fast (lawSource ε N O i (scaled ε r u)) := by
  have hM := one_pos.trans_le (H.one_le i)
  have hν : 0 < (N i * r) ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hM _
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hu 0)) (Real.exp_pos _)
  refine fast_of_exp (C := (N i * r) ^ (-((3 + alphaExp ε) / 2)) * (E * Real.exp ‖z‖)) one_pos hM fun x => ?_
  rw [lawSource_scaled O i (H.pos_law i) H.pos, unitSource, Function.comp_apply, abs_mul, abs_of_pos hν, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hu _).trans ?_) hν.le
  rw [mul_assoc, ← Real.exp_add, one_mul, ← (O i).norm_map (scaledSite _ x)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hE
  have : ‖O i (scaledSite (N i * r) x)‖ ≤ ‖z‖ + ‖z - O i (scaledSite (N i * r) x)‖ := by simpa using norm_sub_le z (z - O i (scaledSite (N i * r) x))
  linarith

end Phi44Eps.Proofs.LinearEq
