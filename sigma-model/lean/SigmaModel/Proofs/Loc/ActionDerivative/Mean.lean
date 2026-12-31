module

public import SigmaModel.Proofs.Loc.ActionDerivative.Output
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth extension of the mean direction used in `LocBlockDerivative`
on the active selector branch (L2758). -/

@[expose] public section

namespace SigmaModel.LocDerivative

noncomputable section

def radiusSq {n : ℕ} (u : Amb n) : ℝ :=
  ‖u‖ ^ 2 + (1 - Real.smoothTransition (16 * ‖u‖ ^ 2 - 1)) / 16

def radius {n : ℕ} (u : Amb n) : ℝ := Real.sqrt (radiusSq u)
def meanDirection {n : ℕ} (u : Amb n) : Amb n := (radius u)⁻¹ • u

private theorem norm_sq_le_radiusSq {n : ℕ} (u : Amb n) : ‖u‖ ^ 2 ≤ radiusSq u := by
  unfold radiusSq
  linarith [Real.smoothTransition.le_one (16 * ‖u‖ ^ 2 - 1)]

private theorem radiusSq_pos {n : ℕ} (u : Amb n) : 0 < radiusSq u := by
  rcases eq_or_ne u 0 with rfl | h
  · norm_num [radiusSq, Real.smoothTransition.zero_of_nonpos]
  · exact (pow_pos (norm_pos_iff.mpr h) 2).trans_le (norm_sq_le_radiusSq u)

private theorem radius_pos {n : ℕ} (u : Amb n) : 0 < radius u :=
  Real.sqrt_pos.mpr (radiusSq_pos u)

theorem radius_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radius : Amb n → ℝ) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (radiusSq : Amb n → ℝ) := by
    unfold radiusSq
    have hn := contDiff_norm_sq ℝ (E := Amb n) (n := (⊤ : ℕ∞))
    exact hn.add ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hn).sub contDiff_const))).div_const 16)
  exact contDiff_iff_contDiffAt.mpr fun u =>
    (Real.contDiffAt_sqrt (radiusSq_pos u).ne').comp u hs.contDiffAt

theorem meanDirection_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (meanDirection : Amb n → Amb n) :=
  ((radius_smooth n).inv fun u => (radius_pos u).ne').smul contDiff_id

theorem norm_meanDirection_le {n : ℕ} (u : Amb n) : ‖meanDirection u‖ ≤ 1 := by
  have hle : ‖u‖ ≤ radius u := by
    simpa [radius, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg u)] using
      Real.sqrt_le_sqrt (norm_sq_le_radiusSq u)
  rw [meanDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos u).le),
    inv_mul_eq_div, div_le_one (radius_pos u)]
  exact hle

private theorem radius_eq {n : ℕ} (u : Amb n) (hu : 1 / 8 ≤ ‖u‖ ^ 2) :
    radius u = ‖u‖ := by
  unfold radius radiusSq
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_div, add_zero,
    Real.sqrt_sq (norm_nonneg u)]

theorem selector_radius {n : ℕ} (u : Amb n) : selector (radius u) = selector ‖u‖ := by
  by_cases h : 1 / 8 ≤ ‖u‖ ^ 2
  · rw [radius_eq u h]
  · have he : radiusSq u ≤ (1 / 2 : ℝ) ^ 2 := by
      unfold radiusSq
      linarith [Real.smoothTransition.nonneg (16 * ‖u‖ ^ 2 - 1)]
    have hsel := Bg.SelectorFlatDeriv.proof.2.2.1
    rw [hsel _ (by
      simpa [radius, Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))] using
        Real.sqrt_le_sqrt he), hsel _ (by
      nlinarith [norm_nonneg u, not_le.mp h])]

theorem selector_direction {n : ℕ} (u : Amb n) (h : selector ‖u‖ ≠ 0) :
    meanDirection u = meanDir u := by
  have hu : 1 / 2 < ‖u‖ := lt_of_not_ge fun hle => h (Bg.SelectorFlatDeriv.proof.2.2.1 _ hle)
  rw [meanDirection, meanDir, radius_eq _ (by nlinarith)]

theorem bounded_composition {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) (f : D → F) (K : Set D)
    (hK : IsCompact K) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (v : E → D) (x : E) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) v → v x ∈ K →
      JetBound r v x 1 B → ∀ j ≤ r, 1 ≤ j →
        ‖iteratedFDeriv ℝ j (f ∘ v) x‖ ≤ (C * B) ^ j := by
  classical
  choose M hM using fun j : ℕ => hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  let A := 1 + ∑ j ∈ Finset.range (r + 1), max (M j) 0
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨r.factorial * A, ?_, ?_⟩
  · have hr : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    exact one_le_mul_of_one_le_of_one_le hr hA
  intro E _ _ v x B hv hx hvj j hj hj₁
  have hcomp := norm_comp_at (hv.contDiffAt.of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (hf.contDiffAt.of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) (C := A) (B := B)
    (fun i hi => (hM i _ hx).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (f := fun k => max (M k) 0) (fun k _ => le_max_right _ _)
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))))
    (fun i _ hi => by simpa using hvj i (hi.trans hj))
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hvj 1 (by omega))
  refine hcomp.trans ?_
  rw [mul_pow]
  have hfac : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hfac (by linarith)).trans
    (le_pow_of_one_le (one_le_mul_of_one_le_of_one_le ?_ hA) hj₁)) (pow_nonneg hB _)
  exact_mod_cast Nat.factorial_pos r

end

end SigmaModel.LocDerivative
