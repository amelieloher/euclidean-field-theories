module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Uniform scaled jets of the evaluation legs in LowExpansionParts (L2036–L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Tools

private theorem tang_relative {n : ℕ} (e v : Sph n) :
    tang (e : Amb n) (v : Amb n) =
      ((v : Amb n) - e) -
        inner ℝ (e : Amb n) ((v : Amb n) - e) • (e : Amb n) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  simp only [tang, inner_sub_right, he, sub_smul, one_smul]
  abel

/-- A common chord and rotation bound controls the tangential legs after division by the
noise scale. The ambient noise legs are held fixed. -/
theorem leg_jet_of_chords (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (Z : Lattice → Amb n) (u B R : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → 1 ≤ R → X.eps⁻¹ * B ≤ R →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      (∀ x, ‖Z x‖ ≤ R) →
      ∀ a, JetAt r u (fun v => X.legs Y v Z a) V (C * R) := by
  obtain ⟨D, hD, hrel⟩ := relative_spin_bound n r
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  let C := D + 2 * D * (1 + Q ^ 2 * D ^ 2)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC : 1 ≤ C := hD.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro X Y V Z u B R hu hu1 huB hR hscale hch hZ a
  have hB : 0 ≤ B := hu.trans huB
  have hY : JetAt r u (fun v : Config Lattice n => (v Y : Amb n)) V D := by
    have h := hrel Lattice V Y 0 u 1 hu hu1 hu1 (by simp)
    simpa only [sub_zero, mul_one] using h
  have hDCR : D ≤ C * R := by
    have hDC : D ≤ C := le_add_of_nonneg_right (by positivity)
    exact hDC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hR)
  cases a with
  | pole =>
    exact jetAt_mono hY hDCR
  | noise x =>
    exact jetAt_mono (jetAt_const (r := r) (u := u) (V := V) (Z x))
      ((hZ x).trans (le_mul_of_one_le_left (zero_le_one.trans hR) hC))
  | out y =>
    by_cases hy : y ∈ Periods.plane.ball X.M' Y
    · have h₁ := hrel Lattice V y (V Y : Amb n) u B hu hu1 huB (hch y hy)
      have h₂ := hrel Lattice V Y (V Y : Amb n) u B hu hu1 huB (by
        simpa only [sub_self, norm_zero] using hB)
      have hd : JetAt r u (fun v : Config Lattice n => (v y : Amb n) - v Y)
          V (2 * D * B) := by
        convert jetAt_sub h₁ h₂ using 1
        · funext v
          abel
        · ring
      have hi := jetAt_inner hY hd
      have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Amb n →L[ℝ] Amb n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have ht := jetAt_sub hd (jetAt_bilinear _ hL hi hY)
      simp only [StepData.legs, legValue, hy, ite_true, tang_relative]
      apply jetAt_mono (jetAt_smul ht X.eps⁻¹)
      have he : 0 ≤ X.eps⁻¹ := by unfold StepData.eps; positivity
      rw [abs_of_nonneg he]
      change X.eps⁻¹ * (2 * D * B + Q * (Q * D * (2 * D * B)) * D) ≤ C * R
      calc
        _ = 2 * D * (1 + Q ^ 2 * D ^ 2) * (X.eps⁻¹ * B) := by ring
        _ ≤ 2 * D * (1 + Q ^ 2 * D ^ 2) * R :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hD0) (zero_le_one.trans hR)
    · simp only [StepData.legs, legValue, hy, ite_false]
      exact jetAt_mono (jetAt_const (r := r) (u := u) (V := V) (0 : Amb n)) (by
        rw [norm_zero]
        exact mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hR))

end SigmaModel.LowExpansionAux
