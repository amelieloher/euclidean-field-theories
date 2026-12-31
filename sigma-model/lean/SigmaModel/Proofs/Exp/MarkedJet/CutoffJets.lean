module

public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # MarkedJet: control of rescaled profile derivatives (L1576) -/

public section

namespace SigmaModel.MarkedJets

/-- The derivatives of a cutoff with squared endpoints have a polynomial cost in the inverse
interval length. The constant is uniform in the endpoints. -/
theorem cutoff_derivatives (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b t : ℝ, a < b → ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (Bg.descendingCutoff a b) t‖ ≤ C * (1 + (b - a)⁻¹) ^ r := by
  classical
  choose C hC h using Bg.RescaledCutoff.proof
  let K := 1 + ∑ j ∈ Finset.range (r + 1), C j
  have hKn : 1 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).le)
  refine ⟨K, hKn, fun a b t hab j hj => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hjK : C j ≤ K := by
    have hj' : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact (Finset.single_le_sum (fun k _ => (hC k).le) hj').trans
      (le_add_of_nonneg_left zero_le_one)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  refine ((h j a b hab).2.2.2.2 t).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  have hi : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr hba.le
  calc
    _ ≤ K * (1 + (b - a)⁻¹) ^ j := by gcongr; linarith
    _ ≤ _ := by gcongr; linarith

open Filter Set
open scoped Topology

/-- A smooth scalar function which vanishes to the right of a threshold has all its jets
zero on the closed right half-line. -/
theorem plateau_right {r : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    {b : ℝ} (h : ∀ t > b, f t = 0) {t : ℝ} (ht : b ≤ t) {j : ℕ} (hj : j ≤ r) :
    iteratedFDeriv ℝ j f t = 0 := by
  have hc : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hclosed : IsClosed {z : ℝ | iteratedFDeriv ℝ j f z = 0} :=
    isClosed_eq hc continuous_const
  have hsub : Ioi b ⊆ {z : ℝ | iteratedFDeriv ℝ j f z = 0} := by
    intro z hz
    have he : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      exact h y hy
    change iteratedFDeriv ℝ j f z = 0
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    by_cases hj0 : j = 0
    · subst j
      simp
    · rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) hj0]
      rfl
  exact closure_minimal hsub hclosed (by rwa [closure_Ioi])

/-- Flatness on the closed zero plateau of the descending profile. -/
theorem cutoff_flat {a b t : ℝ} (hab : a < b) (ht : b ≤ t) (j : ℕ) :
    iteratedFDeriv ℝ j (Bg.descendingCutoff a b) t = 0 := by
  obtain ⟨C, hC, hcut⟩ := Bg.RescaledCutoff.proof j
  obtain ⟨hs, _, _, hz, _⟩ := hcut a b hab
  exact plateau_right (hs.of_le (by simp)) (fun z hz' => hz z hz'.le) ht le_rfl

/-- Flatness on the closed zero plateau of the increasing profile. -/
theorem cutoff_complement_flat {a b t : ℝ} (hab : a < b) (ht : t ≤ a) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => 1 - Bg.descendingCutoff a b z) t = 0 := by
  obtain ⟨C, hC, hcut⟩ := Bg.RescaledCutoff.proof j
  obtain ⟨hs, _, hz, _, _⟩ := hcut a b hab
  have hf : ContDiff ℝ j (fun z => 1 - Bg.descendingCutoff a b z) :=
    contDiff_const.sub (hs.of_le (by simp))
  have hc : Continuous (iteratedFDeriv ℝ j (fun z => 1 - Bg.descendingCutoff a b z)) :=
    hf.continuous_iteratedFDeriv le_rfl
  have hclosed : IsClosed {z : ℝ |
      iteratedFDeriv ℝ j (fun z => 1 - Bg.descendingCutoff a b z) z = 0} :=
    isClosed_eq hc continuous_const
  have hsub : Iio a ⊆ {z : ℝ |
      iteratedFDeriv ℝ j (fun z => 1 - Bg.descendingCutoff a b z) z = 0} := by
    intro z hza
    have he : (fun z => 1 - Bg.descendingCutoff a b z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hza] with y hy
      rw [hz y hy.le, sub_self]
    change iteratedFDeriv ℝ j (fun z => 1 - Bg.descendingCutoff a b z) z = 0
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    by_cases hj : j = 0
    · subst j
      simp
    · rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) hj]
      rfl
  exact closure_minimal hsub hclosed (by rwa [closure_Iio])

/-- Vanishing derivatives through order j are preserved under smooth composition. -/
theorem flat_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → ℝ} {x : E} {j : ℕ}
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (hz : ∀ k ≤ j, iteratedFDeriv ℝ k g (f x) = 0) :
    iteratedFDeriv ℝ j (g ∘ f) x = 0 := by
  let D := 1 + ∑ k ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ k f x‖
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hder (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ D ^ k := by
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDeriv ℝ k f x))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))
    exact (h.trans (le_add_of_nonneg_left zero_le_one)).trans
      (by simpa using pow_le_pow_right₀ hD hk)
  have h := norm_iteratedFDeriv_comp_le hg hf le_rfl x
    (C := 0) (D := D) (fun k hk => by rw [hz k hk, norm_zero]) hder
  simpa using h

end SigmaModel.MarkedJets
