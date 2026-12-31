module

public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Tools.Jet.Composition

/-! # Locally uniform polynomial and Gaussian domination (P2:L2564, L2635). -/

public section

open Set MeasureTheory SigmaModel.LiftFlatScore

namespace SigmaModel.EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {F W : (κ → ℝ) → EuclidCoords ι d → ℝ}

/-- On a ball with the coordinate polynomial bounds, all parameter jets up to a
given order have one polynomial envelope. -/
theorem local_parameter_jets (hF : EuclidParamTest U F) {V : Set (κ → ℝ)}
    (hV : V ⊆ U)
    (hbound : ∀ J, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ V, ∀ z, |euclidMixed F J t z| ≤ C * (1 + ‖z‖) ^ k)
    (r : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 1 ≤ C ∧ ∀ t ∈ V, ∀ z,
      JetAt r (F · z) t (C * (1 + ‖z‖) ^ k) := by
  have hone (j : ℕ) :
      ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ t ∈ V, ∀ z,
        ‖iteratedFDeriv ℝ j (F · z) t‖ ≤ C * (1 + ‖z‖) ^ k := by
    have h := fun a : Fin j → κ => hbound ((List.ofFn a).map Sum.inl)
    choose A k hA hAk using h
    let B := ∑ a, A a
    let K := ∑ a, k a
    have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => hA a
    refine ⟨(Fintype.card (Fin j → κ) : ℝ) * B, K, by positivity, fun t ht z => ?_⟩
    rw [mul_assoc]
    apply norm_le_coordinate_bound _ (by positivity)
    intro a
    have hs : ContDiffOn ℝ (j : WithTop ℕ∞) (F · z) U :=
      (mixed_smooth_param hF z []).of_le (by simp)
    rw [← partial_eq_iterated hF.1 hs j le_rfl a t (hV ht),
      ← show euclidMixed F [] = F from rfl, partial_mixed_param, List.append_nil,
      Real.norm_eq_abs]
    refine (hAk a t ht z).trans (mul_le_mul ?_ ?_ (by positivity) hB)
    · exact Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ a)
    · exact pow_le_pow_right₀ (by linarith [norm_nonneg z])
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  choose C k hC hCk using fun j : Fin (r+1) => hone j
  let A := 1 + ∑ j, C j
  let K := ∑ j, k j
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => hC j
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A, K, hA, fun t ht z => ⟨?_, fun j hj => ?_⟩⟩
  · exact (mixed_smooth_param hF z []).contDiffAt (hF.1.mem_nhds (hV ht)) |>.of_le (by simp)
  · let i : Fin (r+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine (hCk i t ht z).trans (mul_le_mul ?_ ?_ (by positivity) (by linarith))
    · exact (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)).trans (by
        dsimp [A]
        linarith)
    · exact pow_le_pow_right₀ (by linarith [norm_nonneg z])
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Uniform strong convexity and bounded values and linear terms at zero give
one Gaussian envelope for the densities on the parameter neighborhood. -/
theorem local_density_bound {γ b : ℝ} (hb : 0 < b) (hW : EuclidFamily U W γ)
    {V : Set (κ → ℝ)} (hV : V ⊆ U) (hne : V.Nonempty)
    (hbound : ∀ J, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t ∈ V, ∀ z, |euclidMixed W J t z| ≤ C * (1 + ‖z‖) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ V, ∀ z,
      Real.exp (-b * W t z) ≤ C * Real.exp (-(b * γ / 4 * ‖z‖ ^ 2)) := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hγ := (hW.2.1 t₀ (hV ht₀)).1
  obtain ⟨C₀, k₀, hC₀, h₀⟩ := hbound []
  have h := fun c : EuclidCoord ι d => hbound [Sum.inr c]
  choose C k hC hCv using h
  let A := ∑ c, C c
  let D := C₀ + A ^ 2 / γ
  refine ⟨Real.exp (b * D), Real.exp_pos _, fun t ht z => ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  have hseg := EuclidGibbs.strong_segment (hW.2.1 t (hV ht)) 0 z
  simp only [zero_add] at hseg
  have hval : -C₀ ≤ W t 0 := by
    have hv := h₀ t ht 0
    simp [euclidMixed] at hv
    exact (neg_le_neg hv).trans (neg_abs_le _)
  have hlin : -(A * ‖z‖) ≤ ∑ c, z c * euclidGrad (W t) 0 c := by
    simp only [A, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro c _
    have hc : |euclidGrad (W t) 0 c| ≤ C c := by
      simpa [euclidMixed, euclidGrad] using hCv c t ht 0
    have hz := norm_le_pi_norm z c
    rw [Real.norm_eq_abs] at hz
    have he := mul_le_mul hz hc (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul, mul_comm ‖z‖] at he
    linarith [neg_abs_le (z c * euclidGrad (W t) 0 c)]
  have hq : A * ‖z‖ ≤ γ / 4 * ‖z‖ ^ 2 + A ^ 2 / γ := by
    have hsq := div_nonneg (sq_nonneg (γ * ‖z‖ / 2 - A)) hγ.le
    have he : (γ * ‖z‖ / 2 - A) ^ 2 / γ =
        γ / 4 * ‖z‖ ^ 2 + A ^ 2 / γ - A * ‖z‖ := by
      field_simp
      ring
    linarith
  have hsq := mul_le_mul_of_nonneg_left (EuclidGibbs.norm_sq_le_sum_sq z)
    (show 0 ≤ γ / 2 by positivity)
  have hl : γ / 4 * ‖z‖ ^ 2 - D ≤ W t z := by dsimp [D]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hb.le]

end SigmaModel.EuclidParameters
