module

public import KPZ.Defs.Plane
public import KPZ.Proofs.Sec08.BoundedInput.Cubes

/-! A planar disk cover with quadratic cardinality, as used in
Step 3 of the proof of Proposition 10.5. -/

noncomputable section

open Set

namespace KPZ.LocalisationProof

/-- Cover a disk of radius `R` by grid disks of radius `r`. -/
public theorem disk_cover {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (y : Plane) :
    ∃ (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → Plane),
      (S.card : ℝ) ≤ (5 * (2 * (R / r) + 1)) ^ 2 ∧
      ∀ x : Plane, ‖x - y‖ ≤ R → ∃ k ∈ S, ‖x - c k‖ ≤ r := by
  let S := BoundedInputProof.latticeCube (Fin 2) (2 * (R / r) + 1)
  let c (k : Fin 2 → ℤ) : Plane := y + WithLp.toLp 2 (fun i => (r / 2) * (k i : ℝ))
  have hs : 1 ≤ 2 * (R / r) + 1 := by
    linarith only [div_nonneg hR hr.le]
  refine ⟨S, c, by simpa only [Fintype.card_fin] using
    BoundedInputProof.latticeCube_card (ι := Fin 2) hs, ?_⟩
  intro x hx
  let v := x - y
  let k (i : Fin 2) := ⌊v i / (r / 2)⌋
  have h (i : Fin 2) : |v i| ≤ R := ((PiLp.norm_apply_le v i)).trans hx
  have h₁ (i : Fin 2) : (r / 2) * (k i : ℝ) ≤ v i := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < r / 2)).1 (Int.floor_le _)
  have h₂ (i : Fin 2) : v i < (r / 2) * (k i : ℝ) + r / 2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < r / 2)).1 (Int.lt_floor_add_one (v i / (r / 2)))
    change v i < ((k i : ℝ) + 1) * (r / 2) at hh
    linarith only [hh]
  refine ⟨k, BoundedInputProof.mem_latticeCube (fun i => ?_), ?_⟩
  · have h₃ : |(k i : ℝ)| ≤ 2 * (R / r) + 1 := by
      have hh := abs_le.mp (h i)
      apply abs_le.mpr
      constructor
      · apply (le_of_mul_le_mul_left _ (show 0 < r / 2 by positivity))
        have he : (r / 2) * -(2 * (R / r) + 1) = -(R + r / 2) := by
          field_simp [hr.ne']
        rw [he]
        linarith only [h₂ i, hh.1]
      · apply (le_of_mul_le_mul_left _ (show 0 < r / 2 by positivity))
        have he : (r / 2) * (2 * (R / r) + 1) = R + r / 2 := by
          field_simp [hr.ne']
        rw [he]
        linarith only [h₁ i, hh.2, hr]
    exact h₃
  · have he : x - c k = v - WithLp.toLp 2 (fun i => (r / 2) * (k i : ℝ)) := by
      dsimp only [c, v]
      abel
    rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hh (i : Fin 2) : (v i - (r / 2) * (k i : ℝ)) ^ 2 ≤ (r / 2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (h₁ i)) (by linarith only [h₂ i]) 2
    simpa only [PiLp.sub_apply, PiLp.toLp_apply] using
      (show (v 0 - (r / 2) * (k 0 : ℝ)) ^ 2 + (v 1 - (r / 2) * (k 1 : ℝ)) ^ 2 ≤ r ^ 2 by
        nlinarith only [hh 0, hh 1, sq_nonneg r])

end KPZ.LocalisationProof
