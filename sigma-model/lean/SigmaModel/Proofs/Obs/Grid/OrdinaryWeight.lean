module

public import SigmaModel.Statements.Obs.Grid

/-!
# OrdinaryWeight (L327–L329, L763)

Integer division identifies the square. Reindexing the sum identifies the normalisation.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem ordinarySlope (φ : ℝ → ℝ) (L : ℕ) (x : Lattice) (i : Fin 2) :
    (ordinaryGrid φ L).slope x i = (L : ℤ) * (2 * x i - (L - 1 : ℤ)) := by
  obtain ⟨h₀, h₁⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
  fin_cases i
  · exact h₀.trans (by simp [ordinaryGrid])
  · exact h₁.trans (by simp [ordinaryGrid])

theorem ObsGrid.ordinary_mem_block (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) :
    x ∈ (ordinaryGrid φ L).block ↔ ∀ i, 0 ≤ x i ∧ x i < L := by
  have hl : (0 : ℤ) < L := by exact_mod_cast hL
  have hi (i : Fin 2) : (ordinaryGrid φ L).index x i = (2 * x i + 1) / (2 * L) := by
    rw [StepGrid.index, ordinarySlope]
    change ((L : ℤ) * (2 * x i - (L - 1 : ℤ)) + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
    rw [show (L : ℤ) * (2 * x i - (L - 1 : ℤ)) + (L : ℤ) ^ 2 =
      L * (2 * x i + 1) by ring, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring,
      Int.mul_ediv_mul_of_pos _ _ hl]
  rw [StepGrid.block, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h i
    have hz := congrFun h.2 i
    simp only [hi, Pi.zero_apply] at hz
    have h₀ := (Int.ediv_nonneg_iff_of_pos (by omega : 0 < 2 * (L : ℤ))).mp hz.ge
    have h₁ := Int.lt_mul_of_ediv_lt (by omega : 0 < 2 * (L : ℤ))
      (show (2 * x i + 1) / (2 * L) < 1 by omega)
    omega
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
    · change -(2 * (L : ℤ) + |(ordinaryGrid φ L).twiceCentre i|) ≤ x i
      have := abs_nonneg ((ordinaryGrid φ L).twiceCentre i)
      have := (h i).1
      omega
    · change x i ≤ 2 * (L : ℤ) + |(ordinaryGrid φ L).twiceCentre i|
      have := abs_nonneg ((ordinaryGrid φ L).twiceCentre i)
      have := (h i).2
      omega
    · rw [hi, Pi.zero_apply]
      exact Int.ediv_eq_zero_of_lt (by have := (h i).1; omega) (by have := (h i).2; omega)

private theorem ordinaryCoord (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (i : Fin 2) :
    (ordinaryGrid φ L).coord x i = ((x i : ℝ) - ((L : ℝ) - 1) / 2) / L := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  rw [StepGrid.coord, ordinarySlope]
  change (((L : ℤ) * (2 * x i - ((L : ℤ) - 1)) : ℤ) : ℝ) / (2 * (L : ℝ) ^ 2) = _
  push_cast
  field_simp

private def ordinarySite {L : ℕ} (k : Fin L × Fin L) : Lattice :=
  ![((k.1 : ℕ) : ℤ), ((k.2 : ℕ) : ℤ)]

private theorem ordinarySite_mem (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (k : Fin L × Fin L) : ordinarySite k ∈ (ordinaryGrid φ L).block := by
  rw [ObsGrid.ordinary_mem_block φ hL]
  intro i
  fin_cases i
  · change 0 ≤ ((k.1 : ℕ) : ℤ) ∧ ((k.1 : ℕ) : ℤ) < L
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.1.isLt⟩
  · change 0 ≤ ((k.2 : ℕ) : ℤ) ∧ ((k.2 : ℕ) : ℤ) < L
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.2.isLt⟩

private theorem ordinarySite_raw (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (k : Fin L × Fin L) : (ordinaryGrid φ L).rawWeight (ordinarySite k) = rawWeight φ L k := by
  have hx := (Finset.mem_filter.mp (ordinarySite_mem φ hL k)).2
  rw [StepGrid.rawWeight, ite_eq_left hx, ordinaryCoord φ hL, ordinaryCoord φ hL]
  simp [ordinarySite, ordinaryGrid, rawWeight]

private theorem ordinaryMass (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) :
    ∑ k : Fin L × Fin L, rawWeight φ L k =
      ∑ x ∈ (ordinaryGrid φ L).block, (ordinaryGrid φ L).rawWeight x := by
  refine Finset.sum_bij (fun k _ => ordinarySite k) (fun k _ => ordinarySite_mem φ hL k)
    (fun a _ b _ h => ?_) (fun x hx => ?_) (fun k _ => (ordinarySite_raw φ hL k).symm)
  · apply Prod.ext <;> apply Fin.ext
    · have h0 := congrFun h 0
      simpa [ordinarySite] using h0
    · have h1 := congrFun h 1
      simpa [ordinarySite] using h1
  · have h := (ObsGrid.ordinary_mem_block φ hL x).mp hx
    have hcast (i : Fin 2) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (h i).1
    have hlt (i : Fin 2) : (x i).toNat < L := by
      exact_mod_cast (hcast i).trans_lt (h i).2
    refine ⟨(⟨(x 0).toNat, hlt 0⟩, ⟨(x 1).toNat, hlt 1⟩), Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · exact hcast 0
    · exact hcast 1

theorem OrdinaryWeight.proof : OrdinaryWeight.Stmt := by
  intro φ L hL
  refine ⟨ObsGrid.ordinary_mem_block φ hL, fun k => ?_⟩
  change (ordinaryGrid φ L).weight (ordinarySite k) = obsWeight φ L k
  rw [StepGrid.weight, obsWeight, ordinaryMass φ hL, ordinarySite_raw φ hL]

end SigmaModel

