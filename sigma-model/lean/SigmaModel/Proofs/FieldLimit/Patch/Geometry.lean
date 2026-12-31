module

public import SigmaModel.Defs.FieldLimit.Basic
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.RadiusSummability

/-! Cell placement for FieldPatch, L7906–L7908. -/

public section

namespace SigmaModel.FieldPatch

open CostTuples

/-- An aligned child whose integer index lies in the parent lies wholly in that parent. -/
theorem cell_subset {t w s q : ℕ} {z a : Lattice}
    (h : ∀ i, 0 ≤ z i - (q : ℤ) * a i ∧ z i - (q : ℤ) * a i < q) :
    square (fieldCorner t w s z) s ⊆ square (fieldCorner t w (s * q) a) (s * q) := by
  intro x hx
  simp only [square, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_range] at *
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hx
  let d (k : Fin 2) := (z k - (q : ℤ) * a k).toNat
  have hd (k : Fin 2) : (d k : ℤ) = z k - (q : ℤ) * a k :=
    Int.toNat_of_nonneg (h k).1
  have hq (k : Fin 2) : d k < q := by
    exact_mod_cast (show (d k : ℤ) < q by rw [hd]; exact (h k).2)
  have hoff (k : Fin 2) (v : ℕ) (hv : v < s) : s * d k + v < s * q := by
    have hh := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (hq k))
    rw [Nat.mul_succ] at hh
    omega
  refine ⟨s * d 0 + i, s * d 1 + j, ⟨hoff 0 i hi, hoff 1 j hj⟩, ?_⟩
  have he (k : Fin 2) (v : ℕ) :
      (↑(s * q) : ℤ) * a k + ↑(s * d k + v) = (s : ℤ) * z k + v := by
    push_cast
    rw [hd]
    ring
  apply Prod.ext
  · simpa [fieldCorner, Bg.reduceSite] using
      congrArg (fun u : ℤ => (u : ZMod t)) (he 0 i)
  · simpa [fieldCorner, Bg.reduceSite] using
      congrArg (fun u : ℤ => (u : ZMod w)) (he 1 j)

private theorem four_dvd_pow {L d : ℕ} (hL : 4 ≤ L) (hdy : IsDyadic L) (hd : 0 < d) :
    4 ∣ L ^ d := by
  obtain ⟨k, rfl⟩ := hdy
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hL
  exact (Nat.pow_dvd_pow 2 hk : 4 ∣ 2 ^ k).trans
    (by simpa using Nat.pow_dvd_pow (2 ^ k) (show 1 ≤ d by omega))

/-- Choose an ancestor at the lower corner of the middle half, and center the
origin among its level-k cells. -/
theorem place_cells {L k j J : ℕ} {m : ℝ} (hL : 4 ≤ L) (hdy : IsDyadic L)
    (hkj : k ≤ j) (hjJ : j < J) (hm : 1 ≤ m) (hsize : 100 * m ^ 2 ≤ (L : ℝ) ^ (j - k)) :
    ∃ a₀ o : Lattice,
      (∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
        square (fieldCorner 0 0 (L ^ k) (o + z)) (L ^ k) ⊆
          square (fieldCorner 0 0 (L ^ j) a₀) (L ^ j)) ∧
      square (fieldCorner 0 0 (L ^ j) a₀) (L ^ j) ⊆
        square (fieldCorner 0 0 (L ^ J / 4) (fun _ => 1)) (L ^ J / 2) := by
  let q := L ^ (j - k)
  let Q := L ^ (J - j)
  have hq : L ^ k * q = L ^ j := by
    dsimp only [q]
    rw [← pow_add, Nat.add_sub_of_le hkj]
  have hQ : L ^ j * Q = L ^ J := by
    dsimp only [Q]
    rw [← pow_add, Nat.add_sub_of_le hjJ.le]
  have hdiv : 4 ∣ Q := four_dvd_pow hL hdy (by omega)
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hQfour : 4 ≤ Q := Nat.le_of_dvd hQpos hdiv
  have hQeq : Q / 4 * 4 = Q := Nat.div_mul_cancel hdiv
  have hfull : L ^ J = (L ^ j * (Q / 4)) * 4 := by
    rw [mul_assoc, hQeq, hQ]
  have hquarter : L ^ J / 4 = L ^ j * (Q / 4) := by rw [hfull]; omega
  have hhalf : L ^ J / 2 = 2 * (L ^ j * (Q / 4)) := by rw [hfull]; omega
  let a₀ : Lattice := fun _ => (Q / 4 : ℕ)
  let o : Lattice := fun i => (q : ℤ) * a₀ i + (q / 2 : ℕ)
  refine ⟨a₀, o, ?_, ?_⟩
  · intro z hz
    rw [← hq]
    apply cell_subset
    have hqsize : 100 * m ^ 2 ≤ (q : ℝ) := by exact_mod_cast hsize
    have hq100 : (100 : ℕ) ≤ q := by
      exact_mod_cast (show (100 : ℝ) ≤ q by nlinarith [sq_nonneg (m - 1)])
    intro i
    have hzi := abs_le.mp ((Bg.GreenBounds.abs_coord_le_latticeRadius z i).trans hz)
    have hlow : -(q : ℤ) ≤ 4 * z i := by
      exact_mod_cast (show -(q : ℝ) ≤ 4 * (z i : ℝ) by linarith [sq_nonneg m])
    have hhigh : 4 * z i ≤ (q : ℤ) := by
      exact_mod_cast (show 4 * (z i : ℝ) ≤ (q : ℝ) by linarith [sq_nonneg m])
    have he : (o + z) i - (q : ℤ) * a₀ i = (↑(q / 2) : ℤ) + z i := by
      change (q : ℤ) * a₀ i + ↑(q / 2) + z i - (q : ℤ) * a₀ i = _
      ring
    change 0 ≤ (o + z) i - (q : ℤ) * a₀ i ∧ (o + z) i - (q : ℤ) * a₀ i < q
    rw [he]
    omega
  · have hcorner : fieldCorner 0 0 (L ^ j) a₀ =
        fieldCorner 0 0 (L ^ J / 4) (fun _ => 1) := by
      rw [hquarter]
      simp [fieldCorner, Bg.reduceSite, a₀]
    rw [hcorner]
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_square_coords.mp hx
    have hh : L ^ j ≤ L ^ J / 2 := by
      rw [hhalf]
      have h : 1 ≤ Q / 4 := by omega
      have hh := Nat.mul_le_mul_left (L ^ j) h
      omega
    exact mem_square_coords.mpr ⟨u, hu.trans_le hh, v, hv.trans_le hh, rfl⟩

end SigmaModel.FieldPatch
