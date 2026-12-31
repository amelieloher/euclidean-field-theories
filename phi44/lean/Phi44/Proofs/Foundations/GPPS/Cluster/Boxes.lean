module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Surgery

/-! # Connected lattice boxes and the volume-to-boundary comparison -/

open Set Relation

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

public theorem mem_box_coords (r : ℕ) (x : Site) :
    x ∈ box r ↔ ∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ (r : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

public theorem box_mono {r s : ℕ} (hrs : r ≤ s) : box r ⊆ box s := by
  intro x hx
  have hh : (r : ℤ) ≤ s := by exact_mod_cast hrs
  exact (mem_box_coords _ _).mpr fun k => by
    obtain ⟨hl, hu⟩ := (mem_box_coords _ _).mp hx k
    omega

private theorem unitVec_at (k i : Fin 4) : unitVec k i = if k = i then 1 else 0 := by
  classical
  by_cases h : k = i
  · subst i
    simp [unitVec]
  · simp [unitVec, h]

public theorem latticeNeighbours_symm {x y : Site} (h : y ∈ latticeNeighbours x) :
    x ∈ latticeNeighbours y := by
  obtain ⟨k, hk | hk⟩ := (mem_latticeNeighbours _ _).mp h
  · exact (mem_latticeNeighbours _ _).mpr ⟨k, Or.inr (eq_sub_of_add_eq hk.symm)⟩
  · exact (mem_latticeNeighbours _ _).mpr ⟨k, Or.inl (eq_add_of_sub_eq hk.symm)⟩

private theorem toward_zero {r : ℕ} {x : Site} (hx : x ∈ box r) (h0 : x ≠ 0) :
    ∃ y ∈ box r, y ∈ latticeNeighbours x ∧
      (∑ i : Fin 4, (y i).natAbs) < ∑ i : Fin 4, (x i).natAbs := by
  classical
  have hk : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  obtain ⟨k, hk⟩ := hk
  let y := if 0 < x k then x - unitVec k else x + unitVec k
  have hi (i : Fin 4) (hi : i ≠ k) : y i = x i := by
    by_cases h : 0 < x k <;> simp [y, h, unitVec_at, hi.symm]
  have hy : y k = if 0 < x k then x k - 1 else x k + 1 := by
    by_cases h : 0 < x k <;> simp [y, h, unitVec_at]
  refine ⟨y, (mem_box_coords _ _).mpr fun i => ?_,
    (mem_latticeNeighbours _ _).mpr ⟨k, ?_⟩, ?_⟩
  · have hh := (mem_box_coords _ _).mp hx i
    by_cases he : i = k
    · subst i
      rw [hy]
      split_ifs <;> omega
    · rw [hi i he]
      exact hh
  · by_cases h : 0 < x k
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  · have hlt : (y k).natAbs < (x k).natAbs := by
      rw [hy]
      split_ifs <;> omega
    apply Finset.sum_lt_sum
    · intro i _
      by_cases he : i = k
      · subst i
        exact hlt.le
      · rw [hi i he]
    · exact ⟨k, Finset.mem_univ _, hlt⟩

public theorem box_latticeConnected (r : ℕ) : latticeConnected (box r) := by
  let R := fun a b => a ∈ box r ∧ b ∈ box r ∧ b ∈ latticeNeighbours a
  have _ : Std.Symm R := ⟨fun _ _ h => ⟨h.2.1, h.1, latticeNeighbours_symm h.2.2⟩⟩
  have h (x : Site) (hx : x ∈ box r) : ReflTransGen R x 0 := by
    let m (x : Site) : ℕ := ∑ i : Fin 4, (x i).natAbs
    induction x using (measure m).wf.induction with
    | h x ih =>
      by_cases h0 : x = 0
      · subst x
        exact .refl
      · obtain ⟨y, hy, hn, hm⟩ := toward_zero hx h0
        exact .head ⟨hx, hy, hn⟩ (ih y hm hy)
  exact fun x hx y hy => (h x hx).trans (symm (h y hy))

/-- The outer layer of a box. A bond leaving box (r+1) starts in this layer. -/
@[expose] public noncomputable def boxShell (r : ℕ) : Finset Site := by
  classical
  exact box (r + 1) \ box r

public theorem neighbour_box_succ {r : ℕ} {x y : Site} (hx : x ∈ box r)
    (hy : y ∈ latticeNeighbours x) : y ∈ box (r + 1) := by
  obtain ⟨k, rfl | rfl⟩ := (mem_latticeNeighbours _ _).mp hy
  all_goals
    apply (mem_box_coords _ _).mpr
    intro i
    have hh := (mem_box_coords _ _).mp hx i
    change -((r + 1 : ℕ) : ℤ) ≤ _ ∧ _ ≤ ((r + 1 : ℕ) : ℤ)
    simp only [Pi.add_apply, Pi.sub_apply, unitVec_at]
    split_ifs <;> omega

public theorem mem_boxShell_of_exit {r : ℕ} {x y : Site} (hx : x ∈ box (r + 1))
    (hy : y ∉ box (r + 1)) (h : y ∈ latticeNeighbours x) : x ∈ boxShell r := by
  classical
  exact Finset.mem_sdiff.mpr ⟨hx, fun hx' => hy (neighbour_box_succ hx' h)⟩

public theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp [box, Fintype.card_piFinset, h]

public theorem boxShell_card_le (r : ℕ) : (boxShell r).card ≤ 544 * (r + 1) ^ 3 := by
  classical
  have hcard : (boxShell r).card + (box r).card = (box (r + 1)).card :=
    Finset.card_sdiff_add_card_eq_card (box_mono (Nat.le_succ r))
  have hid : (2 * (r + 1) + 1) ^ 4 =
      (2 * r + 1) ^ 4 + (64 * r ^ 3 + 192 * r ^ 2 + 208 * r + 80) := by ring
  rw [box_card, box_card, hid] at hcard
  have he : (boxShell r).card = 64 * r ^ 3 + 192 * r ^ 2 + 208 * r + 80 := by omega
  rw [he]
  have h₁ : r ≤ (r + 1) ^ 3 := by
    calc
      r ≤ r + 1 := Nat.le_succ _
      _ = (r + 1) ^ 1 := (pow_one _).symm
      _ ≤ (r + 1) ^ 3 := pow_le_pow_right₀ (by omega) (by decide)
  have h₂ : r ^ 2 ≤ (r + 1) ^ 3 :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (pow_le_pow_right₀ (by omega) (by decide))
  have h₃ : r ^ 3 ≤ (r + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have h₄ : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- A translated copy of box r with center a. -/
@[expose] public noncomputable def translatedBox (r : ℕ) (a : Site) : Finset Site := by
  classical
  exact (box r).image (· + a)

public theorem mem_translatedBox {r : ℕ} {a x : Site} :
    x ∈ translatedBox r a ↔ x - a ∈ box r := by
  classical
  unfold translatedBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - a, hx, sub_add_cancel _ _⟩

public theorem coe_translatedBox (r : ℕ) (a : Site) :
    (↑(translatedBox r a) : Set Site) = (· + a) '' (↑(box r) : Set Site) := by
  classical
  exact Finset.coe_image

private def stretch (R : ℕ) (x : Site) : Site := fun k => (2 * (R : ℤ) + 1) * x k

private theorem stretch_injective (R : ℕ) : Function.Injective (stretch R) := by
  intro x y he
  funext k
  have hk := congrFun he k
  unfold stretch at hk
  exact mul_left_cancel₀ (by omega : (2 * (R : ℤ) + 1) ≠ 0) hk

/-- The centers with spacing 2R+1 inside the grid of radius n. -/
public noncomputable def sparseCenters (R n : ℕ) : Finset Site := by
  classical
  exact (box n).image (stretch R)

public theorem sparseCenters_card (R n : ℕ) :
    (sparseCenters R n).card = (2 * n + 1) ^ 4 := by
  classical
  rw [sparseCenters, Finset.card_image_of_injective _ (stretch_injective R), box_card]

public theorem sparseBoxes_inside {R n : ℕ} {a : Site} (ha : a ∈ sparseCenters R n) :
    translatedBox R a ⊆ box ((2 * R + 1) * n + R) := by
  classical
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  apply (mem_box_coords _ _).mpr
  intro i
  obtain ⟨hy₁, hy₂⟩ := (mem_box_coords _ _).mp hy i
  obtain ⟨hz₁, hz₂⟩ := (mem_box_coords _ _).mp hz i
  change -((((2 * R + 1) * n + R : ℕ)) : ℤ) ≤ z i + (2 * (R : ℤ) + 1) * y i ∧ _
  have hnn : 0 ≤ 2 * (R : ℤ) + 1 := by omega
  have h₁ := mul_le_mul_of_nonneg_left hy₁ hnn
  have h₂ := mul_le_mul_of_nonneg_left hy₂ hnn
  change _ ∧ z i + (2 * (R : ℤ) + 1) * y i ≤ _
  push_cast
  constructor <;> linarith only [h₁, h₂, hz₁, hz₂]

public theorem sparseBoxes_disjoint {R n : ℕ} {a b : Site}
    (ha : a ∈ sparseCenters R n) (hb : b ∈ sparseCenters R n) (hab : a ≠ b) :
    Disjoint (translatedBox R a) (translatedBox R b) := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
  have hi : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hab (congrArg (stretch R) (funext h))
  obtain ⟨i, hi⟩ := hi
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hx' := (mem_box_coords _ _).mp (mem_translatedBox.mp hx) i
  have hy' := (mem_box_coords _ _).mp (mem_translatedBox.mp hy) i
  change -(R : ℤ) ≤ x i - (2 * (R : ℤ) + 1) * u i ∧ _ at hx'
  change -(R : ℤ) ≤ x i - (2 * (R : ℤ) + 1) * v i ∧ _ at hy'
  change _ ∧ x i - (2 * (R : ℤ) + 1) * u i ≤ (R : ℤ) at hx'
  change _ ∧ x i - (2 * (R : ℤ) + 1) * v i ≤ (R : ℤ) at hy'
  have hn : 0 < 2 * (R : ℤ) + 1 := by omega
  rcases lt_or_gt_of_ne hi with h | h
  · have he : u i + 1 ≤ v i := by omega
    have hh := mul_le_mul_of_nonneg_left he hn.le
    linarith only [hx'.2, hy'.1, hh]
  · have he : v i + 1 ≤ u i := by omega
    have hh := mul_le_mul_of_nonneg_left he hn.le
    linarith only [hy'.2, hx'.1, hh]

end Phi44.Proofs.GPPSCluster
