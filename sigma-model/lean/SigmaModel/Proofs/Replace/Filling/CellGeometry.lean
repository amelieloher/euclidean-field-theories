module

public import SigmaModel.Statements.Replace.Filling

/-! Lattice square coordinates and boundary paths for P2:L1389–1393. -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

abbrev planeX (x : Site 0 0) : ℤ := x.1
abbrev planeY (x : Site 0 0) : ℤ := x.2

theorem mem_square_plane (a x : Site 0 0) (n : ℕ) :
    x ∈ square (t := 0) (w := 0) a n ↔
      0 ≤ planeX x - planeX a ∧ planeX x - planeX a < (n : ℤ) ∧
      0 ≤ planeY x - planeY a ∧ planeY x - planeY a < (n : ℤ) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨i,j⟩, ⟨hi,hj⟩, rfl⟩
    change 0 ≤ planeX a + (i : ℤ) - planeX a ∧ planeX a + (i : ℤ) - planeX a < (n : ℤ) ∧
      0 ≤ planeY a + (j : ℤ) - planeY a ∧ planeY a + (j : ℤ) - planeY a < (n : ℤ)
    omega
  · rintro ⟨hi,hin,hj,hjn⟩
    refine ⟨((planeX x - planeX a).toNat, (planeY x - planeY a).toNat), ⟨by omega, by omega⟩, ?_⟩
    apply Prod.ext
    · change planeX a + (Int.toNat (planeX x - planeX a) : ℤ) = planeX x
      omega
    · change planeY a + (Int.toNat (planeY x - planeY a) : ℤ) = planeY x
      omega

theorem mem_cell_sites (c : MeshCell) (x : Site 0 0) :
    x ∈ c.sites ↔
      0 ≤ planeX x - (planeX c.origin) ∧ planeX x - (planeX c.origin) ≤ (c.side : ℤ) ∧
      0 ≤ planeY x - (planeY c.origin) ∧ planeY x - (planeY c.origin) ≤ (c.side : ℤ) := by
  rw [MeshCell.sites, mem_square_plane]
  omega

theorem mem_cell_boundary (c : MeshCell) (x : Site 0 0) :
    x ∈ c.boundary ↔ x ∈ c.sites ∧
      (planeX x - (planeX c.origin) = 0 ∨ planeX x - (planeX c.origin) = (c.side : ℤ) ∨
       planeY x - (planeY c.origin) = 0 ∨ planeY x - (planeY c.origin) = (c.side : ℤ)) := by
  rw [MeshCell.boundary, Finset.mem_sdiff, mem_cell_sites, mem_square_plane]
  have hx : planeX (c.origin + (1,1)) = planeX c.origin + 1 := rfl
  have hy : planeY (c.origin + (1,1)) = planeY c.origin + 1 := rfl
  rw [hx, hy]
  omega

theorem mem_inside_bonds {R : ℕ} {S : Finset (Site R R)} {e : Bond R} :
    e ∈ insideBonds S ↔ e.1 ∈ S ∧ e.tip ∈ S := by
  simp [insideBonds]

/-- Telescoping a uniformly bounded sequence of increments. -/
theorem line_chord {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (n : ℕ) {L : ℝ}
    (hf : ∀ i < n, ‖f (i+1) - f i‖ ≤ L)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    ‖f i - f j‖ ≤ L * |(i : ℝ) - j| := by
  have forward (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
      ‖f a - f b‖ ≤ L * ((b : ℝ) - a) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hkn : k < n := by omega
      have h := ih (by omega)
      have hnext := hf k hkn
      rw [← norm_sub_rev] at hnext
      calc
        _ ≤ ‖f a - f k‖ + ‖f k - f (k+1)‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f a) (f k) (f (k+1))
        _ ≤ L * ((k : ℝ) - a) + L := add_le_add h hnext
        _ = _ := by push_cast; ring
  rcases le_total i j with hij | hji
  · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hij))]
    convert forward i j hij hj using 1
    ring
  · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hji)), norm_sub_rev]
    exact forward j i hji hi

def cellPoint (c : MeshCell) (i j : ℕ) : Site 0 0 :=
  c.origin + ((i : ZMod 0), (j : ZMod 0))

theorem cellPoint_x (c : MeshCell) (i j : ℕ) :
    planeX (cellPoint c i j) - planeX c.origin = (i : ℤ) := by
  change planeX c.origin + (i : ℤ) - planeX c.origin = _
  omega

theorem cellPoint_y (c : MeshCell) (i j : ℕ) :
    planeY (cellPoint c i j) - planeY c.origin = (j : ℤ) := by
  change planeY c.origin + (j : ℤ) - planeY c.origin = _
  omega

theorem cellPoint_mem (c : MeshCell) (i j : ℕ) :
    cellPoint c i j ∈ c.sites ↔ i ≤ c.side ∧ j ≤ c.side := by
  rw [mem_cell_sites, cellPoint_x, cellPoint_y]
  omega

theorem cellPoint_boundary (c : MeshCell) (i j : ℕ) :
    cellPoint c i j ∈ c.boundary ↔ i ≤ c.side ∧ j ≤ c.side ∧
      (i = 0 ∨ i = c.side ∨ j = 0 ∨ j = c.side) := by
  rw [mem_cell_boundary, cellPoint_mem, cellPoint_x, cellPoint_y]
  omega

theorem cellPoint_surj (c : MeshCell) {x : Site 0 0} (hx : x ∈ c.sites) :
    ∃ i j : ℕ, i ≤ c.side ∧ j ≤ c.side ∧ cellPoint c i j = x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_cell_sites c x).mp hx
  refine ⟨(planeX x - planeX c.origin).toNat, (planeY x - planeY c.origin).toNat,
    by omega, by omega, ?_⟩
  apply Prod.ext
  · change planeX c.origin + ((planeX x - planeX c.origin).toNat : ℤ) = planeX x
    omega
  · change planeY c.origin + ((planeY x - planeY c.origin).toNat : ℤ) = planeY x
    omega

theorem cellPoint_tip_h (c : MeshCell) (i j : ℕ) :
    Bond.tip (cellPoint c i j, (0 : Fin 2)) = cellPoint c (i+1) j := by
  simp [Bond.tip, cellPoint, step, add_assoc]

theorem cellPoint_tip_v (c : MeshCell) (i j : ℕ) :
    Bond.tip (cellPoint c i j, (1 : Fin 2)) = cellPoint c i (j+1) := by
  simp [Bond.tip, cellPoint, step, add_assoc]

private theorem grid_boundary_pair {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → ℕ → E) (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (row : ∀ j ≤ n, (j = 0 ∨ j = n) → ∀ i ≤ n, ∀ k ≤ n,
      ‖f i j - f k j‖ ≤ L * |(i : ℝ) - k|)
    (col : ∀ i ≤ n, (i = 0 ∨ i = n) → ∀ j ≤ n, ∀ l ≤ n,
      ‖f i j - f i l‖ ≤ L * |(j : ℝ) - l|)
    (i j k l : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (hx : (i = 0 ∨ i = n) ∨ (j = 0 ∨ j = n))
    (hy : (k = 0 ∨ k = n) ∨ (l = 0 ∨ l = n)) :
    ‖f i j - f k l‖ ≤ 3 * L * (|(i : ℝ) - k| + |(j : ℝ) - l|) := by
  have nonnegX : 0 ≤ L * |(i : ℝ) - k| := by positivity
  have nonnegY : 0 ≤ L * |(j : ℝ) - l| := by positivity
  have rowcol (hr : j = 0 ∨ j = n) (hc : k = 0 ∨ k = n) :
      ‖f i j - f k l‖ ≤ L * |(i : ℝ) - k| + L * |(j : ℝ) - l| := by
    calc
      _ ≤ ‖f i j - f k j‖ + ‖f k j - f k l‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f i j) (f k j) (f k l)
      _ ≤ _ := add_le_add (row j hj hr i hi k hk) (col k hk hc j hj l hl)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · by_cases h : i = k
    · subst k
      have hb := col i hi hx j hj l hl
      simp only [sub_self, abs_zero, zero_add]
      nlinarith
    · have hn : |(i : ℝ) - k| = n := by
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst_vars <;>
          simp_all
      have h₁ := col i hi hx j hj 0 (Nat.zero_le _)
      have h₂ := row 0 (Nat.zero_le _) (Or.inl rfl) i hi k hk
      have h₃ := col k hk hy 0 (Nat.zero_le _) l hl
      have htriangle : ‖f i j - f k l‖ ≤
          ‖f i j - f i 0‖ + ‖f i 0 - f k 0‖ + ‖f k 0 - f k l‖ := by
        have h₁ := dist_triangle (f i j) (f i 0) (f k 0)
        have h₂ := dist_triangle (f i j) (f k 0) (f k l)
        simp only [dist_eq_norm] at h₁ h₂
        linarith
      simp only [Nat.cast_zero, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h₁ h₃
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
      have hln : (l : ℝ) ≤ n := by exact_mod_cast hl
      rw [hn] at h₂ ⊢
      nlinarith [mul_le_mul_of_nonneg_left hjn hL, mul_le_mul_of_nonneg_left hln hL]
  · have h₁ := col i hi hx j hj l hl
    have h₂ := row l hl hy i hi k hk
    have htriangle := dist_triangle (f i j) (f i l) (f k l)
    simp only [dist_eq_norm] at htriangle
    nlinarith
  · have hb := rowcol hx hy
    nlinarith
  · by_cases h : j = l
    · subst l
      have hb := row j hj hx i hi k hk
      simp only [sub_self, abs_zero, add_zero]
      nlinarith
    · have hn : |(j : ℝ) - l| = n := by
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst_vars <;>
          simp_all
      have h₁ := row j hj hx i hi 0 (Nat.zero_le _)
      have h₂ := col 0 (Nat.zero_le _) (Or.inl rfl) j hj l hl
      have h₃ := row l hl hy 0 (Nat.zero_le _) k hk
      have htriangle : ‖f i j - f k l‖ ≤
          ‖f i j - f 0 j‖ + ‖f 0 j - f 0 l‖ + ‖f 0 l - f k l‖ := by
        have h₁ := dist_triangle (f i j) (f 0 j) (f 0 l)
        have h₂ := dist_triangle (f i j) (f 0 l) (f k l)
        simp only [dist_eq_norm] at h₁ h₂
        linarith
      simp only [Nat.cast_zero, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h₁ h₃
      have hin : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      rw [hn] at h₂ ⊢
      nlinarith [mul_le_mul_of_nonneg_left hin hL, mul_le_mul_of_nonneg_left hkn hL]

/-- The perimeter chord estimate in coordinates. -/
theorem cell_boundary_chord (c : MeshCell) (q : Config (Site 0 0) 3)
    {L : ℝ} (hL : 0 ≤ L) (hq : ∀ e ∈ insideBonds c.boundary, chord q e ≤ L)
    (x y : Site 0 0) (hx : x ∈ c.boundary) (hy : y ∈ c.boundary) :
    ‖(q x : Amb 3) - q y‖ ≤ 3 * L *
      (|((planeX x : ℤ) : ℝ) - planeX y| + |((planeY x : ℤ) : ℝ) - planeY y|) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := cellPoint_surj c ((mem_cell_boundary c x).mp hx).1
  obtain ⟨k,l,hk,hl,rfl⟩ := cellPoint_surj c ((mem_cell_boundary c y).mp hy).1
  let f (i j : ℕ) : Amb 3 := q (cellPoint c i j)
  have row (j : ℕ) (hj : j ≤ c.side) (hb : j = 0 ∨ j = c.side)
      (i : ℕ) (hi : i ≤ c.side) (k : ℕ) (hk : k ≤ c.side) :
      ‖f i j - f k j‖ ≤ L * |(i : ℝ) - k| := by
    apply line_chord (fun i => f i j) c.side _ i k hi hk
    intro t ht
    have he : (cellPoint c t j, (0 : Fin 2)) ∈ insideBonds c.boundary := by
      rw [mem_inside_bonds, cellPoint_tip_h, cellPoint_boundary, cellPoint_boundary]
      omega
    simpa only [chord, cellPoint_tip_h, f, norm_sub_rev] using hq _ he
  have col (i : ℕ) (hi : i ≤ c.side) (hb : i = 0 ∨ i = c.side)
      (j : ℕ) (hj : j ≤ c.side) (l : ℕ) (hl : l ≤ c.side) :
      ‖f i j - f i l‖ ≤ L * |(j : ℝ) - l| := by
    apply line_chord (f i) c.side _ j l hj hl
    intro t ht
    have he : (cellPoint c i t, (1 : Fin 2)) ∈ insideBonds c.boundary := by
      rw [mem_inside_bonds, cellPoint_tip_v, cellPoint_boundary, cellPoint_boundary]
      omega
    simpa only [chord, cellPoint_tip_v, f, norm_sub_rev] using hq _ he
  have hb := grid_boundary_pair f c.side hL row col i j k l hi hj hk hl
    (by rw [cellPoint_boundary] at hx; omega) (by rw [cellPoint_boundary] at hy; omega)
  have hx' : (planeX (cellPoint c i j) : ℝ) - planeX (cellPoint c k l) =
      (i : ℝ) - k := by
    exact_mod_cast (show planeX (cellPoint c i j) - planeX (cellPoint c k l) =
      (i : ℤ) - k by have := cellPoint_x c i j; have := cellPoint_x c k l; omega)
  have hy' : (planeY (cellPoint c i j) : ℝ) - planeY (cellPoint c k l) =
      (j : ℝ) - l := by
    exact_mod_cast (show planeY (cellPoint c i j) - planeY (cellPoint c k l) =
      (j : ℤ) - l by have := cellPoint_y c i j; have := cellPoint_y c k l; omega)
  rw [hx', hy']
  exact hb

end SigmaModel.ReplaceFilling
