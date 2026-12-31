module

public import SigmaModel.Proofs.Replace.Filling.CellGeometry

/-! Rescaling the lattice square to the unit sup-norm square (P2:L1389). -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

noncomputable def cellEmbed (c : MeshCell) (x : Site 0 0) : Fin 2 → ℝ :=
  fun i => 2 * (if i = 0 then (planeX x : ℝ) - planeX c.origin
    else (planeY x : ℝ) - planeY c.origin) / c.side - 1

theorem cellEmbed_bounds (c : MeshCell) (hc : 0 < c.side) {x : Site 0 0}
    (hx : x ∈ c.sites) : ‖cellEmbed c x‖ ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_cell_sites c x).mp hx
  have h₁' : 0 ≤ (planeX x : ℝ) - planeX c.origin := by exact_mod_cast h₁
  have h₂' : (planeX x : ℝ) - planeX c.origin ≤ c.side := by exact_mod_cast h₂
  have h₃' : 0 ≤ (planeY x : ℝ) - planeY c.origin := by exact_mod_cast h₃
  have h₄' : (planeY x : ℝ) - planeY c.origin ≤ c.side := by exact_mod_cast h₄
  have hn : (0 : ℝ) < c.side := by exact_mod_cast hc
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have bound (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ c.side) :
      -1 ≤ 2*t/c.side-1 ∧ 2*t/c.side-1 ≤ 1 := by
    have h₀ := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht₀) hn.le
    have h₁ := (div_le_iff₀ hn).mpr (show 2*t ≤ 2*(c.side : ℝ) by linarith)
    constructor <;> linarith
  fin_cases i
  · exact bound _ h₁' h₂'
  · exact bound _ h₃' h₄'

theorem cellEmbed_sub_coord (c : MeshCell) (hc : 0 < c.side) (x y : Site 0 0)
    (i : Fin 2) :
    cellEmbed c x i - cellEmbed c y i =
      2 * (if i = 0 then (planeX x : ℝ) - planeX y
        else (planeY x : ℝ) - planeY y) / c.side := by
  have hn : (c.side : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  by_cases hi : i = 0 <;> simp only [cellEmbed, hi, ite_true, ite_false] <;>
    field_simp <;> ring

theorem cellEmbed_injective (c : MeshCell) (hc : 0 < c.side) :
    Function.Injective (cellEmbed c) := by
  intro x y h
  have h₀ := cellEmbed_sub_coord c hc x y 0
  have h₁ := cellEmbed_sub_coord c hc x y 1
  rw [h, sub_self] at h₀ h₁
  norm_num at h₀ h₁
  have hn : (c.side : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp at h₀ h₁
  have hx : (planeX x : ℝ) = planeX y := by linarith
  have hy : (planeY x : ℝ) = planeY y := by linarith
  apply Prod.ext
  · exact_mod_cast hx
  · exact_mod_cast hy

theorem cellEmbed_boundary (c : MeshCell) (hc : 0 < c.side) {x : Site 0 0}
    (hx : x ∈ c.boundary) : ‖cellEmbed c x‖ = 1 := by
  obtain ⟨hs,hb⟩ := (mem_cell_boundary c x).mp hx
  have hn : (0 : ℝ) < c.side := by exact_mod_cast hc
  apply le_antisymm (cellEmbed_bounds c hc hs)
  have h₀ := norm_le_pi_norm (cellEmbed c x) 0
  have h₁ := norm_le_pi_norm (cellEmbed c x) 1
  norm_num [cellEmbed, Real.norm_eq_abs] at h₀ h₁
  rcases hb with h | h | h | h
  · have h' : (planeX x : ℝ) - planeX c.origin = 0 := by exact_mod_cast h
    simpa [h'] using h₀
  · have h' : (planeX x : ℝ) - planeX c.origin = c.side := by exact_mod_cast h
    have he : 2 * (c.side : ℝ) / c.side - 1 = 1 := by field_simp; ring
    simpa [h', he] using h₀
  · have h' : (planeY x : ℝ) - planeY c.origin = 0 := by exact_mod_cast h
    simpa [h'] using h₁
  · have h' : (planeY x : ℝ) - planeY c.origin = c.side := by exact_mod_cast h
    have he : 2 * (c.side : ℝ) / c.side - 1 = 1 := by field_simp; ring
    simpa [h', he] using h₁

theorem cellEmbed_dist_bond (c : MeshCell) (hc : 0 < c.side) (e : Bond 0) :
    dist (cellEmbed c e.1) (cellEmbed c e.tip) ≤ 2 / c.side := by
  have hn : (0 : ℝ) < c.side := by exact_mod_cast hc
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq, cellEmbed_sub_coord c hc]
  rcases e with ⟨x,d⟩
  fin_cases d <;> fin_cases i
  · change |2 * ((planeX x : ℝ) - planeX (x+(1,0))) / c.side| ≤ _
    have h : planeX x - planeX (x + (1,0)) = -1 := by
      change planeX x - (planeX x + 1) = -1
      omega
    have h' : (planeX x : ℝ) - planeX (x+(1,0)) = -1 := by exact_mod_cast h
    rw [h', abs_div, abs_of_pos hn]
    norm_num
  · change |2 * ((planeY x : ℝ) - planeY (x+(1,0))) / c.side| ≤ _
    have h : planeY (x+(1,0)) = planeY x := by
      change planeY x + 0 = planeY x
      omega
    rw [h, sub_self, mul_zero, zero_div, abs_zero]
    positivity
  · change |2 * ((planeX x : ℝ) - planeX (x+(0,1))) / c.side| ≤ _
    have h : planeX (x+(0,1)) = planeX x := by
      change planeX x + 0 = planeX x
      omega
    rw [h, sub_self, mul_zero, zero_div, abs_zero]
    positivity
  · change |2 * ((planeY x : ℝ) - planeY (x+(0,1))) / c.side| ≤ _
    have h : planeY x - planeY (x + (0,1)) = -1 := by
      change planeY x - (planeY x + 1) = -1
      omega
    have h' : (planeY x : ℝ) - planeY (x+(0,1)) = -1 := by exact_mod_cast h
    rw [h', abs_div, abs_of_pos hn]
    norm_num

private theorem mesh_round {n : ℕ} (hn : 0 < n) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ i : ℕ, i ≤ n ∧ |t - (2*(i : ℝ)/n-1)| ≤ 2/n ∧
      (t = -1 → i = 0) ∧ (t = 1 → i = n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ht₀,ht₁⟩ := abs_le.mp ht
  let a := (t+1)*(n : ℝ)/2
  have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg (mul_nonneg (by linarith) hn'.le) (by norm_num)
  have han : a ≤ n := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right (show t+1 ≤ 2 by linarith) hn'.le]
  let i := ⌊a⌋₊
  have hi : (i : ℝ) ≤ a := Nat.floor_le ha
  have hi' : a < (i : ℝ)+1 := Nat.lt_floor_add_one a
  refine ⟨i, Nat.floor_le_of_le han, ?_, ?_, ?_⟩
  · have h₁ : 2*(i : ℝ)/n ≤ t+1 := (div_le_iff₀ hn').mpr (by dsimp [a] at hi; linarith)
    rw [abs_of_nonneg (by linarith)]
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    dsimp [a] at hi'
    linarith
  · intro h
    simp [i,a,h]
  · intro h
    have he : a = n := by dsimp [a]; rw [h]; ring
    simp [i,he]

theorem cellEmbed_boundary_net (c : MeshCell) (hc : 0 < c.side)
    (z : Fin 2 → ℝ) (hz : ‖z‖ = 1) :
    ∃ x ∈ c.boundary, dist z (cellEmbed c x) ≤ 2/c.side := by
  have hcoord (i : Fin 2) : |z i| ≤ 1 := by
    simpa only [Real.norm_eq_abs,hz] using norm_le_pi_norm z i
  have hside : |z 0| = 1 ∨ |z 1| = 1 := by
    by_contra! h
    let r := max |z 0| |z 1|
    have hr : r < 1 := max_lt (lt_of_le_of_ne (hcoord 0) h.1)
      (lt_of_le_of_ne (hcoord 1) h.2)
    have hnorm : ‖z‖ ≤ r := (pi_norm_le_iff_of_nonneg
      ((abs_nonneg _).trans (le_max_left _ _))).mpr (by
        rw [Fin.forall_fin_two]
        exact ⟨le_max_left _ _, le_max_right _ _⟩)
    linarith
  obtain ⟨i,hi,hdi,hi₀,hi₁⟩ := mesh_round hc (z 0) (hcoord 0)
  obtain ⟨j,hj,hdj,hj₀,hj₁⟩ := mesh_round hc (z 1) (hcoord 1)
  have hor : i = 0 ∨ i = c.side ∨ j = 0 ∨ j = c.side := by
    rcases hside with h | h
    · rcases le_total 0 (z 0) with hp | hp
      · rw [abs_of_nonneg hp] at h
        exact Or.inr (Or.inl (hi₁ h))
      · rw [abs_of_nonpos hp] at h
        exact Or.inl (hi₀ (by linarith))
    · rcases le_total 0 (z 1) with hp | hp
      · rw [abs_of_nonneg hp] at h
        exact Or.inr (Or.inr (Or.inr (hj₁ h)))
      · rw [abs_of_nonpos hp] at h
        exact Or.inr (Or.inr (Or.inl (hj₀ (by linarith))))
  refine ⟨cellPoint c i j, (cellPoint_boundary c i j).mpr ⟨hi,hj,hor⟩, ?_⟩
  have ex : (planeX (cellPoint c i j) : ℝ) - planeX c.origin = i := by
    exact_mod_cast cellPoint_x c i j
  have ey : (planeY (cellPoint c i j) : ℝ) - planeY c.origin = j := by
    exact_mod_cast cellPoint_y c i j
  apply (dist_pi_le_iff (by positivity)).mpr
  intro μ
  fin_cases μ
  · change |z 0 - (2*((planeX (cellPoint c i j) : ℝ)-planeX c.origin)/c.side-1)| ≤ _
    rw [ex]
    exact hdi
  · change |z 1 - (2*((planeY (cellPoint c i j) : ℝ)-planeY c.origin)/c.side-1)| ≤ _
    rw [ey]
    exact hdj

end SigmaModel.ReplaceFilling
