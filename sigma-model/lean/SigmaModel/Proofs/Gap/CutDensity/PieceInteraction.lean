module

public import SigmaModel.Statements.Gap.Cuts
public import SigmaModel.Proofs.Gap.CutDensity.IntervalDepth
public import SigmaModel.Proofs.Gap.CutDensity.InteractionSums

/-! # GapPieceInteraction
The exterior interaction of a straight piece, including cyclic wrap, P2:L5851–5853.
An exterior point either crosses the normal buffer of width `k` or lies beyond a
tangential end. Summing over the interior depth at the ends gives a cost proportional
to the normal width. The normal buffer gives exponential decay per unit length.
-/

public section

namespace SigmaModel.GapPieceInteraction

open Gap

private def point {w : ℕ} (o : Site w w) (axis : Bool) (i j : ℤ) : Site w w :=
  if axis then o + ((i : ZMod w), (j : ZMod w)) else o + ((j : ZMod w), (i : ZMod w))

private theorem mem_rectangle {w : ℕ} (D : Rectangle w) (axis : Bool) (y : Site w w) :
    y ∈ D.sites ↔ ∃ i < D.axisLength axis, ∃ j < D.axisLength (!axis),
      y = point D.origin axis (i : ℤ) (j : ℤ) := by
  cases axis <;>
    simp only [Rectangle.sites, Rectangle.axisLength, point, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, ite_true, ite_false, Int.cast_natCast,
      Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  · constructor
    · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
      exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨j, i, ⟨hj, hi⟩, rfl⟩
  · constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem point_add {w : ℕ} (o : Site w w) (axis : Bool) (i a j : ℤ) :
    point (point o axis i 0) axis a j = point o axis (i + a) j := by
  cases axis <;> simp [point, add_assoc]

private theorem box_coordinates {w : ℕ} (D : Rectangle w) (axis : Bool) (k : ℕ)
    (x : Site w w) :
    x ∈ (D.normalBox axis k).sites ↔
      ∃ i < D.axisLength axis + 2*k, ∃ j < D.axisLength (!axis),
        x = point (point D.origin axis (-(2*(k : ℤ))) 0) axis (k + (i : ℤ)) j := by
  rw [mem_rectangle _ axis]
  have hnormal : (D.normalBox axis k).axisLength axis = D.axisLength axis + 2*k := by
    cases axis <;> rfl
  have htang : (D.normalBox axis k).axisLength (!axis) = D.axisLength (!axis) := by
    cases axis <;> rfl
  have horig : (D.normalBox axis k).origin = point D.origin axis (-(k : ℤ)) 0 := by
    cases axis <;>
      simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, point, Prod.ext_iff]
  simp only [hnormal, htang, horig, point_add]
  have he (i : ℕ) : -(k : ℤ) + i = -(2*(k : ℤ)) + ((k : ℤ) + i) := by ring
  simp only [he]

private theorem enclosing_coordinates {w : ℕ} (D : Rectangle w) (axis : Bool) (k i j : ℕ)
    (hi : i < D.axisLength axis + 4*k) (hj : j < D.axisLength (!axis)) :
    point (point D.origin axis (-(2*(k : ℤ))) 0) axis i j ∈
      (D.normalBox axis k).sites ∪ D.outerStrips axis k := by
  let n := D.axisLength axis
  let x := point (point D.origin axis (-(2*(k : ℤ))) 0) axis i j
  apply Finset.mem_union.mpr
  by_cases hlow : i < k
  · right
    apply Finset.mem_union_left
    rw [mem_rectangle _ axis]
    have h₁ : (((D.shiftNormal axis (-(2*k : ℤ))).slice axis 0 k)).axisLength axis = k := by
      cases axis <;> rfl
    have h₂ :
        (((D.shiftNormal axis (-(2*k : ℤ))).slice axis 0 k)).axisLength (!axis) =
          D.axisLength (!axis) := by cases axis <;> rfl
    have h₃ : ((D.shiftNormal axis (-(2*k : ℤ))).slice axis 0 k).origin =
        point D.origin axis (-(2*(k : ℤ))) 0 := by
      cases axis <;> simp [Rectangle.slice, Rectangle.shiftNormal, point, Prod.ext_iff]
    exact ⟨i, by rwa [h₁], j, by rwa [h₂], by rw [h₃]⟩
  by_cases hmid : i < n + 3*k
  · left
    rw [box_coordinates]
    refine ⟨i-k, by dsimp [n] at hmid; omega, j, hj, ?_⟩
    congr 1
    omega
  · right
    apply Finset.mem_union_right
    rw [mem_rectangle _ axis]
    have h₁ : (D.slice axis (n+k) k).axisLength axis = k := by cases axis <;> rfl
    have h₂ : (D.slice axis (n+k) k).axisLength (!axis) = D.axisLength (!axis) := by
      cases axis <;> rfl
    have h₃ : (D.slice axis (n+k) k).origin = point D.origin axis ((n : ℤ)+k) 0 := by
      cases axis <;> simp [Rectangle.slice, point]
    refine ⟨i-(n+3*k), by rw [h₁]; omega, j, by rwa [h₂], ?_⟩
    rw [h₃]
    simp only [point_add]
    congr 1
    omega

private def coord {w : ℕ} (axis : Bool) (x : Site w w) : ZMod w :=
  if axis then x.1 else x.2

private theorem coord_point {w : ℕ} (o : Site w w) (axis : Bool) (i j : ℤ) :
    coord axis (point o axis i j) = coord axis o + i ∧
      coord (!axis) (point o axis i j) = coord (!axis) o + j := by
  cases axis <;> simp [coord, point]

private theorem coord_dist_le {w : ℕ} (axis : Bool) (x y : Site w w) :
    (coord axis x - coord axis y).valMinAbs.natAbs ≤ siteDist x y := by
  cases axis <;> simp [coord, siteDist]

private theorem eq_of_coords {w : ℕ} (axis : Bool) {x y : Site w w}
    (h₁ : coord axis x = coord axis y) (h₂ : coord (!axis) x = coord (!axis) y) : x = y := by
  cases axis <;> simp_all [coord, Prod.ext_iff]

private theorem outside_dist {w n h i j k : ℕ} (o : Site w w) (axis : Bool) (y : Site w w)
    (hki : k ≤ i + 1) (hin : i + k ≤ n) (hj : j < h)
    (hy : ∀ a < n, ∀ b < h, y ≠ point o axis (a : ℤ) (b : ℤ)) :
    k ≤ siteDist (point o axis (i : ℤ) (j : ℤ)) y ∨
      min j (h-1-j) ≤ siteDist (point o axis (i : ℤ) (j : ℤ)) y := by
  have hx := coord_point o axis (i : ℤ) (j : ℤ)
  by_cases hy₁ : ∃ a < n, coord axis y = coord axis o + (a : ZMod w)
  · obtain ⟨a, ha, hea⟩ := hy₁
    right
    have hy₂ (b : ℕ) (hb : b < h) : coord (!axis) y ≠ coord (!axis) o + (b : ZMod w) := by
      intro heb
      have hh := coord_point o axis (a : ℤ) (b : ℤ)
      exact hy a ha b hb (eq_of_coords axis
        (hea.trans (by simpa using hh.1.symm)) (heb.trans (by simpa using hh.2.symm)))
    have hl : min j (h-1-j) ≤ j + 1 := by omega
    have hr : j + min j (h-1-j) ≤ h := by omega
    have hd := intervalDepth_le (coord (!axis) o) (coord (!axis) y) hl hr hy₂
    exact hd.trans (by simpa only [hx.2, Int.cast_natCast] using
      (coord_dist_le (!axis) (point o axis (i : ℤ) (j : ℤ)) y))
  · left
    have hd := intervalDepth_le (coord axis o) (coord axis y) hki hin
      (fun a ha hea => hy₁ ⟨a, ha, hea⟩)
    exact hd.trans (by simpa only [hx.1, Int.cast_natCast] using
      (coord_dist_le axis (point o axis (i : ℤ) (j : ℤ)) y))

private theorem sum_box {w : ℕ} [NeZero w] (D : Rectangle w) (axis : Bool) (k : ℕ)
    (hn : D.axisLength axis + 2*k ≤ w) (ht : D.axisLength (!axis) ≤ w)
    (f : Site w w → ℝ) :
    ∑ x ∈ (D.normalBox axis k).sites, f x =
      ∑ i ∈ Finset.range (D.axisLength axis + 2*k),
        ∑ j ∈ Finset.range (D.axisLength (!axis)),
          f (point (point D.origin axis (-(2*(k : ℤ))) 0) axis (k + (i : ℤ)) j) := by
  let o := point D.origin axis (-(2*(k : ℤ))) 0
  let p (a : ℕ × ℕ) := point o axis (k + (a.1 : ℤ)) a.2
  let R := Finset.range (D.axisLength axis + 2*k) ×ˢ Finset.range (D.axisLength (!axis))
  have hR : (D.normalBox axis k).sites = R.image p := by
    ext x
    rw [box_coordinates]
    simp only [R, p, o, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, j, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i, hi, j, hj, rfl⟩
  have inj : Set.InjOn p ↑R := by
    rintro ⟨i,j⟩ h₁ ⟨a,b⟩ h₂ hp
    simp only [R, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have eq₁ := congrArg (coord axis) hp
    have eq₂ := congrArg (coord (!axis)) hp
    simp only [p, (coord_point _ _ _ _).1, Int.cast_add, Int.cast_natCast,
      add_right_inj] at eq₁
    simp only [p, (coord_point _ _ _ _).2, Int.cast_natCast, add_right_inj] at eq₂
    have ei := congrArg ZMod.val eq₁
    have ej := congrArg ZMod.val eq₂
    rw [ZMod.val_natCast_of_lt (h₁.1.trans_le hn),
      ZMod.val_natCast_of_lt (h₂.1.trans_le hn)] at ei
    rw [ZMod.val_natCast_of_lt (h₁.2.trans_le ht),
      ZMod.val_natCast_of_lt (h₂.2.trans_le ht)] at ej
    exact Prod.ext ei ej
  rw [hR, Finset.sum_image inj, Finset.sum_product]

private theorem box_row_le {w : ℕ} [NeZero w] {a c : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hac : 2*a ≤ c) (D : Rectangle w) (axis : Bool) (k i j : ℕ)
    (hi : i < D.axisLength axis + 2*k) (hj : j < D.axisLength (!axis)) :
    let o := point D.origin axis (-(2*(k : ℤ))) 0
    let x := point o axis ((k : ℤ)+i) j
    let T := Finset.univ \ ((D.normalBox axis k).sites ∪ D.outerStrips axis k)
    ∑ y ∈ T, Real.exp (-c * siteDist x y) ≤
      (Real.exp (-a*k) + Real.exp (-a * (min j (D.axisLength (!axis)-1-j) : ℕ))) *
        (4/a)^2 := by
  dsimp only
  rw [← Int.natCast_add]
  apply exp_row_le_of_dist_or ha ha₁ hac
  intro y hy
  refine outside_dist (n := D.axisLength axis + 4*k) _ _ _ (by omega) (by omega) hj ?_
  intro u hu t ht he
  exact (Finset.mem_sdiff.mp hy).2 (he ▸ enclosing_coordinates D axis k u t hu ht)

private theorem interaction_le {C c a : ℝ} (hC : 0 < C) (ha : 0 < a) (ha₁ : a < 1)
    (hac : 2*a ≤ c) {w : ℕ} [NeZero w] (D : Rectangle w) (axis : Bool) (k : ℕ)
    (hD : D.valid) (hb : D.axisLength axis ≤ k) (hw : D.axisLength axis + 4*k ≤ w) :
    interaction C c (D.normalBox axis k).sites
        (Finset.univ \ ((D.normalBox axis k).sites ∪ D.outerStrips axis k)) ≤
      (C * (4/a)^2 * 3 * (2/a + 2 / (1 - Real.exp (-a)))) *
        (k + (D.axisLength (!axis) : ℝ)*Real.exp (-(a/2)*k)) := by
  let n := D.axisLength axis
  let h := D.axisLength (!axis)
  let M := (4/a)^2
  let E := 2 / (1 - Real.exp (-a))
  have hE : 0 ≤ E := by
    exact div_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have ht : h ≤ w := by
    have hh := hD.2.2
    cases axis
    · exact (le_max_left D.width D.height).trans hh
    · exact (le_max_right D.width D.height).trans hh
  have hn : n + 2*k ≤ w := by change n + 4*k ≤ w at hw; omega
  let T := Finset.univ \ ((D.normalBox axis k).sites ∪ D.outerStrips axis k)
  let f (x : Site w w) := ∑ y ∈ T, Real.exp (-c * siteDist x y)
  change C * ∑ x ∈ (D.normalBox axis k).sites, f x ≤ _
  rw [sum_box D axis k hn ht f]
  have hr (i : ℕ) (hi : i ∈ Finset.range (n+2*k)) :
      ∑ j ∈ Finset.range h,
        f (point (point D.origin axis (-(2*(k : ℤ))) 0) axis ((k : ℤ)+i) j) ≤
        ((h : ℝ) * Real.exp (-a*k) + E) * M := by
    calc
      _ ≤ ∑ j ∈ Finset.range h, (Real.exp (-a*k) +
          Real.exp (-a * (min j (h-1-j) : ℕ))) * M :=
        Finset.sum_le_sum fun j hj => box_row_le ha ha₁ hac D axis k i j
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      _ ≤ _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sum_exp_depth_le ha h)) (sq_nonneg _)
  calc
    _ ≤ C * ∑ _i ∈ Finset.range (n+2*k), (((h : ℝ) * Real.exp (-a*k) + E) * M) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) hC.le
    _ = C * ((n : ℝ)+2*k) * (((h : ℝ) * Real.exp (-a*k) + E) * M) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    _ ≤ C * (3*(k : ℝ)) * (((h : ℝ) * Real.exp (-a*k) + E) * M) := by
      have hnk : (n : ℝ) ≤ k := by exact_mod_cast hb
      gcongr
      linarith
    _ ≤ _ := by
      have hlin : (a/2)*(k : ℝ) ≤ Real.exp ((a/2)*k) := by
        linarith [Real.add_one_le_exp ((a/2)*k)]
      have hscale : (k : ℝ) ≤ (2/a) * Real.exp ((a/2)*k) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith
      have hdecay : (k : ℝ) * Real.exp (-a*k) ≤ (2/a) * Real.exp (-(a/2)*k) := by
        calc
          _ ≤ ((2/a) * Real.exp ((a/2)*k)) * Real.exp (-a*k) :=
            mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hterm := mul_le_mul_of_nonneg_left hdecay (show (0 : ℝ) ≤ h by positivity)
      have hkh : (k : ℝ) * ((h : ℝ) * Real.exp (-a*k) + E) ≤
          (2/a+E) * (k + (h : ℝ) * Real.exp (-(a/2)*k)) := by
        have h₁ : 0 ≤ (2/a) * (k : ℝ) := by positivity
        have h₂ : 0 ≤ E * (h : ℝ) * Real.exp (-(a/2)*k) := by positivity
        nlinarith only [h₁, h₂, hterm]
      have hcM : 0 ≤ C * M * 3 := by positivity
      convert mul_le_mul_of_nonneg_left hkh hcM using 1 <;> ring

end SigmaModel.GapPieceInteraction

namespace SigmaModel

open GapPieceInteraction

theorem GapPieceInteraction.proof : GapPieceInteraction.Stmt := by
  intro C c hC hc
  let a := min (c/2) (1/2)
  have ha : 0 < a := lt_min (half_pos hc) (by norm_num)
  have ha₁ : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hac : 2*a ≤ c := by linarith [min_le_left (c/2) (1/2 : ℝ)]
  have hgap : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine ⟨C * (4/a)^2 * 3 * (2/a + 2/(1 - Real.exp (-a))), a/2,
    by positivity, half_pos ha, ?_⟩
  intro w _ _ D axis k hD _ hb hw
  exact interaction_le hC ha ha₁ hac D axis k hD hb hw

end SigmaModel
