module

public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment

/-!
# Folding errors controlled by the square of the majorant (P2:L1092)

A site changed by folding is separated from the pole by a fixed chord.
Agreement up to the first such site controls the value error.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactLocalCentres

variable {g : Grid} {n : ℕ}

@[expose] noncomputable def foldedField (e : Sph n) (V : Config g.Y n)
    (h : ∀ y, ‖compactFoldContract e (V y) 1‖ = 1) : Config g.Y n :=
  fun y => ⟨compactFoldContract e (V y) 1, by
    rw [Metric.mem_sphere, dist_zero_right, h y]⟩

theorem foldedField_data (hfold : CompactFoldContract.Stmt) (hn : 3 ≤ n)
    (V : Config g.Y n) (x : g.X) {τ : ℝ} (hV : V ∈ chart (4 * τ)) :
    ∃ W : Config g.Y n, W ∈ chart (4 * τ) ∧
      (∀ Y, (1 / 2 : ℝ) ≤ inner ℝ (V (g.index x) : Amb n) (W Y : Amb n)) ∧
      (∀ Y, ‖(W Y : Amb n) - V (g.index x)‖ ≤ ‖(V Y : Amb n) - V (g.index x)‖) ∧
      ∀ Y, W Y ≠ V Y → (1 / 2 : ℝ) < ‖(V Y : Amb n) - V (g.index x)‖ := by
  obtain ⟨C, -, h⟩ := hfold n hn
  let e := V (g.index x)
  have hnorm (Y : g.Y) : ‖compactFoldContract e (V Y) 1‖ = 1 :=
    ((h e (V Y) (V Y)).1 1 (by norm_num)).1
  let W := foldedField e V hnorm
  have he : compactFoldContract e e 1 = (e : Amb n) :=
    fold_fixes_near hfold hn e e (by simp)
  refine ⟨W, ?_, fun Y => fold_cap e (V Y), ?_, ?_⟩
  · intro b
    exact ((h e (V b.1) (V b.tip)).1 1 (by norm_num)).2.1.trans_lt (hV b)
  · intro Y
    change ‖compactFoldContract e (V Y) 1 - (e : Amb n)‖ ≤ _
    simpa only [he] using ((h e (V Y) e).1 1 (by norm_num)).2.1
  · intro Y hY
    by_contra h'
    push Not at h'
    apply hY
    exact Subtype.ext (fold_fixes_near hfold hn e (V Y) h')

/-- A scalar estimate used when a site at distance d has changed by a fixed
chord. -/
theorem exp_le_squared_majorant {a r : ℝ} (_ha : 0 ≤ a) (hr : 2 * a < r)
    (p d : ℝ) (_hp : 0 ≤ p) (hd : 0 ≤ d)
    (h : (1 / 2 : ℝ) ≤ d * Real.exp (a * d) * p) :
    Real.exp (-r * d) ≤ (8 / (r - 2 * a) ^ 2) * p ^ 2 := by
  let b := r - 2 * a
  have hb : 0 < b := by dsimp [b]; linarith
  have hsq : (1 / 4 : ℝ) ≤ d ^ 2 * Real.exp (2 * a * d) * p ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h 2
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    have he : Real.exp (a * d * 2) = Real.exp (2 * a * d) := by congr 1; ring
    simpa [mul_assoc, he, mul_comm, mul_left_comm] using hh
  have hexp := Real.pow_div_factorial_le_exp (b * d) (mul_nonneg hb.le hd) 2
  norm_num at hexp
  have hprod : d ^ 2 * Real.exp (-b * d) ≤ 2 / b ^ 2 := by
    rw [show -b * d = -(b * d) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hb)).mpr
    nlinarith
  calc
    _ = 4 * Real.exp (-r * d) * (1 / 4 : ℝ) := by ring
    _ ≤ 4 * Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * a * d) * p ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (d ^ 2 * Real.exp (-b * d)) * p ^ 2 := by
      rw [show 4 * Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * a * d) * p ^ 2) =
        4 * (d ^ 2 * (Real.exp (-r * d) * Real.exp (2 * a * d))) * p ^ 2 by ring,
        ← Real.exp_add]
      rw [show -r * d + 2 * a * d = -b * d by dsimp [b]; ring]
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg p)
      convert he using 1; dsimp [b]; ring

theorem weighted_chord_square_sum {a r : ℝ} (ha : 0 ≤ a) (hr : 2 * a < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (n : ℕ) (V : Config g.Y n) (x : g.X),
      ∑ y, Real.exp (-r * siteDist (g.index x) y) *
          ‖(V y : Amb n) - V (g.index x)‖ ^ 2 ≤ C * g.majorant a V x ^ 2 := by
  obtain ⟨C, hC, h⟩ := sum_weighted_chord (a := a) (r := r / 2) ha (by linarith)
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro g n V x
  let f (y : g.Y) := Real.exp (-(r / 2) * siteDist (g.index x) y) *
    ‖(V y : Amb n) - V (g.index x)‖
  calc
    _ = ∑ y, f y ^ 2 := by
      apply Finset.sum_congr rfl
      intro y _
      unfold f
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
      exact Or.inl (by ring)
    _ ≤ (∑ y, f y) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)
    _ ≤ (C * g.majorant a V x) ^ 2 := pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => by positivity) (h g n V x) 2
    _ = _ := by ring

theorem folded_value_error {a r D : ℝ} (ha : 0 ≤ a) (hr : 2 * a < r) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (n : ℕ) (x : g.X)
      (F : Config g.Y n → Sph n) (V W : Config g.Y n),
      (∀ Y, W Y ≠ V Y → (1 / 2 : ℝ) < ‖(V Y : Amb n) - V (g.index x)‖) →
      (∀ l : ℕ, D ≤ (l : ℝ) → (∀ Y, siteDist (g.index x) Y ≤ l → V Y = W Y) →
        ‖(F V : Amb n) - F W‖ ≤ D * Real.exp (-r * l)) →
      ‖(F V : Amb n) - F W‖ ≤ C * g.majorant a V x ^ 2 := by
  let C₀ := D * Real.exp r + 2 * Real.exp (r * (D + 1))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * (8 / (r - 2 * a) ^ 2), by positivity, ?_⟩
  intro g n x F V W hchanged hlocal
  classical
  let P := Finset.univ.filter fun Y : g.Y => W Y ≠ V Y
  by_cases hP : P.Nonempty
  · obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image P (siteDist (g.index x)) hP
    let d := siteDist (g.index x) Y
    have hY' : W Y ≠ V Y := (Finset.mem_filter.mp hY).2
    have hd : 0 < d := by
      by_contra h'
      have hzero : siteDist (g.index x) Y = 0 := by omega
      have he := (Bg.PathGeometry.dist_zero_iff _ _).mp hzero
      have h := hchanged Y hY'
      rw [← he, sub_self, norm_zero] at h
      norm_num at h
    have hbound : ‖(F V : Amb n) - F W‖ ≤ C₀ * Real.exp (-r * d) := by
      by_cases hl : D ≤ ((d - 1 : ℕ) : ℝ)
      · have hagree (Z : g.Y) (hZ : siteDist (g.index x) Z ≤ d - 1) : V Z = W Z := by
          by_contra h
          have hz : Z ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => h h'.symm⟩
          have hh := hmin Z hz
          exact (by omega : False)
        have h := hlocal (d - 1) hl hagree
        have he : Real.exp (-r * ((d - 1 : ℕ) : ℝ)) =
            Real.exp r * Real.exp (-r * d) := by
          rw [← Real.exp_add, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          congr 1
          ring
        rw [he, ← mul_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))
      · have hn (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
          have h := q.property
          rwa [Metric.mem_sphere, dist_zero_right] at h
        have hnorm := norm_sub_le (F V : Amb n) (F W : Amb n)
        rw [hn, hn] at hnorm
        have hd' : (d : ℝ) ≤ D + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hl
          linarith
        have hpos : 0 ≤ r := by linarith
        have hprod : 1 ≤ Real.exp (r * (D + 1)) * Real.exp (-r * d) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        refine hnorm.trans ?_
        calc
          _ ≤ (2 * Real.exp (r * (D + 1))) * Real.exp (-r * d) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
            (mul_nonneg hD (Real.exp_nonneg _))) (by positivity)
    have hp := majorant_nonneg g a V x
    have hh := (hchanged Y hY').le.trans (chord_le_weighted_majorant g ha V x Y)
    exact hbound.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (exp_le_squared_majorant ha hr _ _ hp (Nat.cast_nonneg d) hh) hC₀.le)
  · have he : V = W := by
      funext Y
      by_contra h
      exact hP ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => h h'.symm⟩⟩
    rw [he, sub_self, norm_zero]
    positivity

end SigmaModel.CompactLocalCentres



