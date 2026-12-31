module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Cost.TraceLow.Geometry

/-! Profile oscillations and successive cell averages, L5546–L5549. -/

public section

namespace SigmaModel.MobTrialDifference

open CostTuples

/-- The difference of profile values in a square is bounded by twice the
side length times the internal edge bound. -/
theorem square_oscillation {R s : ℕ} (a : Site R R) (f : Site R R → ℂ)
    (M : ℝ) (hM : 0 ≤ M)
    (hedge : ∀ x ∈ square a s, ∀ i : Fin 2, x + step R R i ∈ square a s →
      ‖f (x + step R R i) - f x‖ ≤ M) :
    ∀ x ∈ square a s, ‖f x - f a‖ ≤ 2 * s * M := by
  have h₁ (i j : ℕ) (hi : i + 1 < s) (hj : j < s) :
      ‖f (squareCorner a (i + 1) j) - f (squareCorner a i j)‖ ≤ M := by
    have he : squareCorner a i j + step R R 0 = squareCorner a (i+1) j := by
      simp [squareCorner, step, Nat.cast_add, add_assoc]
    rw [← he]
    apply hedge
    · exact mem_square_coords.mpr ⟨i, by omega, j, hj, rfl⟩
    · rw [he]
      exact mem_square_coords.mpr ⟨_, hi, _, hj, rfl⟩
  have h₂ (i j : ℕ) (hi : i < s) (hj : j + 1 < s) :
      ‖f (squareCorner a i (j + 1)) - f (squareCorner a i j)‖ ≤ M := by
    have he : squareCorner a i j + step R R 1 = squareCorner a i (j+1) := by
      simp [squareCorner, step, Nat.cast_add, add_assoc]
    rw [← he]
    apply hedge
    · exact mem_square_coords.mpr ⟨i, hi, j, by omega, rfl⟩
    · rw [he]
      exact mem_square_coords.mpr ⟨_, hi, _, hj, rfl⟩
  have hor (i : ℕ) (hi : i < s) : ‖f (squareCorner a i 0) - f a‖ ≤ i * M := by
    induction i with
    | zero => simp [squareCorner, ← Prod.zero_eq_mk]
    | succ i ih =>
      have h := dist_triangle (f (squareCorner a (i+1) 0)) (f (squareCorner a i 0)) (f a)
      simp only [dist_eq_norm] at h
      have hstep := h₁ i 0 hi (by omega)
      push_cast
      linarith [ih (by omega)]
  have vert (i j : ℕ) (hi : i < s) (hj : j < s) :
      ‖f (squareCorner a i j) - f (squareCorner a i 0)‖ ≤ j * M := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := dist_triangle (f (squareCorner a i (j+1))) (f (squareCorner a i j))
        (f (squareCorner a i 0))
      simp only [dist_eq_norm] at h
      have hstep := h₂ i j hi hj
      push_cast
      linarith [ih (by omega)]
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  have h := dist_triangle (f (squareCorner a i j)) (f (squareCorner a i 0)) (f a)
  simp only [dist_eq_norm] at h
  have hi' : (i : ℝ) ≤ s := by exact_mod_cast hi.le
  have hj' : (j : ℝ) ≤ s := by exact_mod_cast hj.le
  calc
    _ ≤ i * M + j * M := by linarith [hor i hi, vert i j hi hj]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hi' hM,
      mul_le_mul_of_nonneg_right hj' hM]

/-- The cell average is within a uniform oscillation bound of any reference
value common to the cell. -/
theorem mean_sub_le {X : Type*} (S : Finset X) (hS : S.Nonempty)
    (f : X → ℂ) (v : ℂ) (M : ℝ) (hM : ∀ x ∈ S, ‖f x - v‖ ≤ M) :
    ‖(S.card : ℂ)⁻¹ * (∑ x ∈ S, f x) - v‖ ≤ M := by
  have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hcr : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  rw [← show (S.card : ℂ)⁻¹ * (∑ x ∈ S, (f x - v)) =
      (S.card : ℂ)⁻¹ * (∑ x ∈ S, f x) - v by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x - v‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      have h := Finset.sum_le_sum hM
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcr.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hcr.ne', one_mul])

/-- A grid cell and its ancestor are constant on each child square. -/
theorem cell_ancestor {R S v : ℕ} [NeZero R] (a : Site R R)
    (hS : S ≤ R) (hv : 0 < v) (hd : v ∣ S)
    {x y : Site R R} (hx : x ∈ square a S) (hy : y ∈ costCell a v x) :
    costCell a v y = costCell a v x ∧
      ∀ d : ℕ, costCell a (v * d) y = costCell a (v * d) x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  have hval {k : ℕ} (hk : k < S) : ((k : ZMod R)).val = k :=
    ZMod.val_natCast_of_lt (hk.trans_le hS)
  have hcell (w : ℕ) {i j : ℕ} (hi : i < S) (hj : j < S) :
      costCell a w (squareCorner a i j) =
        square (squareCorner a (i / w * w) (j / w * w)) w := by
    simp only [costCell, squareCorner, Prod.fst_add, Prod.snd_add,
      add_sub_cancel_left, hval hi, hval hj]
  rw [hcell v hi hj] at hy
  obtain ⟨u, hu, t, ht, rfl⟩ := mem_square_coords.mp hy
  rw [squareCorner_add]
  have hoff {i u : ℕ} (hi : i < S) (hu : u < v) : i / v * v + u < S := by
    obtain ⟨c, rfl⟩ := hd
    have h : i / v < c := Nat.div_lt_of_lt_mul hi
    calc
      _ < i / v * v + v := Nat.add_lt_add_left hu _
      _ = v * (i / v + 1) := by rw [Nat.mul_succ, Nat.mul_comm v (i / v)]
      _ ≤ _ := Nat.mul_le_mul_left v h
  have he {i u : ℕ} (hu : u < v) : (i / v * v + u) / v = i / v := by
    rw [mul_comm, Nat.mul_add_div hv, Nat.div_eq_of_lt hu, add_zero]
  constructor
  · rw [hcell v (hoff hi hu) (hoff hj ht), hcell v hi hj, he hu, he ht]
  · intro d
    rw [hcell _ (hoff hi hu) (hoff hj ht), hcell _ hi hj]
    simp only [← Nat.div_div_eq_div_mul, he hu, he ht]

/-- The lifted cells at side v in a divisible square agree with the literal grid cells. -/
theorem child_cell_eq {R v d : ℕ} [NeZero R] (a : Site R R)
    (hR : v * d ≤ R) (hv : 0 < v) (hdiv : v ∣ R)
    (o : Fin d × Fin d) {x : Site R R} (hx : x ∈ square (childSquareCorner a v o) v) :
    costCellOf a v x = square (childSquareCorner a v o) v := by
  rw [← CostTraceLow.costCell_eq_costCellOf hdiv]
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  rw [childSquareCorner, squareCorner_add]
  have hlt (o : Fin d) {i : ℕ} (hi : i < v) : v * o.val + i < R := by
    have h := Nat.mul_le_mul_left v (Nat.succ_le_of_lt o.isLt)
    rw [Nat.mul_succ] at h
    omega
  simp only [costCell, squareCorner, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    ZMod.val_natCast_of_lt (hlt o.1 hi), ZMod.val_natCast_of_lt (hlt o.2 hj),
    Nat.mul_add_div hv, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, add_zero,
    Nat.mul_comm]

/-- The box-supported successive profile averages of L5546. -/
@[expose] noncomputable def averagedProfile {R : ℕ} (a : Site R R) (S v : ℕ)
    (f : Site R R → ℂ) (x : Site R R) : ℂ :=
  if x ∈ square a S then
    ((costCellOf a v x).card : ℂ)⁻¹ * ∑ y ∈ costCellOf a v x, f y
  else 0

/-- Each of the two averages in a consecutive profile difference is constant
on a fine cell. -/
theorem difference_const {R L J l : ℕ} [NeZero R] (hL : 2 ≤ L) (hl : l < J)
    (hd : L ^ J ∣ R) (a : Site R R) (f : Site R R → ℂ)
    (o : Fin (L ^ (J-l)) × Fin (L ^ (J-l))) :
    let E := square (childSquareCorner a (L ^ l) o) (L ^ l)
    ∀ x ∈ E, ∀ y ∈ E,
      averagedProfile a (L ^ J) (L ^ l) f x -
        averagedProfile a (L ^ J) (L ^ (l+1)) f x =
      averagedProfile a (L ^ J) (L ^ l) f y -
        averagedProfile a (L ^ J) (L ^ (l+1)) f y := by
  dsimp only
  let v := L ^ l
  let d := L ^ (J-l)
  have hv : 0 < v := pow_pos (by omega) _
  have he : v * d = L ^ J := by rw [← pow_add, Nat.add_sub_cancel' hl.le]
  have hR : v * d ≤ R := he ▸ Nat.le_of_dvd (NeZero.pos R) hd
  have hdv : v ∣ R := (pow_dvd_pow L hl.le).trans hd
  have hdp : L ^ (l+1) ∣ R := (pow_dvd_pow L hl).trans hd
  have hsub := (child_squares hR hv a).1 o |>.1
  rw [he] at hsub
  intro x hx y hy
  have hx' := child_cell_eq a hR hv hdv o hx
  have hy' := child_cell_eq a hR hv hdv o hy
  have hn := (cell_ancestor a (Nat.le_of_dvd (NeZero.pos R) hd) hv
    (pow_dvd_pow L hl.le) (hsub hx) (by
      rw [CostTraceLow.costCell_eq_costCellOf hdv, hx']; exact hy)).2 L
  rw [← pow_succ, CostTraceLow.costCell_eq_costCellOf hdp,
    CostTraceLow.costCell_eq_costCellOf hdp] at hn
  dsimp [v] at hx' hy'
  simp only [averagedProfile, ite_eq_left (hsub hx), ite_eq_left (hsub hy), hx', hy', hn]

/-- Consecutive averages differ by at most four times the coarse-cell side
times the bound for a single internal edge. -/
theorem difference_bound {R L J l : ℕ} [NeZero R] (hL : 2 ≤ L) (hl : l < J)
    (hd : L ^ J ∣ R) (a : Site R R) (f : Site R R → ℂ)
    (M : ℝ) (hM : 0 ≤ M)
    (hedge : ∀ x ∈ square a (L ^ J), ∀ i : Fin 2, x + step R R i ∈ square a (L ^ J) →
      ‖f (x + step R R i) - f x‖ ≤ M)
    {x : Site R R} (hx : x ∈ square a (L ^ J)) :
    ‖averagedProfile a (L ^ J) (L ^ l) f x -
      averagedProfile a (L ^ J) (L ^ (l+1)) f x‖ ≤ 4 * (L : ℝ) ^ (l+1) * M := by
  let v := L ^ l
  let w := L ^ (l+1)
  let Q := square a (L ^ J)
  let D := costCellOf a v x
  let E := costCellOf a w x
  have hR : L ^ J ≤ R := Nat.le_of_dvd (NeZero.pos R) hd
  have hv : 0 < v := pow_pos (by omega) _
  have hdv : v ∣ R := (pow_dvd_pow L hl.le).trans hd
  have hdw : w ∣ R := (pow_dvd_pow L hl).trans hd
  have hpart := (CostLevelPartition.proof L R R (L ^ J) J hL
    (pow_pos (by omega : 0 < L) _) dvd_rfl (Or.inr hR) (Or.inr hR) a).1
  have hD : x ∈ D := by
    change x ∈ costCellOf a v x
    rw [← CostTraceLow.costCell_eq_costCellOf hdv]
    exact (hpart l hl.le x hx).1
  have hE : x ∈ E ∧ E ⊆ Q := by
    change x ∈ costCellOf a w x ∧ costCellOf a w x ⊆ Q
    rw [← CostTraceLow.costCell_eq_costCellOf hdw]
    exact ⟨(hpart (l+1) hl x hx).1, (hpart (l+1) hl x hx).2.1⟩
  have hsub : D ⊆ E := by
    intro y hy
    have hy' : y ∈ Q := (hpart l hl.le x hx).2.1
      (by rwa [CostTraceLow.costCell_eq_costCellOf hdv])
    have hh := (cell_ancestor a hR hv (pow_dvd_pow L hl.le) hx
      (by rwa [CostTraceLow.costCell_eq_costCellOf hdv])).2 L
    rw [← pow_succ, CostTraceLow.costCell_eq_costCellOf hdw,
      CostTraceLow.costCell_eq_costCellOf hdw] at hh
    have hyE := (hpart (l+1) hl y hy').1
    rw [CostTraceLow.costCell_eq_costCellOf hdw, hh] at hyE
    exact hyE
  let c := screenVertex a w (screenOwner (R / w) (R / w) a w x)
  have hosc : ∀ y ∈ E, ‖f y - f c‖ ≤ 2 * (w : ℝ) * M :=
    square_oscillation c f M hM (fun y hy i hy' => hedge y (hE.2 hy) i (hE.2 hy'))
  have h₁ := mean_sub_le D ⟨x, hD⟩ f (f c) _ (fun y hy => hosc y (hsub hy))
  have h₂ := mean_sub_le E ⟨x, hE.1⟩ f (f c) _ hosc
  simp only [averagedProfile, ite_eq_left hx]
  change ‖(D.card : ℂ)⁻¹ * (∑ y ∈ D, f y) -
      (E.card : ℂ)⁻¹ * (∑ y ∈ E, f y)‖ ≤ _
  have h := dist_triangle ((D.card : ℂ)⁻¹ * (∑ y ∈ D, f y)) (f c)
    ((E.card : ℂ)⁻¹ * (∑ y ∈ E, f y))
  rw [dist_comm (f c), dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
  dsimp [w] at h₁ h₂
  push_cast at h₁ h₂
  linarith

theorem averagedProfile_one {R S : ℕ} [NeZero R] (a x : Site R R)
    (f : Site R R → ℂ) (hx : x ∈ square a S) :
    averagedProfile a S 1 f x = f x := by
  have he : costCellOf a 1 x = {x} := by
    rw [← CostTraceLow.costCell_eq_costCellOf (one_dvd R)]
    unfold costCell
    simp only [Nat.div_one, mul_one, ZMod.natCast_zmod_val]
    have h : a + (x.1 - a.1, x.2 - a.2) = x := by
      apply Prod.ext <;> simp [add_sub_cancel]
    rw [h]
    simp [square, ← Prod.zero_eq_mk]
  simp [averagedProfile, hx, he]

end SigmaModel.MobTrialDifference


