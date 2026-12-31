module

public import SigmaModel.Statements.Del.RefinementPieces
public import SigmaModel.Proofs.Del.SampleMollification.General
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The affine interpolant of one lattice sample
Facts about `Del.affineField` used for `DelSampleMollification.Stmt` (P2:L4461–4474):
the formula in one cell, the bound by one, the Lipschitz constant, and the derivative
at the points which are off the grid lines and the diagonals.
-/

@[expose] public section

namespace SigmaModel.DelSampleMollification

open Compact Stiff Del MeasureTheory Set

noncomputable section

variable {R : ℕ}

/-- The site at the integer offset (m, n) from o. -/
def node (o : Site R R) (m n : ℤ) : Site R R := o + ((m : ZMod R), (n : ZMod R))

theorem node_right (o : Site R R) (m n : ℤ) : node o (m+1) n = node o m n + latticeStep 0 := by
  simp [node, latticeStep, add_assoc]

theorem node_top (o : Site R R) (m n : ℤ) : node o m (n+1) = node o m n + latticeStep 1 := by
  simp [node, latticeStep, add_assoc]

/-- The difference of the sample along one bond. -/
def diff (q : Spins R 3) (a : Fin 2) (p : Site R R) : Amb 3 :=
  (q (p+latticeStep a) : Amb 3) - q p

theorem norm_spin_val (q : Spins R 3) (p : Site R R) : ‖(q p : Amb 3)‖ = 1 := by
  simp

theorem norm_diff_le_two (q : Spins R 3) (a : Fin 2) (p : Site R R) : ‖diff q a p‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_spin_val, norm_spin_val]
  norm_num

/-- The interpolant in one cell, in the cell coordinates. -/
def cell (q : Spins R 3) (p : Site R R) (x y : ℝ) : Amb 3 :=
  (q p : Amb 3) + x • diff q 0 p + y • diff q 1 p +
    max (x+y-1) 0 • (diff q 0 (p+latticeStep 1) - diff q 0 p)

theorem cell_lower (q : Spins R 3) (p : Site R R) {x y : ℝ} (h : x+y ≤ 1) :
    cell q p x y = (1-x-y) • (q p : Amb 3) + x • (q (p+latticeStep 0) : Amb 3) +
      y • (q (p+latticeStep 1) : Amb 3) := by
  rw [cell, max_eq_right (by linarith), zero_smul, add_zero, diff, diff]
  module

theorem cell_upper (q : Spins R 3) (p : Site R R) {x y : ℝ} (h : ¬x+y ≤ 1) :
    cell q p x y = (x+y-1) • (q (p+latticeStep 0+latticeStep 1) : Amb 3) +
      (1-y) • (q (p+latticeStep 0) : Amb 3) + (1-x) • (q (p+latticeStep 1) : Amb 3) := by
  rw [cell, max_eq_left (by linarith [not_le.mp h]), diff, diff, diff,
    add_right_comm p (latticeStep 1)]
  module

theorem norm_cell_le_one (q : Spins R 3) (p : Site R R) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : ‖cell q p x y‖ ≤ 1 := by
  have h3 : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 → ∀ u v w : Amb 3,
      ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → ‖a • u + b • v + c • w‖ ≤ 1 := by
    intro a b c ha hb hc hs u v w hu hv hw
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hu, hv, hw, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
    linarith
  by_cases h : x+y ≤ 1
  · rw [cell_lower q p h]
    exact h3 _ _ _ (by linarith) hx.1 hy.1 (by ring) _ _ _ (norm_spin_val _ _)
      (norm_spin_val _ _) (norm_spin_val _ _)
  · rw [cell_upper q p h]
    exact h3 _ _ _ (by linarith) (by linarith [hy.2]) (by linarith [hx.2]) (by ring) _ _ _
      (norm_spin_val _ _) (norm_spin_val _ _) (norm_spin_val _ _)

theorem norm_cell_sub_corner_le (q : Spins R 3) (p : Site R R) {x y δ : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h0 : ‖diff q 0 p‖ ≤ δ)
    (h1 : ‖diff q 1 p‖ ≤ δ) (h2 : ‖diff q 0 (p+latticeStep 1)‖ ≤ δ) :
    ‖cell q p x y - q p‖ ≤ 4*δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have he : cell q p x y - q p = x • diff q 0 p + y • diff q 1 p +
      max (x+y-1) 0 • (diff q 0 (p+latticeStep 1) - diff q 0 p) := by
    rw [cell]; abel
  have hm : max (x+y-1) 0 ≤ 1 := max_le (by linarith [hx.2, hy.2]) zero_le_one
  have hm0 : 0 ≤ max (x+y-1) 0 := le_max_right _ _
  have hd : ‖diff q 0 (p+latticeStep 1) - diff q 0 p‖ ≤ 2*δ :=
    (norm_sub_le _ _).trans (by linarith)
  rw [he]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hy.1,
    Real.norm_of_nonneg hm0]
  have a1 := mul_le_mul hx.2 h0 (norm_nonneg _) zero_le_one
  have a2 := mul_le_mul hy.2 h1 (norm_nonneg _) zero_le_one
  have a3 := mul_le_mul hm hd (norm_nonneg _) zero_le_one
  linarith

theorem cell_right (q : Spins R 3) (p : Site R R) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    cell q (p+latticeStep 0) 0 y = cell q p 1 y := by
  have h1 : max (0+y-1) 0 = (0:ℝ) := max_eq_right (by linarith [hy.2])
  have h2 : max (1+y-1) 0 = y := by rw [add_sub_cancel_left]; exact max_eq_left hy.1
  have e1 : p+latticeStep 0+latticeStep 1 = p+latticeStep 1+latticeStep 0 :=
    add_right_comm _ _ _
  simp only [cell, h1, h2, diff, e1]
  module

theorem cell_top (q : Spins R 3) (p : Site R R) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    cell q (p+latticeStep 1) x 0 = cell q p x 1 := by
  have h1 : max (x+0-1) 0 = (0:ℝ) := max_eq_right (by linarith [hx.2])
  have h2 : max (x+1-1) 0 = x := by rw [add_sub_cancel_right]; exact max_eq_left hx.1
  simp only [cell, h1, h2, diff]
  module

variable [NeZero R]

theorem affineField_floor (h : ℝ) (o : Site R R) (q : Spins R 3) (z : E2) :
    affineField h o q z =
      cell q (node o ⌊z 0/h⌋ ⌊z 1/h⌋) (Int.fract (z 0/h)) (Int.fract (z 1/h)) := by
  have e0 : ((1, 0) : Site R R) = latticeStep 0 := by simp [latticeStep]
  have e1 : ((0, 1) : Site R R) = latticeStep 1 := by simp [latticeStep]
  have e2 : ((1, 1) : Site R R) = latticeStep 0 + latticeStep 1 := by simp [latticeStep]
  unfold affineField
  simp only [e0, e1, e2, Int.self_sub_floor, ← add_assoc (o + _)]
  split_ifs with hl
  · rw [cell_lower _ _ hl]; rfl
  · rw [cell_upper _ _ hl]; rfl

private theorem floor_fract_cases (m : ℤ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (⌊(m:ℝ)+x⌋ = m ∧ Int.fract ((m:ℝ)+x) = x) ∨
      (x = 1 ∧ ⌊(m:ℝ)+x⌋ = m+1 ∧ Int.fract ((m:ℝ)+x) = 0) := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Int.floor_eq_iff]; exact ⟨by linarith [hx.1], by linarith⟩
    · rw [Int.fract_intCast_add, Int.fract_eq_self]; exact ⟨hx.1, h⟩
  · refine Or.inr ⟨h, ?_, ?_⟩
    · rw [h, Int.floor_intCast_add, Int.floor_one]
    · rw [h, Int.fract_intCast_add, Int.fract_one]

/-- The cell formula holds on the closed cell. -/
theorem affineField_cell {h : ℝ} (o : Site R R) (q : Spins R 3) {z : E2} (m n : ℤ)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h0 : z 0/h = m+x)
    (h1 : z 1/h = n+y) : affineField h o q z = cell q (node o m n) x y := by
  rw [affineField_floor, h0, h1]
  have hfr : Int.fract ((n:ℝ)+y) ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have step1 : cell q (node o ⌊(m:ℝ)+x⌋ ⌊(n:ℝ)+y⌋) (Int.fract ((m:ℝ)+x))
      (Int.fract ((n:ℝ)+y)) =
      cell q (node o m ⌊(n:ℝ)+y⌋) x (Int.fract ((n:ℝ)+y)) := by
    rcases floor_fract_cases m hx with ⟨a, b⟩ | ⟨c, a, b⟩
    · rw [a, b]
    · rw [a, b, c, node_right, cell_right _ _ hfr]
  rw [step1]
  rcases floor_fract_cases n hy with ⟨a, b⟩ | ⟨c, a, b⟩
  · rw [a, b]
  · rw [a, b, c, node_top, cell_top _ _ hx]

theorem norm_affineField_le_one (h : ℝ) (o : Site R R) (q : Spins R 3) (z : E2) :
    ‖affineField h o q z‖ ≤ 1 := by
  rw [affineField_floor]
  exact norm_cell_le_one _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

omit [NeZero R] in
private theorem norm_cell_sub_left (q : Spins R 3) (p : Site R R) (x x' y : ℝ) :
    ‖cell q p x y - cell q p x' y‖ ≤ 6*|x-x'| := by
  have he : cell q p x y - cell q p x' y = (x-x') • diff q 0 p +
      (max (x+y-1) 0 - max (x'+y-1) 0) • (diff q 0 (p+latticeStep 1) - diff q 0 p) := by
    simp only [cell]; module
  have hm : |max (x+y-1) 0 - max (x'+y-1) 0| ≤ |x-x'| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring
  have hd : ‖diff q 0 (p+latticeStep 1) - diff q 0 p‖ ≤ 4 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_diff_le_two q 0 (p+latticeStep 1), norm_diff_le_two q 0 p])
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := mul_le_mul_of_nonneg_left (norm_diff_le_two q 0 p) (abs_nonneg (x-x'))
  have a2 := mul_le_mul hm hd (norm_nonneg _) (abs_nonneg _)
  linarith

omit [NeZero R] in
private theorem norm_cell_sub_right (q : Spins R 3) (p : Site R R) (x y y' : ℝ) :
    ‖cell q p x y - cell q p x y'‖ ≤ 6*|y-y'| := by
  have he : cell q p x y - cell q p x y' = (y-y') • diff q 1 p +
      (max (x+y-1) 0 - max (x+y'-1) 0) • (diff q 0 (p+latticeStep 1) - diff q 0 p) := by
    simp only [cell]; module
  have hm : |max (x+y-1) 0 - max (x+y'-1) 0| ≤ |y-y'| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring
  have hd : ‖diff q 0 (p+latticeStep 1) - diff q 0 p‖ ≤ 4 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_diff_le_two q 0 (p+latticeStep 1), norm_diff_le_two q 0 p])
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := mul_le_mul_of_nonneg_left (norm_diff_le_two q 1 p) (abs_nonneg (y-y'))
  have a2 := mul_le_mul hm hd (norm_nonneg _) (abs_nonneg _)
  linarith

theorem lipschitzWith_affineField {h : ℝ} (hh : 0 < h) (o : Site R R) (q : Spins R 3) :
    LipschitzWith (Real.toNNReal (12/h)) (affineField h o q) := by
  let F : ℝ → ℝ → Amb 3 := fun a b =>
    cell q (node o ⌊a⌋ ⌊b⌋) (Int.fract a) (Int.fract b)
  have hF : ∀ (a b : ℝ), affineField h o q (WithLp.toLp 2 ![h*a, h*b]) = F a b := by
    intro a b
    rw [affineField_floor]
    have e0 : (WithLp.toLp 2 ![h*a, h*b] : E2) 0 / h = a := by
      simp [mul_div_cancel_left₀ _ hh.ne']
    have e1 : (WithLp.toLp 2 ![h*a, h*b] : E2) 1 / h = b := by
      simp [mul_div_cancel_left₀ _ hh.ne']
    rw [e0, e1]
  have hfr : ∀ a : ℝ, Int.fract a ∈ Icc (0:ℝ) 1 := fun a =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have unit : ∀ (m : ℤ), ∀ a ∈ Icc (m:ℝ) (m+1), a - m ∈ Icc (0:ℝ) 1 := fun m a ha =>
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have left : ∀ b : ℝ, LipschitzWith 6 (fun a => F a b) := by
    intro b
    refine lipschitzWith_of_unit_intervals fun m => LipschitzOnWith.of_dist_le_mul ?_
    have he : ∀ a ∈ Icc (m:ℝ) (m+1),
        F a b = cell q (node o m ⌊b⌋) (a-m) (Int.fract b) := by
      intro a ha
      rw [← hF]
      refine affineField_cell o q m ⌊b⌋ (unit m a ha) (hfr b) ?_ ?_
      · simp [mul_div_cancel_left₀ _ hh.ne']
      · simp [mul_div_cancel_left₀ _ hh.ne']
    intro a ha a' ha'
    rw [he a ha, he a' ha', dist_eq_norm, Real.dist_eq]
    refine (norm_cell_sub_left _ _ _ _ _).trans_eq ?_
    norm_num
  have right : ∀ a : ℝ, LipschitzWith 6 (fun b => F a b) := by
    intro a
    refine lipschitzWith_of_unit_intervals fun n => LipschitzOnWith.of_dist_le_mul ?_
    have he : ∀ b ∈ Icc (n:ℝ) (n+1),
        F a b = cell q (node o ⌊a⌋ n) (Int.fract a) (b-n) := by
      intro b hb
      rw [← hF]
      refine affineField_cell o q ⌊a⌋ n (hfr a) (unit n b hb) ?_ ?_
      · simp [mul_div_cancel_left₀ _ hh.ne']
      · simp [mul_div_cancel_left₀ _ hh.ne']
    intro b hb b' hb'
    rw [he b hb, he b' hb', dist_eq_norm, Real.dist_eq]
    refine (norm_cell_sub_right _ _ _ _ _).trans_eq ?_
    norm_num
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have hz : ∀ w : E2, affineField h o q w = F (w 0/h) (w 1/h) := fun w =>
    affineField_floor h o q w
  have hc : ∀ i : Fin 2, dist (z i/h) (z' i/h) ≤ dist z z'/h := by
    intro i
    rw [Real.dist_eq, div_sub_div_same, abs_div, abs_of_pos hh, dist_eq_norm]
    gcongr
    exact PiLp.norm_apply_le (z-z') i
  have a1 := (left (z 1/h)).dist_le_mul (z 0/h) (z' 0/h)
  have a2 := (right (z' 0/h)).dist_le_mul (z 1/h) (z' 1/h)
  have a3 := dist_triangle (F (z 0/h) (z 1/h)) (F (z' 0/h) (z 1/h)) (F (z' 0/h) (z' 1/h))
  have c0 := hc 0
  have c1 := hc 1
  rw [hz, hz, Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  rw [show ((6 : NNReal) : ℝ) = 6 by norm_num] at a1 a2
  linarith

/-- Off the grid lines and the diagonals of spacing h. -/
def Generic (h : ℝ) (z : E2) : Prop :=
  ∀ k : ℤ, z 0 ≠ h*k ∧ z 1 ≠ h*k ∧ z 0 + z 1 ≠ h*k

private theorem volume_level (f : E2 →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    volume {z : E2 | f z = c} = 0 := by
  obtain ⟨z₀, hz₀⟩ := LinearMap.surjective hf c
  have he : {z : E2 | f z = c} = (fun z => -z₀ + z) ⁻¹' (LinearMap.ker f : Set E2) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg, hz₀]
    constructor <;> intro <;> linarith
  rw [he, measure_preimage_add]
  exact Measure.addHaar_submodule _ _ (mt LinearMap.ker_eq_top.mp hf)

theorem ae_generic (h : ℝ) : ∀ᵐ z : E2, Generic h z := by
  refine ae_all_iff.mpr fun k => ?_
  have level : ∀ f : E2 →ₗ[ℝ] ℝ, ∀ v : E2, f v ≠ 0 → ∀ᵐ z : E2, f z ≠ h*k := by
    intro f v hv
    have hf : f ≠ 0 := fun h0 => hv (by simp [h0])
    rw [ae_iff]
    simpa using volume_level f hf (h*k)
  let f : Fin 2 → E2 →ₗ[ℝ] ℝ := fun i => EuclideanSpace.projₗ (𝕜 := ℝ) i
  have h0 := level (f 0) (EuclideanSpace.single 0 1)
    (by change (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 0 ≠ 0; simp)
  have h1 := level (f 1) (EuclideanSpace.single 1 1)
    (by change (EuclideanSpace.single (1 : Fin 2) (1:ℝ)) 1 ≠ 0; simp)
  have h2 := level (f 0 + f 1) (EuclideanSpace.single 0 1) (by
    change (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 0 +
      (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 1 ≠ 0
    simp)
  filter_upwards [h0, h1, h2] with z a b c
  exact ⟨a, b, c⟩

/-- At a generic point the derivative is a bond difference over the spacing. -/
theorem fderiv_affineField_generic {h : ℝ} (hh : 0 < h) (o : Site R R) (q : Spins R 3)
    {z : E2} (hz : Generic h z) (a : Fin 2) :
    ∃ i j : ℤ, (i = ⌊z 0/h⌋ ∨ i = ⌊z 0/h⌋+1) ∧ (j = ⌊z 1/h⌋ ∨ j = ⌊z 1/h⌋+1) ∧
      fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
        h⁻¹ • diff q a (node o i j) := by
  set m := ⌊z 0/h⌋ with hm
  set n := ⌊z 1/h⌋ with hn
  have strict : ∀ i : Fin 2, (∀ k : ℤ, z i ≠ h*k) → (⌊z i/h⌋ : ℝ) < z i/h := by
    intro i hi
    refine lt_of_le_of_ne (Int.floor_le _) fun he => hi ⌊z i/h⌋ ?_
    rw [he, mul_div_cancel₀ _ hh.ne']
  have s0 : (m:ℝ) < z 0/h := strict 0 fun k => (hz k).1
  have s1 : (n:ℝ) < z 1/h := strict 1 fun k => (hz k).2.1
  have t0 : z 0/h < m+1 := Int.lt_floor_add_one _
  have t1 : z 1/h < n+1 := Int.lt_floor_add_one _
  have sd : z 0/h - m + (z 1/h - n) ≠ 1 := by
    intro he
    refine (hz (m+n+1)).2.2 ?_
    have : z 0/h + z 1/h = ((m+n+1 : ℤ) : ℝ) := by push_cast; linarith
    rw [← this, ← add_div, mul_div_cancel₀ _ hh.ne']
  have c0 : Continuous fun w : E2 => w 0/h := (PiLp.continuous_apply 2 _ 0).div_const _
  have c1 : Continuous fun w : E2 => w 1/h := (PiLp.continuous_apply 2 _ 1).div_const _
  have box : ∀ᶠ w in nhds z, w 0/h ∈ Ioo (m:ℝ) (m+1) ∧ w 1/h ∈ Ioo (n:ℝ) (n+1) :=
    Filter.inter_mem (c0.continuousAt.preimage_mem_nhds (Ioo_mem_nhds s0 t0))
      (c1.continuousAt.preimage_mem_nhds (Ioo_mem_nhds s1 t1))
  have inside : ∀ w : E2, w 0/h ∈ Ioo (m:ℝ) (m+1) → w 1/h ∈ Ioo (n:ℝ) (n+1) →
      affineField h o q w = cell q (node o m n) (w 0/h-m) (w 1/h-n) := by
    intro w a b
    exact affineField_cell o q m n ⟨by linarith [a.1], by linarith [a.2]⟩
      ⟨by linarith [b.1], by linarith [b.2]⟩ (by ring) (by ring)
  have finish : ∀ (c G0 G1 : Amb 3),
      (∀ᶠ w in nhds z, affineField h o q w = c + (w 0/h) • G0 + (w 1/h) • G1) →
      fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
        h⁻¹ • (![G0, G1] a) := by
    intro c G0 G1 he
    have d : ∀ i : Fin 2, HasFDerivAt (fun w : E2 => w i/h)
        (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
      intro i
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).const_mul h⁻¹
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have D := (((d 0).smul_const G0).const_add c).add ((d 1).smul_const G1)
    have D' := D.congr_of_eventuallyEq he
    rw [D'.fderiv]
    fin_cases a <;> simp
  rcases lt_or_gt_of_ne sd with low | up
  · refine ⟨m, n, Or.inl rfl, Or.inl rfl, ?_⟩
    have ev : ∀ᶠ w in nhds z, w 0/h - m + (w 1/h - n) < 1 :=
      (isOpen_lt ((c0.sub continuous_const).add (c1.sub continuous_const))
        continuous_const).mem_nhds low
    rw [finish ((q (node o m n) : Amb 3) - (m:ℝ) • diff q 0 (node o m n) -
      (n:ℝ) • diff q 1 (node o m n)) (diff q 0 (node o m n)) (diff q 1 (node o m n)) ?_]
    · fin_cases a <;> rfl
    filter_upwards [box, ev] with w hw hl
    rw [inside w hw.1 hw.2, cell, max_eq_right (by linarith)]
    module
  · have ev : ∀ᶠ w in nhds z, 1 < w 0/h - m + (w 1/h - n) :=
      (isOpen_lt continuous_const
        ((c0.sub continuous_const).add (c1.sub continuous_const))).mem_nhds up
    set p := node o m n with hp
    set G0 := diff q 0 (p+latticeStep 1) with hG0
    set G1 := diff q 1 (p+latticeStep 0) with hG1
    have key : ∀ᶠ w in nhds z, affineField h o q w =
        ((q p : Amb 3) - (m:ℝ) • diff q 0 p - (n:ℝ) • diff q 1 p -
          ((m:ℝ)+n+1) • (G0 - diff q 0 p)) + (w 0/h) • G0 + (w 1/h) • G1 := by
      have mix : G1 = diff q 1 p + (G0 - diff q 0 p) := by
        rw [hG0, hG1]
        simp only [diff]
        rw [add_right_comm p (latticeStep 1)]
        abel
      filter_upwards [box, ev] with w hw hl
      rw [inside w hw.1 hw.2, cell, max_eq_left (by linarith), mix, ← hG0]
      module
    have D := finish _ G0 G1 key
    fin_cases a
    · exact ⟨m, n+1, Or.inl rfl, Or.inr rfl, by rw [node_top]; exact D⟩
    · exact ⟨m+1, n, Or.inr rfl, Or.inl rfl, by rw [node_right]; exact D⟩

end

end SigmaModel.DelSampleMollification
