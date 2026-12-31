module

public import SigmaModel.Proofs.Obs.Window.Decay
public import SigmaModel.Proofs.Obs.Window.Budget

/-!
# Uniform covariance window bounds
`WindowBounds`, paper L1164–L1168 and L1179–L1193.
-/

public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel
namespace ObsWindow

variable {V : Type} [DecidableEq V] {A d : V → V → ℝ} {E : Finset V}
variable {cs Cs a₀ K r v b M : ℝ}

private noncomputable def columns (A d : V → V → ℝ) (E : Finset V) (r v : ℝ) :
    Matrix E E ℝ := Matrix.of fun y x => windowInv A d E r v y x

private theorem cov_symmetrize :
    covMatrix A d E r v =
      (2 : ℝ)⁻¹ • (columns A d E r v + (columns A d E r v)ᵀ) := by
  ext i j
  simp only [covMatrix, columns, windowCov, of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, transpose_apply]
  ring

private theorem columns_entry (hv : 0 ≤ v) (hM : 0 < M)
    (h : ∀ S : Finset V, ∀ x y : S,
      |(precision A S v)⁻¹ x y| ≤ M / (1 + v) * Real.exp (-b * d x y)) :
    ∀ y x, |windowInv A d E r v y x| ≤ M / (1 + v) * Real.exp (-b * d y x) := by
  intro y x
  by_cases hm : y ∈ window d E r x ∧ x ∈ window d E r x
  · rw [windowInv_apply hm.1 hm.2]
    exact h _ ⟨y, hm.1⟩ ⟨x, hm.2⟩
  · rw [windowInv_zero hm, abs_zero]
    positivity

private theorem column_equation (hd : IsSiteDist d K) (hr : 0 ≤ r)
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) (hv : 0 ≤ v)
    (y x : E) (hy : (y : V) ∈ window d E r x) :
    (precision A E v * columns A d E r v - 1) y x = 0 := by
  classical
  let W := window d E r x
  have hx : (x : V) ∈ W := window_self hd hr x.property
  have hW : W ⊆ E := Finset.filter_subset _ _
  let f (z : V) := (A y z + if (y : V) = z then v else 0) * windowInv A d E r v z x
  have hsum : ∑ z ∈ W, f z = ∑ z ∈ E, f z :=
    Finset.sum_subset hW fun z _ hz => by
      dsimp [f]
      rw [windowInv_zero (fun h => hz h.1), mul_zero]
  have he : (precision A W v * (precision A W v)⁻¹) ⟨y, hy⟩ ⟨x, hx⟩ =
      (1 : Matrix W W ℝ) ⟨y, hy⟩ ⟨x, hx⟩ :=
    congrFun (congrFun (Matrix.mul_nonsing_inv _
      (isUnit_iff_isUnit_det _ |>.mp (precision_posDef hA hcs W v hv).isUnit)) ⟨y, hy⟩) ⟨x, hx⟩
  have hsum' : (precision A W v * (precision A W v)⁻¹) ⟨y, hy⟩ ⟨x, hx⟩ =
      ∑ z ∈ W, f z := by
    rw [← sum_sites]
    simp only [Matrix.mul_apply, precision_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [show f z = _ from
      congrArg (fun t => (A y z + if (y : V) = z then v else 0) * t)
        (windowInv_apply z.property hx)]
  simp only [hsum', hsum, Matrix.one_apply, Subtype.ext_iff] at he
  simp only [Matrix.sub_apply, Matrix.mul_apply, precision_apply, columns, of_apply,
    Matrix.one_apply, Subtype.ext_iff]
  rw [sum_sites E f, he, sub_self]

private theorem column_defect_entry (hd : IsSiteDist d K) (hr : 0 ≤ r)
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hba : b ≤ a₀) (hM : 0 < M)
    (hP : ∀ y x, |windowInv A d E r v y x| ≤ M / (1 + v) * Real.exp (-b * d y x))
    (y x : E) :
    |(precision A E v * columns A d E r v - 1) y x| ≤
      (Cs * (M / (1 + v))) * Real.exp (-b * d y x) *
        (if d y x ≤ r then 0 else 1) := by
  classical
  by_cases hy : d y x ≤ r
  · rw [column_equation hd hr hA hcs hv y x (Finset.mem_filter.mpr ⟨y.property, hy⟩)]
    simp [hy]
  · have hy' : (y : V) ∉ window d E r x := fun h => hy (Finset.mem_filter.mp h).2
    have hyx : y ≠ x := by
      rintro rfl
      exact hy ((hd.self y).trans_le hr)
    have hpy : windowInv A d E r v y x = 0 := windowInv_zero (fun h => hy' h.1)
    simp only [Matrix.sub_apply, Matrix.mul_apply, precision_apply, columns, of_apply,
      Matrix.one_apply, hyx, ite_false, sub_zero, hy, mul_one]
    have he (z : E) : (A y z + if (y : V) = z then v else 0) * windowInv A d E r v z x =
        A y z * windowInv A d E r v z x := by
      by_cases he : (y : V) = z
      · have hz : z = y := (Subtype.ext he).symm
        subst z
        simp only [hpy, mul_zero]
      · simp [he]
    simp only [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z : E, (Real.exp (a₀ * d y z) * |A y z|) *
          (M / (1 + v) * Real.exp (-b * d y x)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hP z x) (abs_nonneg _)).trans ?_
        have he' : -b * d z x ≤ a₀ * d y z + -b * d y x := by
          nlinarith [mul_le_mul_of_nonneg_left (hd.triangle y z x) hb,
            mul_le_mul_of_nonneg_right hba (hd.nonneg y z)]
        calc
          _ = |A y z| * (M / (1 + v)) * Real.exp (-b * d z x) := by ring
          _ ≤ |A y z| * (M / (1 + v)) * Real.exp (a₀ * d y z + -b * d y x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by positivity)
          _ = _ := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_assoc Cs]
        have hrow := restrict_row hA.bound E y
        rw [← sum_sites E (fun z => Real.exp (a₀ * d y z) * |A y z|)] at hrow
        exact mul_le_mul_of_nonneg_right hrow (by positivity)

omit [DecidableEq V] in
private theorem budget_of_exp (hd : IsSiteDist d K) {a H m : ℝ} (hm : 0 ≤ m)
    (hH : ∀ x : V, ∑ y ∈ E, Real.exp (-a * d y x) ≤ H) (X : Matrix E E ℝ)
    (hX : ∀ i j : E, |X i j| ≤ m * Real.exp (-(3 * a) * d i j)) :
    MatrixBudget (fun i j : E => d i j) (2 * a) X (m * H) := by
  have hb (Y : Matrix E E ℝ)
      (hY : ∀ i j : E, |Y i j| ≤ m * Real.exp (-(3 * a) * d i j)) :
      RowBudget (fun i j : E => d i j) (2 * a) Y (m * H) := by
    intro i
    calc
      _ ≤ ∑ j : E, m * Real.exp (-a * d j i) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_left (hY i j) (Real.exp_pos _).le).trans_eq ?_
        change Real.exp (2 * a * d i j) * (m * Real.exp (-(3 * a) * d i j)) = _
        rw [mul_left_comm, ← Real.exp_add, hd.symm i j]
        congr 2
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, sum_sites E (fun j => Real.exp (-a * d j i))]
        exact mul_le_mul_of_nonneg_left (hH i) hm
  exact ⟨hb X hX, hb Xᵀ (fun i j => by simpa only [transpose_apply, hd.symm j i] using hX j i)⟩

private theorem precision_budget (hd : IsSiteDist d K)
    (hA : IsWindowPrecision A d cs Cs a₀ r) {a : ℝ} (ha : a ≤ a₀) (hv : 0 ≤ v) :
    MatrixBudget (fun i j : E => d i j) a (precision A E v) (Cs + v) := by
  let B : Matrix E E ℝ := Matrix.of fun i j : E => A i j
  have hB : RowBudget (fun i j : E => d i j) a B Cs := by
    intro i
    calc
      _ ≤ ∑ j : E, Real.exp (a₀ * d i j) * |A i j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ha (hd.nonneg i j))) (abs_nonneg (A i j))
      _ ≤ _ := by
        rw [sum_sites E (fun j => Real.exp (a₀ * d i j) * |A i j|)]
        exact restrict_row hA.bound E i
  have ht : Bᵀ = B := by ext i j; exact hA.symm j i
  have hs : MatrixBudget (fun i j : E => d i j) a B Cs := ⟨hB, by rwa [ht]⟩
  have hh := hs.add ((matrix_one_budget (fun i j : E => d i j) a
    (fun i => hd.self i)).smul v)
  change MatrixBudget _ _ (B + v • (1 : Matrix E E ℝ)) _
  simpa only [abs_of_nonneg hv, mul_one] using hh

private theorem compare_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B P : Matrix ι ι ℝ) (hB : IsUnit B.det) (ht : (B⁻¹)ᵀ = B⁻¹) :
    let F := B⁻¹ * (B * P - 1)
    (2 : ℝ)⁻¹ • (P + Pᵀ) - B⁻¹ = (2 : ℝ)⁻¹ • (F + Fᵀ) := by
  dsimp
  rw [mul_sub, Matrix.nonsing_inv_mul_cancel_left B P hB, mul_one, transpose_sub, ht]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

private theorem finite_window_budgets (hd : IsSiteDist d K) (hr : 0 ≤ r)
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) (hCs : 0 < Cs) (hv : 0 ≤ v)
    {a H : ℝ} (ha : 0 < a) (haa : 4 * a ≤ a₀) (hH₀ : 0 < H) (hM : 0 < M)
    (hH : ∀ x : V, ∑ y ∈ E, Real.exp (-a * d y x) ≤ H)
    (hR : ∀ S : Finset V, ∀ x y : S,
      |(precision A S v)⁻¹ x y| ≤ M / (1 + v) * Real.exp (-(4 * a) * d x y)) :
    let L := M * H
    let J := Cs * L ^ 2
    let D := fun i j : E => d i j
    MatrixBudget D (2 * a) (covMatrix A d E r v) (L / (1 + v)) ∧
    MatrixBudget D (2 * a) (covMatrix A d E r v - (precision A E v)⁻¹)
      (J * Real.exp (-a * r) / (1 + v) ^ 2) ∧
    MatrixBudget D (2 * a) (defectMatrix A d E r v)
      ((Cs + 1) * J * Real.exp (-a * r) / (1 + v)) := by
  let D := fun i j : E => d i j
  let P := columns A d E r v
  let B := precision A E v
  let L := M * H
  let J := Cs * L ^ 2
  let T := B * P - 1
  have hP := columns_entry (E := E) (r := r) hv hM hR
  have hg (x y : E) : Real.exp (-(4 * a) * d x y) ≤ Real.exp (-(3 * a) * d x y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (hd.nonneg x y)])
  have hbR : MatrixBudget D (2 * a) B⁻¹ (L / (1 + v)) := by
    convert budget_of_exp hd (by positivity : 0 ≤ M / (1 + v)) hH B⁻¹
      (fun i j => (hR E i j).trans (mul_le_mul_of_nonneg_left (hg i j) (by positivity))) using 1
    dsimp [L]
    ring
  have hbP : MatrixBudget D (2 * a) P (L / (1 + v)) := by
    convert budget_of_exp hd (by positivity : 0 ≤ M / (1 + v)) hH P
      (fun i j => (hP i j).trans (mul_le_mul_of_nonneg_left (hg i j) (by positivity))) using 1
    dsimp [L]
    ring
  have hT : MatrixBudget D (2 * a) T (Cs * L * Real.exp (-a * r) / (1 + v)) := by
    have ht (i j : E) : |T i j| ≤
        (Cs * (M / (1 + v)) * Real.exp (-a * r)) * Real.exp (-(3 * a) * d i j) := by
      refine (column_defect_entry hd hr hA hcs hv (by positivity) haa hM hP i j).trans ?_
      by_cases hij : d i j ≤ r
      · simp only [hij, ite_true, mul_zero]
        positivity
      · simp only [hij, ite_false, mul_one]
        rw [mul_assoc (Cs * (M / (1 + v))), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hij) ha.le])) (by positivity)
    convert budget_of_exp hd (by positivity) hH T ht using 1
    dsimp [L]
    ring
  have hF := hbR.mul hT (by positivity) (by positivity) (by positivity)
    (fun i j k => hd.triangle i j k)
  have hsym : (B⁻¹)ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, precision_transpose hA]
  have hC : MatrixBudget D (2 * a) (covMatrix A d E r v - B⁻¹)
      (J * Real.exp (-a * r) / (1 + v) ^ 2) := by
    rw [cov_symmetrize, compare_resolvent B P
      ((isUnit_iff_isUnit_det _).mp (precision_posDef hA hcs E v hv).isUnit) hsym]
    convert hF.symmetrize using 1
    dsimp [J]
    have hv' : 1 + v ≠ 0 := by positivity
    field_simp [hv']
  refine ⟨?_, hC, ?_⟩
  · rw [cov_symmetrize]
    exact hbP.symmetrize
  have he : defectMatrix A d E r v = B * (covMatrix A d E r v - B⁻¹) := by
    rw [defectMatrix_eq, mul_sub, Matrix.mul_nonsing_inv B
      ((isUnit_iff_isUnit_det _).mp (precision_posDef hA hcs E v hv).isUnit)]
  rw [he]
  have hprod := (precision_budget (E := E) hd hA (by linarith : 2 * a ≤ a₀) hv).mul
    hC (by positivity) (by positivity) (by positivity) (fun i j k => hd.triangle i j k)
  refine hprod.mono ?_
  have hv' : 0 < 1 + v := by positivity
  have hh : Cs + v ≤ (Cs + 1) * (1 + v) := by nlinarith [mul_nonneg hCs.le hv]
  calc
    _ ≤ ((Cs + 1) * (1 + v)) * (J * Real.exp (-a * r) / (1 + v) ^ 2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (Cs + 1) * J * Real.exp (-a * r) / (1 + v) := by
      field_simp [hv'.ne']

private theorem inverse_quad_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B.PosDef) (ht : Bᵀ = B) {p : ℝ} (hp : 0 < p)
    (hupper : ∀ f, f ⬝ᵥ (B *ᵥ f) ≤ p * ∑ i, f i ^ 2) (f : ι → ℝ) :
    p⁻¹ * ∑ i, f i ^ 2 ≤ f ⬝ᵥ (B⁻¹ *ᵥ f) := by
  let u := B⁻¹ *ᵥ f
  let t := p⁻¹
  have hu : B *ᵥ u = f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      ((isUnit_iff_isUnit_det _).mp hB.isUnit), Matrix.one_mulVec]
  have hc : u ⬝ᵥ (B *ᵥ f) = f ⬝ᵥ f := by
    rw [dotProduct_mulVec, ← ht, vecMul_transpose, hu]
  have hdot : f ⬝ᵥ f = ∑ i, f i ^ 2 := by simp [dotProduct, pow_two]
  have h := hB.posSemidef.dotProduct_mulVec_nonneg (u - t • f)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, sub_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, hc, hdot] at h
  have h' := mul_le_mul_of_nonneg_left (hupper f) (sq_nonneg t)
  have hp' : t * p = 1 := inv_mul_cancel₀ hp.ne'
  rw [show t ^ 2 * (p * ∑ i, f i ^ 2) = t * ∑ i, f i ^ 2 by
    calc
      _ = (t * p) * (t * ∑ i, f i ^ 2) := by ring
      _ = _ := by rw [hp', one_mul]] at h'
  change t * ∑ i, f i ^ 2 ≤ f ⬝ᵥ u
  rw [dotProduct_comm f u]
  nlinarith only [h, h']

private theorem to_kernel_budget (hd : IsSiteDist d K) {a p : ℝ} (hp : 0 ≤ p)
    (X : V → V → ℝ) (hs : ∀ i j, ¬ (i ∈ E ∧ j ∈ E) → X i j = 0)
    (hX : MatrixBudget (fun i j : E => d i j) a (Matrix.of fun i j : E => X i j) p) :
    Bg.KernelBound d a X p p := by
  classical
  have hrow (F : V → V → ℝ) (hF : ∀ i j, ¬ (i ∈ E ∧ j ∈ E) → F i j = 0)
      (hb : RowBudget (fun i j : E => d i j) a (Matrix.of fun i j : E => F i j) p) (i : V) :
      Summable (fun j => Real.exp (a * d i j) * ‖F i j‖) ∧
        (∑' j, Real.exp (a * d i j) * ‖F i j‖) ≤ p := by
    have hz : ∀ j ∉ E, Real.exp (a * d i j) * ‖F i j‖ = 0 := fun j hj => by
      simp [hF i j fun h => hj h.2]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    by_cases hi : i ∈ E
    · simpa only [Matrix.of_apply, sum_sites E (fun j => Real.exp (a * d i j) * |F i j|),
        Real.norm_eq_abs] using hb ⟨i, hi⟩
    · simpa [hF i _ fun h => hi h.1] using hp
  refine ⟨hrow X hs hX.1, fun i => ?_⟩
  have h := hrow (fun i j => X j i) (fun i j hn => hs j i fun h => hn ⟨h.2, h.1⟩) hX.2 i
  simpa only [hd.symm i] using h

private theorem cov_support (i j : V) (h : ¬ (i ∈ E ∧ j ∈ E)) :
    windowCov A d E r v i j = 0 := by
  classical
  have hzero (i j : V) (h : ¬ (i ∈ E ∧ j ∈ E)) : windowInv A d E r v i j = 0 :=
    windowInv_zero fun hm => h ⟨(Finset.mem_filter.mp hm.1).1, (Finset.mem_filter.mp hm.2).1⟩
  rw [windowCov, hzero i j h, hzero j i (fun hn => h ⟨hn.2, hn.1⟩), zero_add, zero_div]

omit [DecidableEq V] in
private theorem quad_sites (X : V → V → ℝ) (f : V → ℝ) :
    (fun i : E => f i) ⬝ᵥ ((Matrix.of fun i j : E => X i j) *ᵥ (fun i : E => f i)) =
      ∑ i ∈ E, ∑ j ∈ E, f i * X i j * f j := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ i : E, ∑ j ∈ E, f i * (X i j * f j) :=
      Finset.sum_congr rfl fun i _ => sum_sites E (fun j => f i * (X i j * f j))
    _ = _ := sum_sites E (fun i => ∑ j ∈ E, f i * (X i j * f j))

omit [DecidableEq V] in
theorem exp_radius (a m ε : ℝ) (ha : 0 < a) (hm : 0 < m) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r ≥ R, m * Real.exp (-a * r) ≤ ε := by
  let R := max 0 (Real.log (m / ε) / a)
  refine ⟨R, le_max_left _ _, fun r hr => ?_⟩
  have hh : Real.log (m / ε) ≤ a * r := by
    have h := (div_le_iff₀ ha).mp ((le_max_right 0 (Real.log (m / ε) / a)).trans hr)
    rwa [mul_comm] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (div_pos hm hε), div_le_iff₀ hε, mul_comm] at he
  exact he

end ObsWindow

open ObsWindow in
theorem WindowBounds.proof : WindowBounds.Stmt := by
  intro cs Cs a₀ K hcs hCs ha₀ hK
  obtain ⟨b, M, hb, hba, hM, hR⟩ := principal_decay cs Cs a₀ hcs hCs ha₀
  let a := b / 4
  have ha : 0 < a := by positivity
  have haa : 4 * a ≤ a₀ := by dsimp [a]; linarith
  obtain ⟨H, hH, hball⟩ := exponential_ball_budget K a hK ha
  let L := M * H
  let J := Cs * L ^ 2
  let c := min a (Cs⁻¹ / 2)
  let C₁ := max L ((Cs + 1) * J)
  have hL : 0 < L := mul_pos hM hH
  have hJ : 0 < J := by dsimp [J]; positivity
  have hc : 0 < c := lt_min ha (by positivity)
  have hC : 0 < C₁ := hL.trans_le (le_max_left _ _)
  obtain ⟨R, hR₀, hsmall⟩ := exp_radius a J (Cs⁻¹ / 2) ha hJ (by positivity)
  refine ⟨a, c, C₁, R, ha, hc, hC, ?_⟩
  intro W _ A d r hd hr hA E
  have hr₀ := hR₀.trans hr
  let D := fun i j : E => d i j
  have hbudget (v : ℝ) (hv : 0 ≤ v) := finite_window_budgets (E := E) hd hr₀ hA
    hcs hCs hv ha haa hH hM (hball W d hd E)
    (fun S x y => by
      simpa only [show 4 * a = b by dsimp [a]; ring] using hR W A d r K hA hd S v hv x y)
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨hCov, _, hU⟩ := hbudget v hv
    have hden : 0 ≤ 1 + v := by positivity
    have hcov := hCov.mono (div_le_div_of_nonneg_right (le_max_left L ((Cs + 1) * J)) hden)
    have hdef : MatrixBudget D (2 * a) (defectMatrix A d E r v)
        (C₁ * Real.exp (-c * r) / (1 + v)) := hU.mono (div_le_div_of_nonneg_right
      (mul_le_mul (le_max_right L ((Cs + 1) * J))
        (Real.exp_le_exp.mpr (by
          have hca : c ≤ a := min_le_left _ _
          nlinarith [mul_le_mul_of_nonneg_right hca hr₀]))
        (Real.exp_pos _).le hC.le) hden)
    exact ⟨to_kernel_budget hd (by positivity) _ cov_support hcov,
      to_kernel_budget (E := E) hd (by positivity) _
        (fun i j h => by simp [windowDefect, h]) hdef⟩
  · intro f
    obtain ⟨hCov, hclose, _⟩ := hbudget 0 le_rfl
    let B := precision A E 0
    let F := fun i : E => f i
    have hn : 0 ≤ ∑ i : E, F i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hB := precision_budget (E := E) hd hA (a := 2 * a) (by linarith)
      (show (0 : ℝ) ≤ 0 from le_rfl)
    have hlow := inverse_quad_lower B (precision_posDef hA hcs E 0 le_rfl)
      (precision_transpose hA E 0) hCs (fun g => (le_abs_self _).trans
        (by simpa only [add_zero] using
          (abs_quad_le hB (by positivity) (fun i j => hd.nonneg i j) g))) F
    have hdiff := abs_quad_le hclose (by positivity) (fun i j => hd.nonneg i j) F
    have hdiff' : -(Cs⁻¹ / 2 * ∑ i : E, F i ^ 2) ≤
        F ⬝ᵥ ((covMatrix A d E r 0 - B⁻¹) *ᵥ F) := by
      refine (neg_le_neg (mul_le_mul_of_nonneg_right (hsmall r hr) hn)).trans ?_
      exact (neg_le_neg (by simpa using hdiff)).trans (neg_abs_le _)
    let Q := F ⬝ᵥ (covMatrix A d E r 0 *ᵥ F)
    have hform : Q = ∑ i ∈ E, ∑ j ∈ E, f i * windowCov A d E r 0 i j * f j :=
      quad_sites _ f
    have hnorm : ∑ i : E, F i ^ 2 = ∑ i ∈ E, f i ^ 2 := sum_sites E (fun i => f i ^ 2)
    have hc' := mul_le_mul_of_nonneg_right (min_le_right a (Cs⁻¹ / 2)) hn
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff'
    change _ ≤ Q - _ at hdiff'
    refine ⟨?_, ?_⟩
    · rw [← hform, ← hnorm]
      linarith only [hlow, hdiff', hc']
    · rw [← hform, ← hnorm]
      refine (le_abs_self _).trans ?_
      have hq := abs_quad_le hCov (by positivity) (fun i j => hd.nonneg i j) F
      exact (by simpa using hq : |Q| ≤ L * ∑ i : E, F i ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

end SigmaModel
