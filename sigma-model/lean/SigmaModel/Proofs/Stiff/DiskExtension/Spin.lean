module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Stiff.DiskExtension.Radial

/-!
# Spins in a centre frame, and the two explicit energies (P2:L2772–2796)

The spin `√(1-|u|²) S + E u` at every site, the chain rule through it for site directions,
and the derivatives of a site quadratic form and of the block observation cost.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact Finset Filter
open scoped Topology RealInnerProductSpace

variable {X : Type*} {n d : ℕ}

/-- Unit centres with orthonormal tangent frames. -/
structure CentreFrame (X : Type*) (n d : ℕ) where
  S : X → Amb n
  e : X → Amb d →L[ℝ] Amb n
  unit : ∀ x, ‖S x‖ = 1
  norm_e : ∀ x a, ‖e x a‖ = ‖a‖
  orth : ∀ x a, ⟪S x, e x a⟫ = 0

namespace CentreFrame

variable (T : CentreFrame X n d)

/-- The spins with tangent coordinates `u`. -/
@[expose] noncomputable def spin (u : X → Amb d) (x : X) : Amb n :=
  root (u x) • T.S x + T.e x (u x)

/-- The first variation of one spin. -/
@[expose] noncomputable def lin (u : X → Amb d) (x : X) (a : Amb d) : Amb n :=
  fderiv ℝ root (u x) a • T.S x + T.e x a

/-- The second variation of one spin. -/
@[expose] noncomputable def curv (u : X → Amb d) (x : X) (a b : Amb d) : Amb n :=
  hess root (u x) a b • T.S x

theorem norm_spin {u : X → Amb d} {x : X} (h : ‖u x‖ < 1) : ‖T.spin u x‖ = 1 := by
  have h1 : ‖T.spin u x‖ ^ 2 = 1 := by
    rw [spin, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root_sq h,
      real_inner_smul_left, T.orth, T.unit, T.norm_e]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

theorem norm_spin_sub {u : X → Amb d} {x : X} (h : ‖u x‖ < 1) :
    ‖T.spin u x - T.S x‖ ≤ 2 * ‖u x‖ := by
  have h1 : T.spin u x - T.S x = (root (u x) - 1) • T.S x + T.e x (u x) := by
    rw [spin, sub_smul, one_smul]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, T.unit, T.norm_e, mul_one, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [root_le_one (u x)])]
  have h2 := one_sub_root_le h
  have h3 : ‖u x‖ ^ 2 ≤ ‖u x‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) h.le
  linarith

theorem lin_sub {u : X → Amb d} {x : X} (h : ‖u x‖ ≤ 1 / 2) {a : Amb d} (ha : ‖a‖ ≤ 1) :
    ‖T.lin u x a - T.e x a‖ ≤ 2 * ‖u x‖ := by
  rw [lin, add_sub_cancel_right, norm_smul, T.unit, mul_one, Real.norm_eq_abs]
  exact abs_fderiv_root_le h ha

theorem norm_lin_le {u : X → Amb d} {x : X} (h : ‖u x‖ ≤ 1 / 2) {a : Amb d} (ha : ‖a‖ ≤ 1) :
    ‖T.lin u x a‖ ≤ 2 := by
  have h1 := T.lin_sub h ha
  have h2 := norm_le_norm_add_norm_sub' (T.lin u x a) (T.e x a)
  rw [T.norm_e] at h2
  linarith

theorem norm_curv_le {u : X → Amb d} {x : X} (h : ‖u x‖ ≤ 1 / 2) {a b : Amb d} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖T.curv u x a b‖ ≤ 4 := by
  rw [curv, norm_smul, T.unit, mul_one, Real.norm_eq_abs]
  exact abs_hess_root_le h ha hb

theorem lin_zero (x : X) (a : Amb d) : T.lin 0 x a = T.e x a := by
  have h : fderiv ℝ (root (H := Amb d)) 0 a = 0 := by
    rw [fderiv_root (by simp), inner_zero_left, neg_zero, zero_div]
  rw [lin, Pi.zero_apply, h, zero_smul, zero_add]

theorem spin_zero : T.spin 0 = T.S := by
  funext x
  simp [spin, root_zero]

private theorem contDiffAt_site (x : X) {w : Amb d} (hw : ‖w‖ < 1) {m : ℕ∞} :
    ContDiffAt ℝ m (fun v => root v • T.S x + T.e x v) w :=
  ((contDiffAt_root hw).smul contDiffAt_const).add (T.e x).contDiff.contDiffAt

private theorem fderiv_site (x : X) {w : Amb d} (hw : ‖w‖ < 1) (a : Amb d) :
    fderiv ℝ (fun v => root v • T.S x + T.e x v) w a =
      fderiv ℝ root w a • T.S x + T.e x a := by
  have hr := ((contDiffAt_root hw (n := 1)).differentiableAt (by norm_num)).hasFDerivAt
  rw [show fderiv ℝ (fun v => root v • T.S x + T.e x v) w = _ from
    ((hr.smul_const (T.S x)).add (T.e x).hasFDerivAt).fderiv]
  rfl

private theorem hess_site (x : X) {w : Amb d} (hw : ‖w‖ < 1) (a b : Amb d) :
    hess (fun v => root v • T.S x + T.e x v) w a b = hess root w a b • T.S x := by
  have h1 : ContDiffAt ℝ 2 (fun v : Amb d => root v • T.S x) w :=
    (contDiffAt_root hw).smul contDiffAt_const
  rw [hess_add h1 (T.e x).contDiff.contDiffAt, hess_clm]
  have h2 := hess_clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (T.S x))
    (contDiffAt_root hw (n := 2)) a b
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq] at h2
  simp [h2]

variable [Fintype X]

theorem contDiffAt_spin {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) {m : ℕ∞} :
    ContDiffAt ℝ m T.spin u :=
  contDiffAt_sites (fun x v => root v • T.S x + T.e x v)
    fun x => T.contDiffAt_site x (hu x)

variable [DecidableEq X]

theorem fderiv_spin {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) (x : X) (a : Amb d) :
    fderiv ℝ T.spin u (Pi.single x a) = Pi.single x (T.lin u x a) := by
  funext y
  refine (fderiv_sites (fun x v => root v • T.S x + T.e x v)
    (fun x => T.contDiffAt_site x (hu x)) (Pi.single x a) y).trans ?_
  rw [T.fderiv_site y (hu y)]
  by_cases h : y = x
  · subst y
    simp [lin]
  · simp [Pi.single_eq_of_ne h]

theorem hess_spin {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1) (x y : X) (a b : Amb d) :
    hess T.spin u (Pi.single x a) (Pi.single y b) =
      if x = y then Pi.single x (T.curv u x a b) else 0 := by
  funext z
  refine (hess_sites (fun x v => root v • T.S x + T.e x v)
    (fun x => T.contDiffAt_site x (hu x)) (Pi.single x a) (Pi.single y b) z).trans ?_
  rw [T.hess_site z (hu z)]
  split_ifs with hxy
  · subst y
    by_cases h : z = x
    · subst z
      simp [curv]
    · simp [Pi.single_eq_of_ne h]
  · by_cases h : z = x
    · subst z
      simp [Pi.single_eq_of_ne hxy]
    · simp [Pi.single_eq_of_ne h]

/-- Chain rule through the spins, first order. -/
theorem fderiv_comp_spin {f : (X → Amb n) → ℝ} {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1)
    (hf : ContDiffAt ℝ 2 f (T.spin u)) (x : X) (a : Amb d) :
    fderiv ℝ (fun v => f (T.spin v)) u (Pi.single x a) =
      fderiv ℝ f (T.spin u) (Pi.single x (T.lin u x a)) := by
  rw [← T.fderiv_spin hu x a]
  exact fderiv_comp_at hf (T.contDiffAt_spin hu (m := 2)) _

/-- Chain rule through the spins, second order. -/
theorem hess_comp_spin {f : (X → Amb n) → ℝ} {u : X → Amb d} (hu : ∀ x, ‖u x‖ < 1)
    (hf : ContDiffAt ℝ 2 f (T.spin u)) (x y : X) (a b : Amb d) :
    hess (fun v => f (T.spin v)) u (Pi.single x a) (Pi.single y b) =
      hess f (T.spin u) (Pi.single x (T.lin u x a)) (Pi.single y (T.lin u y b)) +
        if x = y then fderiv ℝ f (T.spin u) (Pi.single x (T.curv u x a b)) else 0 := by
  have h := hess_comp (f := f) (Q := T.spin) hf (T.contDiffAt_spin hu (m := 2))
    (Pi.single x a) (Pi.single y b)
  rw [T.fderiv_spin hu, T.fderiv_spin hu, T.hess_spin hu] at h
  refine h.trans ?_
  split_ifs <;> simp

end CentreFrame

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hess_diag (B : E →L[ℝ] E →L[ℝ] ℝ) (p a b : E) :
    fderiv ℝ (fun v => B v v) p a = B p a + B a p ∧
      hess (fun v => B v v) p a b = B a b + B b a := by
  have h (v : E) : HasFDerivAt (fun w => B w w) (B v + B.flip v) v := by
    have := B.hasFDerivAt.clm_apply (hasFDerivAt_id v)
    refine this.congr_fderiv ?_
    ext w
    simp
  have hf : fderiv ℝ (fun w => B w w) = fun v => (B + B.flip) v := funext fun v => (h v).fderiv
  constructor
  · rw [hf]
    simp
  · unfold hess
    rw [hf, (B + B.flip).fderiv]
    simp

variable [Fintype X] (M : Matrix X X ℝ)

/-- The site quadratic form `½ Σ M x y ⟪p x, p y⟫`. -/
@[expose] noncomputable def quadForm (p : X → Amb n) : ℝ :=
  (∑ x, ∑ y, M x y * ⟪p x, p y⟫) / 2

private noncomputable def quadB : (X → Amb n) →L[ℝ] (X → Amb n) →L[ℝ] ℝ :=
  ∑ x, ∑ y, ((2 : ℝ)⁻¹ * M x y) •
    (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).bilinearComp
      (ContinuousLinearMap.proj x) (ContinuousLinearMap.proj y)

private theorem quadB_apply (p q : X → Amb n) :
    quadB M p q = ∑ x, ∑ y, (2 : ℝ)⁻¹ * M x y * ⟪p x, q y⟫ := by
  unfold quadB
  simp only [_root_.sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rfl

private theorem quadForm_eq : quadForm (n := n) M = fun p => quadB M p p := by
  funext p
  rw [quadB_apply, quadForm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun y _ => by ring

theorem contDiff_quadForm {m : ℕ∞} : ContDiff ℝ m (quadForm (n := n) M) := by
  rw [quadForm_eq]
  exact (quadB M).contDiff.clm_apply contDiff_id

variable [DecidableEq X]

private theorem quadB_single (hM : ∀ x y, M x y = M y x) (p : X → Amb n) (x : X) (h : Amb n) :
    quadB M p (Pi.single x h) + quadB M (Pi.single x h) p = ⟪∑ y, M x y • p y, h⟫ := by
  have h1 : quadB M p (Pi.single x h) = ∑ y, (2 : ℝ)⁻¹ * M x y * ⟪p y, h⟫ := by
    rw [quadB_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp),
      Pi.single_eq_same, hM y x]
  have h2 : quadB M (Pi.single x h) p = ∑ y, (2 : ℝ)⁻¹ * M x y * ⟪p y, h⟫ := by
    rw [quadB_apply,
      sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp)]
    exact sum_congr rfl fun y _ => by rw [Pi.single_eq_same, real_inner_comm]
  rw [h1, h2, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left]
  ring

theorem fderiv_quadForm (hM : ∀ x y, M x y = M y x) (p : X → Amb n) (x : X) (h : Amb n) :
    fderiv ℝ (quadForm M) p (Pi.single x h) = ⟪∑ y, M x y • p y, h⟫ := by
  rw [quadForm_eq, (hess_diag (quadB M) p (Pi.single x h) 0).1]
  exact quadB_single M hM p x h

theorem hess_quadForm (hM : ∀ x y, M x y = M y x) (p : X → Amb n) (x y : X) (h h' : Amb n) :
    hess (quadForm M) p (Pi.single x h) (Pi.single y h') = M x y * ⟪h, h'⟫ := by
  rw [quadForm_eq, (hess_diag (quadB M) p (Pi.single x h) (Pi.single y h')).2, add_comm,
    quadB_single M hM, sum_eq_single y (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp),
    Pi.single_eq_same, real_inner_smul_left, real_inner_comm]

end Quadratic

section Block

variable (g : Grid) (φ : ℝ → ℝ) (V : g.Y → Amb n)

/-- The block mean as a linear map. -/
noncomputable def meanL (Y : g.Y) : (g.X → Amb n) →L[ℝ] Amb n :=
  ∑ x, g.Q φ Y x • ContinuousLinearMap.proj x

theorem meanL_apply (Y : g.Y) (p : g.X → Amb n) : meanL g φ Y p = ∑ x, g.Q φ Y x • p x := by
  simp [meanL]

theorem meanL_single (Y : g.Y) (x : g.X) (h : Amb n) :
    meanL g φ Y (Pi.single x h) = g.Q φ Y x • h := by
  rw [meanL_apply, sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp),
    Pi.single_eq_same]

theorem Q_eq_zero {Y : g.Y} {x : g.X} (h : g.index x ≠ Y) : g.Q φ Y x = 0 := by
  simp [Grid.Q, Grid.raw, h]

/-- The observation cost of all blocks. -/
@[expose] noncomputable def blockCost (p : g.X → Amb n) : ℝ :=
  ∑ Y, cost (V Y) (meanL g φ Y p)

theorem contDiffAt_blockCost {p : g.X → Amb n} (hp : ∀ Y, meanL g φ Y p ≠ 0) {m : ℕ∞} :
    ContDiffAt ℝ m (blockCost g φ V) p :=
  ContDiffAt.sum fun Y _ =>
    (contDiffAt_cost (V Y) (hp Y)).comp p (meanL g φ Y).contDiff.contDiffAt

theorem fderiv_blockCost {p : g.X → Amb n} (hp : ∀ Y, meanL g φ Y p ≠ 0) (x : g.X)
    (h : Amb n) :
    fderiv ℝ (blockCost g φ V) p (Pi.single x h) =
      g.Q φ (g.index x) x *
        fderiv ℝ (cost (V (g.index x))) (meanL g φ (g.index x) p) h := by
  have hd (Y : g.Y) : DifferentiableAt ℝ (fun q => cost (V Y) (meanL g φ Y q)) p :=
    (((contDiffAt_cost (V Y) (hp Y) (n := 2)).comp p (meanL g φ Y).contDiff.contDiffAt)
      |>.differentiableAt (by norm_num))
  unfold blockCost
  rw [fderiv_fun_sum fun Y _ => hd Y, _root_.sum_apply,
    sum_eq_single (g.index x) _ (by simp)]
  · refine (fderiv_comp_at (f := cost (V (g.index x))) (Q := meanL g φ (g.index x))
      (contDiffAt_cost _ (hp _)) (meanL g φ (g.index x)).contDiff.contDiffAt _).trans ?_
    rw [ContinuousLinearMap.fderiv, meanL_single, map_smul, smul_eq_mul]
  · intro Y _ hY
    refine (fderiv_comp_at (f := cost (V Y)) (Q := meanL g φ Y)
      (contDiffAt_cost _ (hp _)) (meanL g φ Y).contDiff.contDiffAt _).trans ?_
    rw [ContinuousLinearMap.fderiv, meanL_single, Q_eq_zero g φ (Ne.symm hY), zero_smul,
      map_zero]

theorem hess_blockCost {p : g.X → Amb n} (hp : ∀ Y, meanL g φ Y p ≠ 0) (x y : g.X)
    (h h' : Amb n) :
    hess (blockCost g φ V) p (Pi.single x h) (Pi.single y h') =
      if g.index x = g.index y then
        g.Q φ (g.index x) x * g.Q φ (g.index x) y *
          hess (cost (V (g.index x))) (meanL g φ (g.index x) p) h h'
      else 0 := by
  have hd (Y : g.Y) : ContDiffAt ℝ 2 (fun q => cost (V Y) (meanL g φ Y q)) p :=
    (contDiffAt_cost (V Y) (hp Y)).comp p (meanL g φ Y).contDiff.contDiffAt
  have h1 (Y : g.Y) : hess (fun q => cost (V Y) (meanL g φ Y q)) p (Pi.single x h)
        (Pi.single y h') =
      g.Q φ Y x * g.Q φ Y y * hess (cost (V Y)) (meanL g φ Y p) h h' := by
    rw [hess_comp_clm (f := cost (V Y)) (meanL g φ Y) (contDiffAt_cost _ (hp _)),
      meanL_single, meanL_single]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  unfold blockCost
  rw [hess_sum univ _ fun Y _ => hd Y]
  simp only [h1]
  rw [sum_eq_single (g.index x) (fun Y _ hY => by simp [Q_eq_zero g φ (Ne.symm hY)]) (by simp)]
  split_ifs with hxy
  · rfl
  · rw [Q_eq_zero g φ (Ne.symm hxy), mul_zero, zero_mul]

end Block

end SigmaModel.CentreDiskExtension
