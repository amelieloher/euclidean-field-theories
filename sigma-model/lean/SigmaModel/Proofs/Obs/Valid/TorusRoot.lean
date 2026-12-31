module

public import SigmaModel.Proofs.Spin.Rough.Gram
public import SigmaModel.Proofs.Obs.Energy.PrecisionGram
public import SigmaModel.Proofs.Obs.Valid.RootGeometry
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
import Mathlib.Tactic.Ring

/-! The scalar root action and its Gram identity on a square torus, L932–L946 and L1011. -/

public section

open scoped Matrix

namespace SigmaModel.ObsValid

open ObsTorus ObsFold LocSiteSums

private theorem fold_action {X Y U V : Type} [Fintype V]
    (l : U → X) (p : Y → V) (A : X → Y → ℝ)
    (ha : AbsBound A) (f : V → ℝ) (x : U) :
    (∑ y, foldKernel l p A x y * f y) = ∑' y, A (l x) y * f (p y) := by
  let F := fun y => A (l x) y * f (p y)
  have hs : Summable F := by
    apply ((ha.row (l x)).mul_right (∑ y, ‖f y‖)).of_norm_bounded
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ _)) (norm_nonneg _)
  let e := Equiv.sigmaFiberEquiv p
  have hσ := e.summable_iff.mpr hs
  calc
    _ = ∑ y, ∑' z : {z // p z = y}, F z := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold foldKernel
      rw [← tsum_mul_right]
      exact tsum_congr fun z => by simp only [F, z.property]
    _ = ∑' z, F z := (tsum_fintype _).symm.trans (hσ.tsum_sigma.symm.trans (e.tsum_eq F))

variable {w : ℕ} [NeZero w]

/-- Periodising a root and applying it to a scalar edge field equals the original plane action. -/
theorem torus_root_action {ε : ℕ → EdgeCoef} {κ : Lattice → ℝ} {c₀ c B d R : ℝ} {i : ℕ}
    (hr : (ε i).IsRoot κ c₀ c B) (hc : 0 ≤ c) (f : Bond w → ℝ) (e : Bond w) :
    let T := Periods.square w w
    let P := coarseSites T
    (∑ j, P.edges.fold P.edges (edgeKer (ε i)) e j * f j) =
      (StepGeometry.ofRoots c₀ d R ε).apply i
        (fun e' : Bond 0 => f (toTorus w e'.1, e'.2)) (liftSite e.1, e.2) := by
  intro T P
  have hAbs := SpinRough.root_abs hr hc
  change (∑ j, foldKernel (fun x : Bond w => (T.lift x.1, x.2)) T.projEdge
    (edgeKer (ε i)) e j * f j) = _
  rw [fold_action _ _ _ hAbs]
  let a := fun j : EdgeOf Lattice => edgeKer (ε i) (T.lift e.1, e.2) j * f (T.projEdge j)
  have ha : Summable a := by
    apply ((hAbs.row (T.lift e.1, e.2)).mul_right (∑ j, ‖f j‖)).of_norm_bounded
    intro j
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ _)) (norm_nonneg _)
  change (∑' j, a j) = _
  rw [ha.tsum_prod, ← (Equiv.addLeft (T.lift e.1)).tsum_eq, ← planeEquiv.tsum_eq]
  unfold StepGeometry.apply
  apply tsum_congr
  intro y
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro ν _
  change ε i (T.lift e.1 + toLattice y - T.lift e.1) e.2 ν *
    f (T.proj (T.lift e.1 + toLattice y), ν) =
      ε i (toLattice y) e.2 ν * f (toTorus w (liftSite e.1 + y), ν)
  rw [add_sub_cancel_left]
  rfl

omit [NeZero w] in
private theorem plane_tip_eq (e : Bond 0) :
    toTorus w e.tip = (Periods.square w w).tip (toTorus w e.1, e.2) := by
  change (Periods.square w w).proj (toLattice e.tip) =
    (Periods.square w w).proj (toLattice e.1) + (Periods.square w w).step e.2
  exact planeTip_proj _ e

private theorem grad_real (e : Bond w) (f : Site w w → ℝ) :
    ∑ x, gradKer (Periods.square w w).step e x * f x = f e.tip - f e.1 := by
  classical
  simp [gradKer, sub_mul, Finset.sum_sub_distrib, ← SquareTorus.tip_eq, Periods.tip]

/-- The Gram identity for the scalar field, with the kernel given by the folded form. -/
theorem torus_root_gram {ε : ℕ → EdgeCoef} {κ : Lattice → ℝ} {c₀ c B d R : ℝ} {i : ℕ}
    (hr : (ε i).IsRoot κ c₀ c B) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (f : Site w w → ℝ) :
    let T := Periods.square w w
    ∑ e : Bond w, (c₀ * (f e.tip - f e.1)^2 +
      (StepGeometry.ofRoots c₀ d R ε).apply i
        (fun e' : Bond 0 => f (toTorus w e'.tip) - f (toTorus w e'.1))
        (liftSite e.1, e.2)^2) =
      f ⬝ᵥ (foldKernel T.lift T.proj (convKer κ) *ᵥ f) := by
  classical
  intro T
  let P := coarseSites T
  let A := rowKer T.step c₀ (P.edges.fold P.edges (edgeKer (ε i)))
  have hg : kerMul (kerT A) A = foldKernel T.lift T.proj (convKer κ) :=
    SpinRough.folded_root_gram T hr hc hc₀
  have hquad := (ObsEnergy.gram_quadratic A (fun _ _ => Summable.of_finite)
    Finset.univ f).2
  rw [tsum_fintype] at hquad
  have hrw (r : RowOf (Site w w)) :
      (∑ x, A r x * f x) =
        if r.1 = 0 then √c₀ * (f (Bond.tip r.2) - f r.2.1)
        else (StepGeometry.ofRoots c₀ d R ε).apply i
          (fun e' : Bond 0 => f (toTorus w e'.tip) - f (toTorus w e'.1))
          (liftSite r.2.1, r.2.2) := by
    by_cases h : r.1 = 0
    · simp only [A, rowKer, h, ite_true, mul_assoc, ← Finset.mul_sum, T, grad_real]
    · simp only [A, rowKer, h, ite_false, kerMul, tsum_fintype, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, T, grad_real]
      rw [torus_root_action (d := d) (R := R) hr hc]
      simp_rw [plane_tip_eq, SquareTorus.tip_eq]
  simp_rw [hrw] at hquad
  conv at hquad => rhs; rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hzero : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, hzero, ite_false, mul_pow, Real.sq_sqrt hc₀,
    ← Finset.sum_add_distrib, ObsEnergy.gramOf, hg] at hquad
  rw [← hquad]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

end SigmaModel.ObsValid
