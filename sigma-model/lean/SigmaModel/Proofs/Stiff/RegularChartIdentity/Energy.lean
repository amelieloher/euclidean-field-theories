module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
public import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# The quadratic energy of the torus Laplacian as a regular step

The nearest-neighbour Laplacian on the torus as incoming kernel: its spin quadratic is a
regular step with vanishing remainder, and its matrix is its scalar Hessian (P2:L2313–2338).
The Hessian computation is that of `Proofs/Stiff/NinthDerivative/Data.lean`
(a counterexample file which has since left the tree).
-/

@[expose] public section

open scoped Matrix ContDiff

namespace SigmaModel.RegularChartIdentity.Degenerate

open SigmaModel.Compact SigmaModel.Pred

noncomputable section

variable {R : ℕ} [NeZero R]

/-- The incidence of a site with a bond. -/
def Dk (e : Bond R) (x : Site R R) : ℝ :=
  (if x = e.tip then 1 else 0) - (if x = e.1 then 1 else 0)

/-- The nearest-neighbour Laplacian. -/
def Km (R : ℕ) [NeZero R] : Matrix (Site R R) (Site R R) ℝ :=
  fun x y => ∑ e : Bond R, Dk e x * Dk e y

theorem sum_Dk_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (e : Bond R)
    (f : Site R R → E) : ∑ x, Dk e x • f x = f e.tip - f e.1 := by
  simp [Dk, sub_smul, Finset.sum_sub_distrib]

theorem sum_Dk (e : Bond R) : ∑ x, Dk e x = 0 := by
  have h := sum_Dk_smul e (fun _ => (1 : ℝ))
  simpa using h

theorem Km_symm (x y : Site R R) : Km R x y = Km R y x := by
  unfold Km
  exact Finset.sum_congr rfl fun e _ => by ring

theorem Km_row (x : Site R R) : ∑ y, Km R x y = 0 := by
  unfold Km
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, sum_Dk, mul_zero]

/-- The Dirichlet energy. -/
def dir {E : Type*} [NormedAddCommGroup E] (q : Site R R → E) : ℝ :=
  ∑ e : Bond R, ‖q e.tip - q e.1‖ ^ 2

theorem dir_nonneg {E : Type*} [NormedAddCommGroup E] (q : Site R R → E) : 0 ≤ dir q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem K_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q r : Site R R → E) :
    ∑ x, inner ℝ (∑ y, Km R x y • q y) (r x) =
      ∑ e : Bond R, inner ℝ (q e.tip - q e.1) (r e.tip - r e.1) := by
  have h (e : Bond R) : inner ℝ (q e.tip - q e.1) (r e.tip - r e.1) =
      ∑ x, ∑ y, (Dk e x * Dk e y) * inner ℝ (q y) (r x) := by
    rw [← sum_Dk_smul e q, ← sum_Dk_smul e r, inner_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left]
  unfold Km
  rw [Finset.sum_mul]

theorem quadratic_Km (f : Site R R → ℝ) : quadratic (Km R) f = dir f := by
  have h : quadratic (Km R) f = ∑ x, inner ℝ (∑ y, Km R x y • f y) (f x) := by
    unfold quadratic
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = f x * ∑ y, Km R x y * f y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h, K_pairing]
  simp only [dir, real_inner_self_eq_norm_sq]

theorem spinQuadratic_dir {n : ℕ} (q : Config (Site R R) n) :
    spinQuadratic (Km R) q = dir (fun x => (q x : Amb n)) / 2 := by
  have h := K_pairing (R := R) (fun x => (q x : Amb n)) (fun x => (q x : Amb n))
  simp only [real_inner_self_eq_norm_sq] at h
  unfold spinQuadratic dir
  rw [← h]
  refine congrArg (fun t : ℝ => t / 2) (Finset.sum_congr rfl fun x _ => ?_)
  rw [sum_inner]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_comm]

private theorem spin_ne {n : ℕ} (e : Sph n) : (e : Amb n) ≠ 0 := fun h => by
  have h' : ‖(e : Amb n)‖ = 1 := by simp
  rw [h, norm_zero] at h'
  exact zero_ne_one h'

theorem scalarHessian : IsScalarHessian (X := Site R R) (n := 3) (spinQuadratic (Km R))
    (Km R) := by
  intro e i j v w
  rw [CompactQuartic.quadratic_jet_sum]
  let a : Site R R → Amb 3 := Pi.single i (v : Amb 3)
  let b : Site R R → Amb 3 := Pi.single j (w : Amb 3)
  have he (x y : Site R R) :
        iteratedFDeriv ℝ 2 CompactQuartic.pairFunction ((e : Amb 3), (e : Amb 3))
        (fun k => CompactQuartic.pairProjection x y
          (Pi.single (![i, j] k) (![↑v, ↑w] k : Amb 3))) =
        -inner ℝ (a x - a y) (b x - b y) := by
    have h := CompactQuartic.pair_hessian (e := e) x y a b
    rw [DriftWard.iterated_linear_precomp (CompactQuartic.pairProjection x y)
      (f := CompactQuartic.pairFunction) (x := CompactQuartic.aligned e)
      ((CompactQuartic.pair_smooth (spin_ne e) (spin_ne e)).of_le (by simp)),
      ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
    have ha (x : Site R R) : CompactQuartic.tangentProjection e (a x) = a x := by
      by_cases hx : x = i <;> simp [a, hx, CompactQuartic.tangentProjection_tangent]
    have hb (x : Site R R) : CompactQuartic.tangentProjection e (b x) = b x := by
      by_cases hx : x = j <;> simp [b, hx, CompactQuartic.tangentProjection_tangent]
    rw [map_sub, map_sub, ha, ha, hb, hb] at h
    have hargs : (fun k => CompactQuartic.pairProjection x y (![a, b] k)) =
        fun k => CompactQuartic.pairProjection x y
          (Pi.single (![i, j] k) (![↑v, ↑w] k : Amb 3)) := by
      funext k
      fin_cases k <;> rfl
    rw [hargs] at h
    exact h
  simp only [he]
  have hterm (x y : Site R R) :
      -inner ℝ (a x - a y) (b x - b y) =
        inner ℝ (v : Amb 3) (w : Amb 3) *
          ((if x = i ∧ y = j then 1 else 0) + (if x = j ∧ y = i then 1 else 0) -
            (if x = i ∧ x = j then 1 else 0) - (if y = i ∧ y = j then 1 else 0)) := by
    have ha (x : Site R R) : a x = (if x = i then (1 : ℝ) else 0) • (v : Amb 3) := by
      by_cases hx : x = i <;> simp [a, hx]
    have hb (x : Site R R) : b x = (if x = j then (1 : ℝ) else 0) • (w : Amb 3) := by
      by_cases hx : x = j <;> simp [b, hx]
    rw [ha, ha, hb, hb, ← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right]
    simp only [ite_and]
    split_ifs <;> ring
  have h1 : ∑ x, ∑ y, Km R x y / 2 * (if x = i ∧ y = j then (1 : ℝ) else 0) =
      Km R i j / 2 := by simp [ite_and]
  have h2 : ∑ x, ∑ y, Km R x y / 2 * (if x = j ∧ y = i then (1 : ℝ) else 0) =
      Km R i j / 2 := by simp [ite_and, Km_symm j i]
  have h3 : ∑ x, ∑ y, Km R x y / 2 * (if x = i ∧ x = j then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, Km_row, zero_div, zero_mul]
  have h4 : ∑ x, ∑ y, Km R x y / 2 * (if y = i ∧ y = j then (1 : ℝ) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have h : ∑ x, Km R x y = 0 := by
      simp only [Km_symm _ y]
      exact Km_row y
    rw [h, zero_div, zero_mul]
  have hsum (x y : Site R R) : Km R x y / 2 * -inner ℝ (a x - a y) (b x - b y) =
      inner ℝ (v : Amb 3) (w : Amb 3) *
        (Km R x y / 2 * (if x = i ∧ y = j then 1 else 0) +
          Km R x y / 2 * (if x = j ∧ y = i then 1 else 0) -
          Km R x y / 2 * (if x = i ∧ x = j then 1 else 0) -
          Km R x y / 2 * (if y = i ∧ y = j then 1 else 0)) := by
    rw [hterm]
    ring
  simp only [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- A function without differences along the bonds of the torus is constant. -/
theorem torus_const {α : Type*} {f : Site R R → α} (hb : ∀ e : Bond R, f e.tip = f e.1)
    (x : Site R R) : f x = f (0, 0) := by
  have ha (a b : ZMod R) : f (a, b) = f (0, b) := by
    have h (k : ℕ) : f ((k : ZMod R), b) = f (0, b) := by
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
        have h := hb (((k : ZMod R), b), 0)
        have ht : Bond.tip (((k : ZMod R), b), 0) = (((k + 1 : ℕ) : ZMod R), b) := by
          simp [Bond.tip, step]
        rw [ht] at h
        rw [h, ih]
    have h' := h a.val
    rwa [ZMod.natCast_zmod_val] at h'
  have hc (a b : ZMod R) : f (a, b) = f (a, 0) := by
    have h (k : ℕ) : f (a, (k : ZMod R)) = f (a, 0) := by
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
        have h := hb ((a, (k : ZMod R)), 1)
        have ht : Bond.tip ((a, (k : ZMod R)), 1) = (a, ((k + 1 : ℕ) : ZMod R)) := by
          simp [Bond.tip, step]
        rw [ht] at h
        rw [h, ih]
    have h' := h b.val
    rwa [ZMod.natCast_zmod_val] at h'
  exact (ha x.1 x.2).trans (hc 0 x.2)

theorem jet_zero {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ} (q : Config X n)
    (I : Fin m → X) (v : Fin m → Amb n) : jet (fun _ : Config X n => (0 : ℝ)) q I v = 0 := by
  have h : normalizedExtension (fun _ : Config X n => (0 : ℝ)) = fun _ => 0 := by
    funext w
    unfold normalizedExtension
    split_ifs <;> rfl
  unfold jet
  rw [h]
  simp

theorem stepRegular {b : ℝ} (hb : 0 ≤ b) (τ : ℝ) :
    StepRegular τ 0 b (fun _ => 1) 1 1 (spinQuadratic (n := 3) (Km R)) (Km R) := by
  refine ⟨CompactQuartic.quadratic_smooth _, fun a q _ => CompactQuartic.quadratic_invariant _ a q,
    scalarHessian, fun m _ _ I v _ q _ => ?_⟩
  have h : remainder (Km R) (spinQuadratic (n := 3) (Km R)) = fun _ => 0 := by
    funext q
    exact sub_self _
  rw [h]
  simp only [jet_zero, sub_self, abs_zero]
  refine ⟨by positivity, fun q' _ j l _ => mul_nonneg (Real.exp_pos _).le ?_⟩
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg hb _

theorem isQuadratic {c B : ℝ} (hc : c ≤ 1 / 2) (hB : ∀ x y, |Km R x y| ≤ B) :
    IsQuadratic c B 0 (Km R) := by
  have ht : (Km R)ᵀ = Km R := Matrix.ext fun x y => Km_symm y x
  refine ⟨ht, fun x => Km_row x, fun f => ?_, fun x y => ?_⟩
  · have h : quadratic (Km R) f = dirichlet f := by
      rw [quadratic_Km]
      unfold dir dirichlet
      simp only [Real.norm_eq_abs, sq_abs]
    rw [h]
    have h0 : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · simpa using hB x y

end

end SigmaModel.RegularChartIdentity.Degenerate
