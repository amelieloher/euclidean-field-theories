module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Transport

/-! Weighted sums used in the resolvent and transport comparison, P2:L3240–3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact SigmaModel.Pred.Distance ObsFold
open scoped Matrix

noncomputable section

private theorem reweight_row {I : Type*} {a b c : ℝ} (f d' e' : I → ℝ) {M : ℝ}
    (hf : Summable (fun i => Real.exp (a*d' i)*‖f i‖) ∧
      (∑' i, Real.exp (a*d' i)*‖f i‖) ≤ M)
    (hle : ∀ i, b*e' i ≤ c+a*d' i) :
    Summable (fun i => Real.exp (b*e' i)*‖f i‖) ∧
      (∑' i, Real.exp (b*e' i)*‖f i‖) ≤ Real.exp c*M := by
  have hd (i : I) : Real.exp (b*e' i)*‖f i‖ ≤ Real.exp c*(Real.exp (a*d' i)*‖f i‖) := by
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle i)) (norm_nonneg _)
  have hs := (hf.1.mul_left (Real.exp c)).of_nonneg_of_le (fun _ => by positivity) hd
  refine ⟨hs, (hs.tsum_le_tsum hd (hf.1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.2 (Real.exp_nonneg _)

/-- A pointwise comparison of exponential weights transfers absolute kernel bounds. -/
theorem reweight {X Y : Type*} {K : X → Y → ℝ} {d e : X → Y → ℝ}
    {a b c R S : ℝ} (h : KernelLe d a K R S)
    (he : ∀ x y, b * e x y ≤ c + a * d x y) :
    KernelLe e b K (Real.exp c * R) (Real.exp c * S) := by
  exact ⟨fun x => reweight_row (K x) (d x) (e x) (h.1 x) (he x),
    fun y => reweight_row (fun x => K x y) (fun x => d x y) (fun x => e x y)
      (h.2 y) (fun x => he x y)⟩

theorem row_entry {X Y : Type*} {K : X → Y → ℝ} {d : X → Y → ℝ}
    {a R S : ℝ} (h : KernelLe d a K R S) (x : X) (y : Y) :
    |K x y| ≤ R * Real.exp (-a * d x y) := by
  have hb := ((h.1 x).1.le_tsum y (fun _ _ => by positivity)).trans (h.1 x).2
  rw [Real.norm_eq_abs] at hb
  calc
    |K x y| = (Real.exp (a*d x y) * |K x y|) * Real.exp (-(a*d x y)) := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ R * Real.exp (-a*d x y) := by rw [neg_mul]; gcongr

theorem exp_row {f : Lattice → ℝ} {x : Lattice} {a b M : ℝ} (hab : a < b)
    (hf : ∀ y, |f y| ≤ M * Real.exp (-b * latticeDistance x y)) :
    Summable (fun y => Real.exp (a*latticeDistance x y)*‖f y‖) ∧
    (∑' y, Real.exp (a*latticeDistance x y)*‖f y‖) ≤
      M * ∑' z : Lattice, Real.exp (-(b-a)*stepNorm z) := by
  obtain ⟨hs, he⟩ := exp_steps_translate (sub_pos.mpr hab) x
  have hl (y : Lattice) : Real.exp (a*latticeDistance x y)*‖f y‖ ≤
      M * Real.exp (-(b-a)*stepNorm (x-y)) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf y) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hs' := (hs.mul_left M).of_nonneg_of_le (fun _ => by positivity) hl
  exact ⟨hs', (hs'.tsum_le_tsum hl (hs.mul_left M)).trans_eq (by rw [tsum_mul_left, he])⟩

theorem exp_kernel {K : Lattice → Lattice → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ∀ x y, |K x y| ≤ M * Real.exp (-b * latticeDistance x y)) :
    KernelLe latticeDistance a K (M * ∑' z : Lattice, Real.exp (-(b-a)*stepNorm z))
      (M * ∑' z : Lattice, Real.exp (-(b-a)*stepNorm z)) := by
  refine ⟨fun x => exp_row hab (hf x), fun y => ?_⟩
  simpa only [latticeDistance_comm y] using
    (exp_row hab (x := y) (f := fun x => K x y)
      (fun x => by rw [latticeDistance_comm y x]; exact hf x y))

abbrev indexDistance (g : Grid) (x y : Lattice) : ℝ := blockDistance g x (g.liftIndex y)

theorem index_weight {g : Grid} (hg : g.Legal) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a / g.L ≤ b) (x y : Lattice) :
    a * indexDistance g x y ≤ 2*a + b*latticeDistance x y := by
  have hp : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h := (liftIndex_bounds g hg x y).1
  have hb : indexDistance g x y - 2 ≤ latticeDistance x y / g.L := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact h
  calc
    a * indexDistance g x y ≤ a * (2 + latticeDistance x y / g.L) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    _ = 2*a + (a / g.L) * latticeDistance x y := by ring
    _ ≤ _ := by gcongr

theorem indexed_kernel {g : Grid} (hg : g.Legal) {K : Lattice → Lattice → ℝ}
    {a b R S : ℝ} (ha : 0 ≤ a) (hab : a / g.L ≤ b) (h : KernelLe latticeDistance b K R S) :
    KernelLe (indexDistance g) a K (Real.exp (2*a)*R) (Real.exp (2*a)*S) :=
  reweight h (index_weight hg ha hab)

theorem index_mul {g : Grid} {K : Lattice → Lattice → ℝ} {Y : Type} {J : Lattice → Y → ℝ}
    {p : Y → Lattice} {a r c u v : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hK : KernelLe (indexDistance g) a K r c)
    (hJ : KernelLe (fun x y => blockDistance g x (p y)) a J u v) :
    KernelLe (fun x y => blockDistance g x (p y)) a (kerMul K J) (r*u) (c*v) :=
  (Bg.KernelProduct.proof Lattice Lattice Y ℝ (indexDistance g)
    (fun x y => blockDistance g x (p y)) (fun x y => blockDistance g x (p y)) a K J
    r c u v ha hr hc hu hv (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun x y z => latticeDistance_triangle (g.liftIndex x) (g.liftIndex y) (p z)) hK hJ).2

end
end SigmaModel.GradReferenceWeights
