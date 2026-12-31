module

public import SigmaModel.Proofs.Drift.FiniteStability.Gaussian
public import SigmaModel.Proofs.Drift.FiniteStability.Calculus
public import SigmaModel.Proofs.Drift.FiniteStability.Polynomial

/-! # DriftFiniteStability, L2476–L2484 and L2486–L2490. -/

public section

open Finset MeasureTheory Matrix MvPolynomial
open scoped Kronecker

namespace SigmaModel

noncomputable section

namespace DriftFiniteStabilityAux

private theorem sum_free {X : Type} [Fintype X] [DecidableEq X] [Zero X]
    (f : X → ℝ) (hf : f 0 = 0) :
    (∑ x, f x) = ∑ x : {x : X // x ≠ 0}, f x := by
  rw [← Finset.sum_subtype (univ.filter fun x : X => x ≠ 0) (by simp) f, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · simpa only [not_ne_iff.mp h] using hf

private theorem quadratic_pin {s d : ℕ} [NeZero s]
    (K : Matrix (Site s s) (Site s s) ℝ) (z : DriftFinitePin s d → ℝ) :
    driftFiniteQuadratic K (driftFiniteUnpin z) =
      (quadraticPoly (Bg.pinnedMatrix K 0 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).eval z := by
  classical
  have hinner (x y : Site s s) :
      inner ℝ (driftFiniteUnpin z x) (driftFiniteUnpin z y) =
        ∑ i : Fin d, driftFiniteUnpin z x i * driftFiniteUnpin z y i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
  have hzero : driftFiniteUnpin z 0 = 0 := by simp [driftFiniteUnpin]
  let X := {x : Site s s // x ≠ 0}
  have hcoord (x : X) (i : Fin d) : driftFiniteUnpin z x i = z (x, i) := by
    simp [driftFiniteUnpin, x.property]
  have hL : driftFiniteQuadratic K (driftFiniteUnpin z) =
      (∑ x : X, ∑ y : X, ∑ i : Fin d, K x y * (z (x,i) * z (y,i))) / 2 := by
    unfold driftFiniteQuadratic
    rw [sum_free _ (by simp [hzero])]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [sum_free _ (by simp [hzero])]
    refine sum_congr rfl fun y _ => ?_
    rw [hinner, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hcoord, hcoord]
  have hR : (quadraticPoly (Bg.pinnedMatrix K 0 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).eval z =
      ∑ x : X, ∑ i : Fin d, ∑ y : X, K x y / 2 * (z (x,i) * z (y,i)) := by
    simp only [quadraticPoly, map_sum, eval_mul, eval_C, eval_X, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
    rw [sum_eq_single i]
    · change (K x y * (1 : Matrix (Fin d) (Fin d) ℝ) i i / 2) *
        (z (x,i) * z (y,i)) = _
      simp
    · intro j _ hj
      change (K x y * (1 : Matrix (Fin d) (Fin d) ℝ) i j / 2) *
        (z (x,i) * z (y,j)) = 0
      simp [Ne.symm hj]
    · simp
  rw [hL, hR, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact sum_congr rfl fun y _ => by ring


theorem pin_dimension (s d : ℕ) [NeZero s] (hs : 3 ≤ s) :
    (Fintype.card (DriftFinitePin s d) : ℝ) / 2 =
      (d : ℝ) * ((s : ℝ) ^ 2 - 1) / 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl (fun x : Site s s => x = 0),
    Fintype.card_subtype_eq]
  simp only [Site, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hs' : 1 ≤ s := by omega
  rw [Nat.cast_sub (by simpa using Nat.mul_le_mul hs' hs' : 1 ≤ s * s)]
  push_cast
  ring

theorem pin_action_jets {s d : ℕ} [NeZero s]
    (T : ℝ → DriftTensors d (Site s s)) (α ζ : ℝ)
    (hK : ∀ x y, ContDiffAt ℝ 2 (fun t => (T t).K x y) 0)
    (hF : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).F I w) 0)
    (hG : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).G I w) 0)
    (hmF : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (T t).F I w = A w)
    (hmG : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (T t).G I w = A w) :
    let H := Bg.pinnedMatrix (Matrix.of (T 0).K) 0
    let Q := quadraticPoly (H ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
    let r := driftCoupling α ζ
    let D := fun j z => driftFiniteCoeff j (fun t =>
      driftFiniteDilatedAction (T (t / r t)) (r t) t (driftFiniteUnpin z))
    let W := fun j z => driftFiniteCoeff j (fun t =>
      driftFiniteEnergyAction (T t) t (driftFiniteUnpin z) +
      driftFiniteAreaAction t (driftFiniteUnpin z))
    ∃ U V Y : MvPolynomial (DriftFinitePin s d) ℝ,
      U.IsHomogeneous 2 ∧ V.IsHomogeneous 4 ∧
      W 1 = (fun z => (U + V).eval z) ∧ W 2 = (fun z => Y.eval z) ∧
      D 1 = (fun z => (U + V + α • Q).eval z) ∧
      D 2 = (fun z => (Y + ζ • Q + α • V).eval z) := by
  intro H Q r D W
  obtain ⟨hc, U, V, Y, hU, hV, eU, eV, eY⟩ :=
    action_polynomial_jets T hK hF hG hmF hmG
  have scalar (z : DriftFinitePin s d → ℝ) :
      W 1 z = (U + V).eval z ∧ W 2 z = Y.eval z ∧
        D 1 z = (U + V + α • Q).eval z ∧ D 2 z = (Y + ζ • Q + α • V).eval z := by
    let k := fun t => driftFiniteQuadratic (Matrix.of (T t).K) (driftFiniteUnpin z)
    let f := fun t => (T t).F.diag (driftFiniteUnpin z) / 24
    let g := fun t => (T t).G.diag (driftFiniteUnpin z) / 720
    let a := -(∑ x, ‖driftFiniteUnpin z x‖ ^ 2) / 2
    let b := -(∑ x, ‖driftFiniteUnpin z x‖ ^ 4) / 4
    obtain ⟨hk, hf, hg⟩ := hc z
    change ContDiffAt ℝ 2 k 0 at hk
    change ContDiffAt ℝ 2 f 0 at hf
    change ContDiffAt ℝ 2 g 0 at hg
    have hW : (fun t => driftFiniteEnergyAction (T t) t (driftFiniteUnpin z) +
        driftFiniteAreaAction t (driftFiniteUnpin z)) =
          fun t => k t + t * f t + t ^ 2 * g t + (t * a + t ^ 2 * b) := by
      funext t
      dsimp [k, f, g, a, b, driftFiniteEnergyAction, driftFiniteAreaAction]
      ring
    have hD : (fun t =>
        driftFiniteDilatedAction (T (t / r t)) (r t) t (driftFiniteUnpin z)) =
        fun t => r t * (k (t / r t) + t * f (t / r t) + t ^ 2 * g (t / r t)) +
          (t * a + t ^ 2 * b) := by
      funext t
      dsimp [k, f, g, a, b, driftFiniteDilatedAction, driftFiniteEnergyAction,
        driftFiniteAreaAction]
      ring
    have hw := scalar_action_jets hk hf hg a b
    have hd := dilation_jets hk hf hg a b α ζ
    have hw₁ : W 1 z = deriv k 0 + f 0 + a := by
      dsimp only [W]
      rw [hW]
      exact hw.1
    have hw₂ : W 2 z = iteratedDeriv 2 k 0 / 2 + deriv f 0 + g 0 + b := by
      dsimp only [W]
      rw [hW]
      exact hw.2
    have hd₁ : D 1 z = W 1 z + α * k 0 := by
      dsimp only [D, W]
      rw [hD, hW]
      exact hd.1
    have hd₂ : D 2 z = W 2 z + ζ * k 0 + α * f 0 := by
      dsimp only [D, W]
      rw [hD, hW]
      exact hd.2
    have eqQ : k 0 = Q.eval z := quadratic_pin _ z
    have eu : U.eval z = deriv k 0 + a := eU z
    have ev : V.eval z = f 0 := eV z
    have ey : Y.eval z = iteratedDeriv 2 k 0 / 2 + deriv f 0 + g 0 + b := eY z
    simp only [eval_add, smul_eval]
    rw [hd₁, hd₂, hw₁, hw₂, eqQ, eu, ev, ey]
    constructor
    · ring
    · exact ⟨rfl, by constructor <;> ring⟩
  exact ⟨U, V, Y, hU, hV, funext fun z => (scalar z).1,
    funext fun z => (scalar z).2.1, funext fun z => (scalar z).2.2.1,
    funext fun z => (scalar z).2.2.2⟩

end DriftFiniteStabilityAux

end

end SigmaModel

