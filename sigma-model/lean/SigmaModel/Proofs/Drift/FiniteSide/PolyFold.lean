module

public import SigmaModel.Proofs.Drift.FiniteSide.PolyCoefficients
public import SigmaModel.Proofs.Drift.FiniteSide.ResponseAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.SineMonomial

/-!
# Folding polynomial monomials in `DriftFiniteSide`

At L2664–L2666 the lifted letters of a monomial have finitely many images on
each fixed torus. The absolutely convergent sums can be grouped by these images.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- Evaluation at the displaced site minus evaluation at the anchor. -/
@[expose] noncomputable def angleDifference (o r : G) : (G → ℝ) →L[ℝ] ℝ :=
  let P (x : G) : (G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  P (o + r) - P o

@[expose] def foldLetters (T : Periods G) {m : ℕ} (g : Bool × Bool × Bool)
    (r : Fin m → Site 0 0 × Site 0 0) : Fin m → G × G :=
  fun i => (T.proj (toLattice (sqMap g (r i).1)), T.proj (toLattice (sqMap g (r i).2)))

@[expose] noncomputable def foldedMonomial (o : G) {m : ℕ} (z : Fin m → G × G) :
    (G → ℝ) → ℝ :=
  sineMonomial (fun i => angleDifference o (z i).1) (fun i => angleDifference o (z i).2)

@[expose] noncomputable def sineSquare (o r : G) (a : G → ℝ) : ℝ :=
  sineMonomial (fun _ : Fin 1 => angleDifference o r) (fun _ => angleDifference o r) a

@[expose] noncomputable def foldedUnit (T : Periods G) (o : G) (a : G → ℝ) : ℝ :=
  (∑ i : Fin 2, (sineSquare o (T.proj (toLattice (step 0 0 i))) a +
    sineSquare o (T.proj (toLattice (-step 0 0 i))) a)) / 4

theorem foldedMonomial_smooth (o : G) {m : ℕ} (z : Fin m → G × G) :
    ContDiff ℝ 2 (foldedMonomial o z) :=
  sineMonomial_smooth _ _

theorem sineSquare_smooth (o r : G) : ContDiff ℝ 2 (sineSquare o r) :=
  sineMonomial_smooth (m := 1) _ _

theorem foldedUnit_smooth (T : Periods G) (o : G) : ContDiff ℝ 2 (foldedUnit T o) := by
  unfold foldedUnit
  exact (ContDiff.sum fun i _ => (sineSquare_smooth o _).add
    (sineSquare_smooth o _)).div_const _

omit [Fintype G] in
theorem projected_anchor_add (T : Periods G) (o : G) (r : Site 0 0) :
    T.proj (toLattice (toPlane (T.lift o) + r)) = o + T.proj (toLattice r) := by
  rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_toPlane, map_add, T.proj_lift]

theorem polyTermOn_eq_folded (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) (o : G)
    {e v : Amb n} (h : IsFrame e v) (a : G → ℝ) :
    polyTermOn sym r (toPlane (T.lift o)) (T.extend (fun x => tilt h (a x))) =
      (∑ g ∈ sym, foldedMonomial o (foldLetters T g r) a) / sym.card -
        affineSubtraction r * foldedUnit T o a := by
  rw [show T.extend (fun x => tilt h (a x)) =
    (fun x => tilt h (a (T.proj (toLattice x)))) from rfl, shapeGram_eq_tilt]
  simp only [shapeGram, projected_anchor_add, LocSiteSums.toLattice_toPlane, T.proj_lift,
    foldedMonomial, foldLetters, foldedUnit, sineSquare, sineMonomial, angleDifference,
    sub_apply, ContinuousLinearMap.proj_apply, Fin.prod_univ_one]

/-- The polynomial of one order and one anchor on the angle fields. -/
@[expose] noncomputable def foldedAnchor (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) (p : ℕ × ℕ) (o : G) (θ : G → ℝ) : ℝ :=
  ∑' r, a p.1 p.2 r *
    ((∑ g ∈ sym, foldedMonomial o (foldLetters T g r) θ) / sym.card -
      affineSubtraction r * foldedUnit T o θ)

theorem foldedAnchor_eq (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) (θ : G → ℝ) :
    foldedAnchor T sym a p o θ =
      (1 / (sym.card : ℝ)) *
        (∑ g ∈ sym, ∑' r, a p.1 p.2 r * foldedMonomial o (foldLetters T g r) θ) -
        (∑' r, a p.1 p.2 r * affineSubtraction r) * foldedUnit T o θ := by
  obtain ⟨habs, haff⟩ := poly_coef_summable ha p hp
  have hs (g : Bool × Bool × Bool) :
      Summable fun r => a p.1 p.2 r * foldedMonomial o (foldLetters T g r) θ := by
    let f (z : Fin p.2 → G × G) := |foldedMonomial o z θ|
    have hb (z : Fin p.2 → G × G) : f z ≤ ∑ y, f y :=
      Finset.single_le_sum (fun y _ => abs_nonneg _) (Finset.mem_univ z)
    refine (habs.mul_right (∑ y, f y)).of_norm_bounded fun r => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have he : Summable (fun r => (∑ g ∈ sym, a p.1 p.2 r *
    foldedMonomial o (foldLetters T g r) θ) / (sym.card : ℝ)) :=
    (summable_sum fun g _ => hs g).div_const _
  unfold foldedAnchor
  simp only [mul_sub, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
  rw [he.tsum_sub (haff.of_abs.mul_right _), tsum_div_const, tsum_mul_right,
    Summable.tsum_finsetSum (fun g _ => hs g), one_div, div_eq_mul_inv, mul_comm _ (_⁻¹)]
  rw [Finset.mul_sum]

theorem foldedAnchor_smooth (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) :
    ContDiffAt ℝ 2 (foldedAnchor T sym a p o) 0 := by
  obtain ⟨habs, _⟩ := poly_coef_summable ha p hp
  have hfold (g : Bool × Bool × Bool) (θ : G → ℝ) :
      (∑' r, a p.1 p.2 r * foldedMonomial o (foldLetters T g r) θ) =
        ∑ z, (∑' r : {r // foldLetters T g r = z}, a p.1 p.2 r.val) * foldedMonomial o z θ :=
    tsum_group_by (foldLetters T g) _ habs (fun z => foldedMonomial o z θ)
  simp_rw [show foldedAnchor T sym a p o = _ from funext (foldedAnchor_eq T sym ha p hp o), hfold]
  apply ContDiffAt.sub
  · exact contDiffAt_const.mul (ContDiffAt.sum fun g _ =>
      ContDiffAt.sum fun z _ => contDiffAt_const.mul (foldedMonomial_smooth o z).contDiffAt)
  · exact contDiffAt_const.mul (foldedUnit_smooth T o).contDiffAt

end SigmaModel.DriftFiniteSide
