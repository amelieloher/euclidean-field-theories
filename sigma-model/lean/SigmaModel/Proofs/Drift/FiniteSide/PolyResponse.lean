module

public import SigmaModel.Proofs.Drift.FiniteSide.PolyFold
public import SigmaModel.Proofs.Drift.FiniteSide.DifferencePair
public import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights

/-!
# The degree-two response in `DriftFiniteSide`

L2664–L2666. Testing the quadratic terms replaces their two displacement
letters by the centered pairing, and the unit subtraction by its plane value.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem foldedAnchor_response (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (d2 : G → ℝ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) :
    angleResponse d2 (foldedAnchor T sym a p o) =
      (1 / (sym.card : ℝ)) * (∑ g ∈ sym, ∑' r, a p.1 p.2 r *
        angleResponse d2 (foldedMonomial o (foldLetters T g r))) -
        (∑' r, a p.1 p.2 r * affineSubtraction r) * angleResponse d2 (foldedUnit T o) := by
  obtain ⟨habs, _⟩ := poly_coef_summable ha p hp
  let f (g : Bool × Bool × Bool) (θ : G → ℝ) :=
    ∑' r, a p.1 p.2 r * foldedMonomial o (foldLetters T g r) θ
  have hf (g : Bool × Bool × Bool) : ContDiffAt ℝ 2 (f g) 0 := by
    rw [show f g = (fun θ =>
      ∑ z, (∑' r : {r // foldLetters T g r = z}, a p.1 p.2 r.val) * foldedMonomial o z θ)
      from funext fun θ => tsum_group_by (foldLetters T g) _ habs (fun z => foldedMonomial o z θ)]
    exact ContDiffAt.sum fun z _ => contDiffAt_const.mul (foldedMonomial_smooth o z).contDiffAt
  rw [show foldedAnchor T sym a p o = _ from funext (foldedAnchor_eq T sym ha p hp o)]
  change angleResponse d2 (fun θ => (1 / (sym.card : ℝ)) * (∑ g ∈ sym, f g θ) -
    (∑' r, a p.1 p.2 r * affineSubtraction r) * foldedUnit T o θ) = _
  have hs := ContDiffAt.sum (s := sym) fun g _ => hf g
  have hu : ContDiffAt ℝ 2 (foldedUnit T o) 0 := (foldedUnit_smooth T o).contDiffAt
  rw [angleResponse_sub d2 (contDiffAt_const.mul hs) (contDiffAt_const.mul hu),
    angleResponse_scale d2 hs, angleResponse_scale d2 hu,
    angleResponse_sum d2 sym (fun g _ => hf g)]
  have hg (g : Bool × Bool × Bool) : angleResponse d2 (f g) =
      ∑' r, a p.1 p.2 r * angleResponse d2 (foldedMonomial o (foldLetters T g r)) :=
    angleResponse_grouped d2 (foldLetters T g) habs _
      (fun z => (foldedMonomial_smooth o z).contDiffAt)
  simp only [hg]

omit [Fintype G] in
private theorem angleDifference_single (o r x : G) :
    angleDifference o r (Pi.single x 1) = relativeBasis o r x := by
  simp only [angleDifference, sub_apply, ContinuousLinearMap.proj_apply,
    relativeBasis, Pi.single_apply]
  rw [show (o + r = x) ↔ (x = o + r) from eq_comm, show (o = x) ↔ (x = o) from eq_comm]

theorem foldedMonomial_response_high (d2 : G → ℝ) {m : ℕ} (hm : 1 < m)
    (o : G) (z : Fin m → G × G) :
    angleResponse d2 (foldedMonomial o z) = 0 := by
  simp only [angleResponse, foldedMonomial, sineMonomial_hessian (Nat.zero_lt_of_lt hm),
    ite_eq_right (Nat.ne_of_gt hm), averageResponse, mul_zero, Finset.sum_const_zero]

theorem foldedMonomial_response_one {w : ℕ} [NeZero w] (o : Site w w)
    (z : Fin 1 → Site w w × Site w w) :
    angleResponse sqNorm (foldedMonomial o z) =
      centeredPairing (z 0).1 (z 0).2 / Fintype.card (Site w w) := by
  unfold foldedMonomial angleResponse
  simp only [sineMonomial_hessian (by decide : 0 < 1), ite_true, angleDifference_single]
  refine (relativeBasis_response (G := Site w w) sqNorm (sqNorm_zero (w := w))
    (sqNorm_neg (w := w)) o (z 0).1 (z 0).2).trans ?_
  unfold centeredPairing
  ring

theorem sineSquare_response {w : ℕ} [NeZero w] (o r : Site w w) :
    angleResponse sqNorm (sineSquare o r) = sqNorm r / Fintype.card (Site w w) := by
  change angleResponse sqNorm (foldedMonomial o (fun _ : Fin 1 => (r, r))) = _
  rw [foldedMonomial_response_one o (fun _ : Fin 1 => (r, r))]
  simp only [centeredPairing, sub_self, sqNorm_zero, sub_zero]
  ring

theorem foldedUnit_response {w : ℕ} [NeZero w] (hw : 3 ≤ w) (o : Site w w) :
    angleResponse sqNorm (foldedUnit (Periods.square w w) o) = 1 / Fintype.card (Site w w) := by
  let T := Periods.square w w
  have hs (i : Fin 2) : ContDiffAt ℝ 2
      (fun θ => sineSquare o (T.proj (toLattice (step 0 0 i))) θ +
        sineSquare o (T.proj (toLattice (-step 0 0 i))) θ) 0 :=
    (sineSquare_smooth o _).contDiffAt.add (sineSquare_smooth o _).contDiffAt
  change angleResponse sqNorm (fun θ =>
    (∑ i : Fin 2, (sineSquare o (T.proj (toLattice (step 0 0 i))) θ +
      sineSquare o (T.proj (toLattice (-step 0 0 i))) θ)) / 4) = _
  simp_rw [div_eq_inv_mul]
  rw [angleResponse_scale sqNorm (ContDiffAt.sum fun i _ => hs i),
    angleResponse_sum sqNorm Finset.univ (fun i _ => hs i)]
  have he (i : Fin 2) :
      angleResponse sqNorm (fun θ => sineSquare o (T.proj (toLattice (step 0 0 i))) θ +
        sineSquare o (T.proj (toLattice (-step 0 0 i))) θ) =
          1 / Fintype.card (Site w w) + 1 / Fintype.card (Site w w) := by
    rw [angleResponse_add sqNorm (sineSquare_smooth o (T.proj (toLattice (step 0 0 i)))).contDiffAt
      (sineSquare_smooth o (T.proj (toLattice (-step 0 0 i)))).contDiffAt,
      sineSquare_response, sineSquare_response]
    dsimp only [T]
    rw [sqNorm_projected_unit hw, sqNorm_projected_neg_unit hw]
  simp only [he, Fin.sum_univ_two]
  ring

end SigmaModel.DriftFiniteSide
