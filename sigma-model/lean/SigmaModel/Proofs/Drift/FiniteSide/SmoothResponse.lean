module

public import SigmaModel.Proofs.Drift.FiniteSide.Average
public import SigmaModel.Proofs.Drift.FiniteSide.HessianAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.SmallTerms
public import SigmaModel.Proofs.Drift.FiniteSide.SmoothTail

/-!
# Smooth contribution to the response in `DriftFiniteSide`

Small graphs have zero affine coefficient by L2664. The load budget in
L2671–L2676 controls the remaining terms.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

@[expose] noncomputable def smoothAnglesSum (F : TermFamily ℝ n G) {e v : Amb n}
    (h : IsFrame e v) (a : G → ℝ) : ℝ :=
  ∑ o, ∑ (p : Finset G × Finset (EdgeOf G)), termAngles (F o p.1 p.2) h a

theorem smoothAnglesSum_smooth {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ : ℝ} (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    {e v : Amb n} (h : IsFrame e v) : ContDiffAt ℝ 2 (smoothAnglesSum F h) 0 :=
  ContDiffAt.sum fun o _ => ContDiffAt.sum fun p _ =>
    (termAngles_smooth hF hu o p.1 p.2 h).of_le (by norm_num)

theorem smooth_averageResponse_bound {T : Periods G} {M : ℕ} {w u δ κ : ℝ}
    (hw : 4 ≤ w) (hT : T.Long w) (hM : 1 ≤ M) (hu : 0 < u) (hδ : 0 ≤ δ)
    {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hD : D.IsRegular Finset.univ 8 M u 64 δ κ)
    (hF : F.IsRegular T 8 M u 64 δ) (hA : D.Agrees T w F K)
    (d2 : G → ℝ) {W : ℝ} (hW : 0 ≤ W) (hW' : ∀ z, |d2 z| ≤ W)
    (hd : ∀ Q : Finset Lattice, IsSmallSet w Q →
      ∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2)
    {e v : Amb n} (h : IsFrame e v) :
    |averageResponse d2 (fun x y =>
      angleHessian (smoothAnglesSum F h) (Pi.single x 1) (Pi.single y 1))| ≤
      (Fintype.card G : ℝ) ^ 2 * W * (δ / u ^ 2) * Real.exp (-(4 * w / (M : ℝ))) / 4 := by
  let I := Finset G × Finset (EdgeOf G)
  let J (o : G) (p : I) (x y : G) :=
    angleHessian (termAngles (F o p.1 p.2) h) (Pi.single x 1) (Pi.single y 1)
  let J' (o : G) (p : I) (x y : G) := if HasSmallLift T w p.1 then 0 else J o p x y
  have hs (o : G) (p : I) : ContDiffAt ℝ 2 (termAngles (F o p.1 p.2) h) 0 :=
    (termAngles_smooth hF hu o p.1 p.2 h).of_le (by norm_num)
  have he (x y : G) :
      angleHessian (smoothAnglesSum F h) (Pi.single x 1) (Pi.single y 1) =
        ∑ o, ∑ p : I, J o p x y := by
    change angleHessian (fun a => ∑ o, ∑ p : I, termAngles (F o p.1 p.2) h a) _ _ = _
    rw [angleHessian_sum Finset.univ (fun o _ => ContDiffAt.sum fun p _ => hs o p)]
    exact Finset.sum_congr rfl fun o _ => angleHessian_sum Finset.univ (fun p _ => hs o p) _ _
  have hswap (U : G → I → G → G → ℝ) :
      (∑ x, ∑ y, d2 (y - x) * ∑ o, ∑ p : I, U o p x y) =
      ∑ o, ∑ p : I, ∑ x, ∑ y, d2 (y - x) * U o p x y := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ x, ∑ o, ∑ y, ∑ p, d2 (y - x) * U o p x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ o, ∑ x, ∑ y, ∑ p, d2 (y - x) * U o p x y := Finset.sum_comm
      _ = ∑ o, ∑ x, ∑ p, ∑ y, d2 (y - x) * U o p x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hc (o : G) (p : I) :
      (∑ x, ∑ y, d2 (y - x) * J o p x y) = ∑ x, ∑ y, d2 (y - x) * J' o p x y := by
    by_cases hp : HasSmallLift T w p.1
    · simp only [J', ite_eq_left hp, mul_zero, Finset.sum_const_zero]
      obtain ⟨Q, hQ, hQP⟩ := hp
      exact small_term_pair_test_univ hw hT hM hu hD hF hA hQ hQP o p.2 d2 (hd Q hQ) h
    · simp only [J', ite_eq_right hp]
  have hresponse :
      averageResponse d2 (fun x y => ∑ o, ∑ p : I, J o p x y) =
      averageResponse d2 (fun x y => ∑ o, ∑ p : I, J' o p x y) := by
    unfold averageResponse
    rw [hswap, hswap]
    congr 1
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => hc o p
  rw [show (fun x y => angleHessian (smoothAnglesSum F h) (Pi.single x 1) (Pi.single y 1)) =
    (fun x y => ∑ o, ∑ p : I, J o p x y) from funext fun x => funext fun y => he x y, hresponse]
  let B := δ / u ^ 2 * Real.exp (-(4 * w / (M : ℝ)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hj (x y : G) : |∑ o, ∑ p : I, J' o p x y| ≤ (Fintype.card G : ℝ) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsingle (o : G) : |∑ p : I, J' o p x y| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [J', abs_ite, abs_zero, J] using smooth_large_jet_sum hT hw hM hu hF o x y h
    exact (Finset.sum_le_sum fun o _ => hsingle o).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])
  refine (averageResponse_abs_le d2 _ hW
    (fun x y => ⟨hW' (y - x), hj x y⟩)).trans_eq ?_
  dsimp [B]
  ring

end SigmaModel.DriftFiniteSide