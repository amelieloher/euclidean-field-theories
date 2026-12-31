module

public import SigmaModel.Proofs.Stiff.JetStep.RefFacts
public import SigmaModel.Proofs.Drift.MapFolding.FoldingInput
public import SigmaModel.Proofs.Drift.MapFolding.ScalarLimit
public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Defs.Pred.Matrix

/-!
# Scalar facts for the reference step

For `ReferenceJetStep` (P2:L2995–3007). The scalar neighbourhoods of the input and of the
reference, their affine coefficients, and the order-zero identification of the next
reference with the Schur step of the current one.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal
open SigmaModel.Pred

theorem StripLe.rate {h r M : ℝ} {f : Lattice → ℝ} (hf : StripLe h f M) (hr : r ≤ h) :
    StripLe r f M := by
  refine ⟨?_, hf.nonneg, (driftStripNorm_mono hr f).trans hf.norm⟩
  refine hf.summable.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) (abs_nonneg _)

theorem StripLe.abs_summable {h M : ℝ} {f : Lattice → ℝ} (hf : StripLe h f M) (hh : 0 ≤ h) :
    Summable (fun x => |f x|) := by
  refine hf.summable.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hh (Nat.cast_nonneg _)))

/-- Scalar membership from a strip bound for the difference with a form. -/
theorem isDriftScalar_of {F : FormClass} {h ε M A A₀ : ℝ} {κ κ₀ : Lattice → ℝ}
    (hκ : StripLe h κ A) (hκ₀ : StripLe h κ₀ A₀) (hz : ∑' x, κ x = 0)
    (ht : ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x) (hF : IsForm F κ₀)
    (hd : StripLe h (κ - κ₀) M) (hM : M ≤ ε) : IsDriftScalar F h ε κ := by
  refine ⟨?_, hz, ht, κ₀, hF, ?_, hd.norm.trans (ENNReal.ofReal_le_ofReal hM)⟩
  · simpa only [sum_abs_eq] using hκ.summable
  · simpa only [sum_abs_eq] using hκ₀.summable

/-! ### Affine coefficients -/

/-- The total weight of the second moments at a positive rate. -/
@[expose] def affineMass (a : ℝ) : ℝ :=
  ∑' x : Lattice, (1 + (stepNorm x : ℝ)) ^ 2 * Real.exp (-a * stepNorm x)

theorem affineMass_nonneg (a : ℝ) : 0 ≤ affineMass a :=
  tsum_nonneg fun _ => by positivity

theorem StripLe.affine {h M : ℝ} {f : Lattice → ℝ} (hf : StripLe h f M) (hh : 0 < h)
    (ht : ∀ x, f (quarterTurn x) = f x) :
    Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * f x) ∧
      |driftAffine f| ≤ M * affineMass (h / 2) :=
  abs_driftAffine_le (half_pos hh) (hf.entry hh (FreeStep.even_of_turn ht))

/-! ### The reference series -/

namespace ScalarSeries

variable {d : ℕ} {T : DriftSeries d Lattice} {H B : ℝ}

theorem strip_change (S : ScalarSeries T H B) {t : ℝ} (ht : |t| ≤ 1) :
    StripLe H (S.at_ t - S.k 0) (2 * B * |t|) := by
  have h : S.at_ t - S.k 0 = (fun x => t * S.k 1 x) + fun x => t ^ 2 * S.k 2 x := by
    funext x
    simp only [at_, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  refine (((S.strip 1).smul t).add ((S.strip 2).smul (t ^ 2))).mono ?_
  have h2 : |t ^ 2| ≤ |t| := by
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg _) ht two_ne_zero
  have := mul_le_mul_of_nonneg_right h2 (S.strip 0).nonneg
  linarith

theorem strip_at (S : ScalarSeries T H B) {t : ℝ} (ht : |t| ≤ 1) :
    StripLe H (S.at_ t) (3 * B) := by
  have h : S.at_ t = S.k 0 + (S.at_ t - S.k 0) := by abel
  rw [h]
  refine ((S.strip 0).add (S.strip_change ht)).mono ?_
  have := mul_le_mul_of_nonneg_left ht (S.strip 0).nonneg
  linarith

theorem total_at (S : ScalarSeries T H B) (hH : 0 ≤ H) (t : ℝ) : ∑' x, S.at_ t x = 0 := by
  have hs (j : Fin 3) : Summable (S.k j) := ((S.strip j).abs_summable hH).of_abs
  simp only [at_, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [((hs 0).add ((hs 1).mul_left t)).tsum_add ((hs 2).mul_left (t ^ 2)),
    (hs 0).tsum_add ((hs 1).mul_left t), tsum_mul_left, tsum_mul_left, S.total, S.total,
    S.total]
  ring

theorem isScalar (S : ScalarSeries T H B) {F : FormClass} (hF : IsForm F (S.k 0))
    {r ε t : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) (ht : |t| ≤ 1) (hε : 2 * B * |t| ≤ ε) :
    IsDriftScalar F r ε (S.at_ t) :=
  isDriftScalar_of ((S.strip_at ht).rate hrH) ((S.strip 0).rate hrH)
    (S.total_at (hr.trans hrH) t) (S.turn_at t) hF ((S.strip_change ht).rate hrH) hε

theorem affine_at (S : ScalarSeries T H B) (hH : 0 < H) (t : ℝ) :
    driftAffine (S.at_ t) = 1 := by
  have hs (j : Fin 3) : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * S.k j x) :=
    ((S.strip j).affine hH fun x => (S.turn j x).1).1
  have hs' (j : Fin 3) (c : ℝ) :
      Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * (c * S.k j x)) :=
    ((hs j).mul_left c).congr fun x => by ring
  have h : S.at_ t = (S.k 0 + fun x => t * S.k 1 x) + fun x => t ^ 2 * S.k 2 x := rfl
  have h01 : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * (S.k 0 + fun x => t * S.k 1 x) x) :=
    ((hs 0).add (hs' 1 t)).congr fun x => by
      rw [Pi.add_apply, mul_add]
  rw [h, driftAffine_add h01 (hs' 2 (t ^ 2)), driftAffine_add (hs 0) (hs' 1 t),
    driftAffine_const_mul, driftAffine_const_mul, S.affine₀, S.affine₁, S.affine₂]
  ring

end ScalarSeries

/-! ### The order-zero reference -/

/-- The next reference form is the Schur step of the current one. -/
theorem next_zero {d L : ℕ} [NeZero L] {φ : ℝ → ℝ} {a : ℕ → ℝ} (hd : 0 < d)
    (hg : (ordinaryGrid φ L).IsRegular a) {κ : ℕ → Lattice → ℝ} {polys : ℕ → PolyCoef}
    {T : ℕ → DriftSeries d Lattice} {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ polys T M α ζ) (i : ℕ)
    (hκ : Summable (fun x => |κ i x|)) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance (κ i) C)
    (hEven : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (hNext : Summable fun x => |(ordinaryGrid φ L).nextForm C x|) :
    (ordinaryGrid φ L).nextForm C = κ (i + 1) := by
  obtain ⟨_, hK, _, _, _, ⟨δ, hδ, hmap⟩, hmatch, _⟩ := hTraj i
  have heval : ∀ (V : DriftSeries d Lattice), (V.eval 0).K = V.K 0 := by
    intro V
    funext x y
    simp [DriftSeries.eval, Fin.sum_univ_three]
  have hM := hmap 0 (by simpa using hδ)
  have h1 : (M i 0).K = convKer ((ordinaryGrid φ L).nextForm C) :=
    DriftMapFold.plane_zero_time_schur hd hg hκ hC hEven hNext ((T i).eval 0) (M i 0)
      (by rw [heval, hK]) hM
  have h2 : (M i 0).K = convKer (κ (i + 1)) := by
    funext x y
    let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : inner ℝ e e = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      simp [e]
    have h := hmatch 2 (Or.inl rfl) ![x, y] (fun _ => e) 0 (by norm_num)
    simp only [iteratedDeriv_zero] at h
    have hc : driftCoupling (α i) (ζ i) 0 = 1 := by simp [driftCoupling]
    rw [hc, zero_div, one_mul] at h
    change (M i 0).K x y * inner ℝ e e = ((T (i + 1)).eval 0).K x y * inner ℝ e e at h
    rw [he, mul_one, mul_one, heval, (hTraj (i + 1)).2.1] at h
    exact h
  have h3 := h1.symm.trans h2
  funext z
  have h4 := congrFun (congrFun h3 0) z
  simpa [convKer] using h4

end

end SigmaModel.ReferenceJetStep
