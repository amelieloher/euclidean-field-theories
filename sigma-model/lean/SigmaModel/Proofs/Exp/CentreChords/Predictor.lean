module

public import SigmaModel.Statements.Exp.Prediction
import Mathlib.Analysis.Normed.Group.InfiniteSum
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-!
# Predictor bounds for CentreChords (L1395–L1403)

Subtract the same reference spin for the zero-order row and for the first difference.
Absolute convergence permits the predictor to be evaluated on the plane before folding.
-/

public section

open scoped Matrix

namespace SigmaModel.CentreChords

private theorem smul_row_summable {I : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : I → ℝ} (h : Summable fun y => ‖a y‖)
    (v : I → E) {B : ℝ} (hv : ∀ y, ‖v y‖ ≤ B) : Summable fun y => ‖a y • v y‖ := by
  refine (h.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _)

theorem folded_predictor {I J : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : I → J) {a : I → ℝ}
    (ha : Summable fun y => ‖a y‖) (v : J → E) {B : ℝ} (hv : ∀ y, ‖v y‖ ≤ B) :
    (∑' y : J, (∑' z : {z // p z = y}, a z) • v y) = ∑' z : I, a z • v (p z) := by
  let e := Equiv.sigmaFiberEquiv p
  have hs := (smul_row_summable ha (fun z => v (p z)) (fun z => hv (p z))).of_norm
  calc
    _ = ∑' y : J, ∑' z : {z // p z = y}, a z • v y := by
      apply tsum_congr
      intro y
      exact ((ha.subtype _).of_norm.tsum_smul_const (v y)).symm
    _ = ∑' z : I, a z • v (p z) := by
      have he := e.summable_iff.mpr hs
      refine Eq.trans ?_ (he.tsum_sigma.symm.trans (e.tsum_eq (fun z => a z • v (p z))))
      apply tsum_congr
      intro y
      apply tsum_congr
      intro z
      change a z • v y = a z • v (p z)
      rw [z.property]

theorem predictor_sub_reference {I : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : I → ℝ} {mass : ℝ}
    (h : HasSum a mass) (ha : Summable fun y => ‖a y‖)
    (v : I → E) (e : E) {B : ℝ} (hv : ∀ y, ‖v y‖ ≤ B) :
    (∑' y, a y • v y) - mass • e = ∑' y, a y • (v y - e) := by
  simp only [smul_sub, (smul_row_summable ha v hv).of_norm.tsum_sub
    (h.smul_const e).summable, (h.smul_const e).tsum_eq]

theorem weighted_predictor_norm {I : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : I → ℝ} {w : I → ℝ}
    (v : I → E) {B D : ℝ} (hB : 0 ≤ B) (hw : Summable fun y => w y * ‖a y‖)
    (hD : (∑' y, w y * ‖a y‖) ≤ D) (hv : ∀ y, ‖v y‖ ≤ B * w y) :
    ‖∑' y, a y • v y‖ ≤ B * D := by
  have hb (y : I) : ‖a y • v y‖ ≤ B * (w y * ‖a y‖) := by
    calc
      _ = ‖a y‖ * ‖v y‖ := norm_smul _ _
      _ ≤ ‖a y‖ * (B * w y) := mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _)
      _ = B * (w y * ‖a y‖) := by ring
  have hs := (hw.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    _ ≤ ∑' y, ‖a y • v y‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' y, B * (w y * ‖a y‖) := hs.tsum_le_tsum hb (hw.mul_left B)
    _ ≤ B * D := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hD hB

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem predictor_translate {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (z Y p : Lattice) : g.pred C (z + g.mat *ᵥ p) (Y + p) = g.pred C z Y := by
  unfold StepGrid.pred
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_add, add_right_comm (g.mat *ᵥ Y),
    ObsFold.cov_translate hg hκ hC]

theorem prediction_on_lift {n : ℕ} (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hT : T.IsCoarse g T') {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (habs : ∀ z, Summable fun Y => ‖g.pred C z Y‖)
    (V : Config G' n) (z : Lattice) :
    (∑' Y, foldKernel T.lift T'.proj (g.pred C) (T.proj z) Y • (V Y : Amb n)) =
      ∑' Y, g.pred C z Y • (V (T'.proj Y) : Amb n) := by
  unfold foldKernel
  rw [folded_predictor T'.proj (habs (T.lift (T.proj z))) (fun Y => (V Y : Amb n))
    (B := 1) (fun Y => by simp)]
  obtain ⟨p, hp, hpeq⟩ := (hT (T.lift (T.proj z) - z)).mp (by simp [T.proj_lift])
  have hz : T.lift (T.proj z) = z + g.mat *ᵥ p := by
    rw [← hpeq]
    abel
  rw [← (Equiv.addRight p).tsum_eq (fun Y =>
    g.pred C (T.lift (T.proj z)) Y • (V (T'.proj Y) : Amb n))]
  refine tsum_congr fun Y => ?_
  change g.pred C (T.lift (T.proj z)) (Y + p) • (V (T'.proj (Y + p)) : Amb n) = _
  rw [hz, predictor_translate hg hκ hC, map_add, hp, add_zero]

theorem prediction_abs {g : StepGrid} {C : Lattice → Lattice → ℝ} {c B D : ℝ}
    (hc : 0 ≤ c) (h : KernelLe (fun x Y => g.centreDist x Y / g.side) c (g.pred C) B D)
    (z : Lattice) : Summable fun Y => ‖g.pred C z Y‖ := by
  refine (h.1 z).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun Y =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      exact mul_nonneg hc (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))

theorem plane_prediction_bounds {G' : Type} [AddCommGroup G'] {n : ℕ} (T' : Periods G')
    {g : StepGrid} {C : Lattice → Lattice → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (hK : ∀ ds : List (Fin 2), ds.length ≤ 3 →
      KernelLe (fun x Y => g.centreDist x Y / g.side) c
        (fun x Y => latticeDiff ds (fun x => g.pred C x Y) x)
        (B / (g.side : ℝ) ^ ds.length) (B * (g.side : ℝ) ^ (2 - (ds.length : ℤ))))
    (h1 : ∀ x, HasSum (g.pred C x) 1)
    (V : Config G' n) (e : Amb n) (z : Lattice) {D : ℝ} (hD : 0 ≤ D)
    (hV : ∀ Y, ‖(V (T'.proj Y) : Amb n) - e‖ ≤
      D * Real.exp (c * (g.centreDist z Y / g.side))) :
    let P := fun w => ∑' Y, g.pred C w Y • (V (T'.proj Y) : Amb n)
    ‖P z - e‖ ≤ D * B ∧ ∀ μ, ‖P (z + unitStep μ) - P z‖ ≤ D * (B / g.side) := by
  let v := fun Y => (V (T'.proj Y) : Amb n)
  have ha (w : Lattice) : Summable fun Y => ‖g.pred C w Y‖ := by
    apply prediction_abs hc (B := B) (D := B * (g.side : ℝ) ^ (2 : ℤ))
    simpa [latticeDiff] using hK [] (by decide)
  have hv (Y : Lattice) : ‖v Y‖ ≤ 1 := by simp [v]
  let w := fun Y => Real.exp (c * (g.centreDist z Y / g.side))
  constructor
  · have h := predictor_sub_reference (h1 z) (ha z) v e hv
    simp only [one_smul] at h
    rw [h]
    have h0 := (hK [] (by decide)).1 z
    exact weighted_predictor_norm (fun Y => v Y - e) hD
      (by simpa [w, latticeDiff] using h0.1) (by simpa [w, latticeDiff] using h0.2) hV
  · intro μ
    let a := fun Y => g.pred C (z + unitStep μ) Y - g.pred C z Y
    have ha' : Summable fun Y => ‖a Y‖ :=
      ((ha (z + unitStep μ)).add (ha z)).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun Y => norm_sub_le _ _
    have h0 : HasSum a 0 := by simpa only [a, sub_self] using
      (h1 (z + unitStep μ)).sub (h1 z)
    have hs := predictor_sub_reference h0 ha' v e hv
    simp only [zero_smul, sub_zero] at hs
    have hsub := (smul_row_summable (ha (z + unitStep μ)) v hv).of_norm.tsum_sub
      (smul_row_summable (ha z) v hv).of_norm
    change ‖(∑' Y, g.pred C (z + unitStep μ) Y • v Y) -
      (∑' Y, g.pred C z Y • v Y)‖ ≤ _
    rw [← hsub, ← show (fun Y => a Y • v Y) =
      (fun Y => g.pred C (z + unitStep μ) Y • v Y - g.pred C z Y • v Y) from
        funext fun Y => sub_smul _ _ _ , hs]
    have hk := (hK [μ] (by simp)).1 z
    exact weighted_predictor_norm (fun Y => v Y - e) hD
      (by simpa [a, w, latticeDiff] using hk.1) (by simpa [a, w, latticeDiff] using hk.2) hV

end SigmaModel.CentreChords
