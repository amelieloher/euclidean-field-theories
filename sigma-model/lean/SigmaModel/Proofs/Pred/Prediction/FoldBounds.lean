module

public import SigmaModel.Proofs.Pred.Prediction.FibreDecay
public import SigmaModel.Proofs.Pred.Prediction.FoldAlgebra

/-! Folding the pointwise prediction estimates, P2:L2433 and L3276–3279. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact ObsTorus ObsFold SpinCovarianceProof

private theorem fold_at_proj {A B X Y Γ : Type} [AddGroup Γ]
    (T : PeriodQuotient Γ A X) (U : PeriodQuotient Γ B Y)
    (K : A → B → ℝ) (hi : T.Invariant U K) (x : A) (Y : Y) :
    T.fold U K (T.proj x) Y = ∑' z : {z // U.proj z = Y}, K x z.val := by
  obtain ⟨a,ha⟩ := (T.orbit (T.lift (T.proj x)) x).mp (T.proj_lift _)
  let e : {z // U.proj z = Y} ≃ {z // U.proj z = Y} :=
    { toFun := fun z => ⟨U.shift a z.val,(U.proj_shift a z.val).trans z.property⟩
      invFun := fun z => ⟨U.shift (-a) z.val,(U.proj_shift (-a) z.val).trans z.property⟩
      left_inv := fun z => Subtype.ext (by
        change U.shift (-a) (U.shift a z.val) = z.val
        rw [← U.add_shift,neg_add_cancel,U.zero_shift])
      right_inv := fun z => Subtype.ext (by
        change U.shift a (U.shift (-a) z.val) = z.val
        rw [← U.add_shift,add_neg_cancel,U.zero_shift]) }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  change K (T.lift (T.proj x)) z.val = K x (U.shift a z.val)
  exact (hi a (T.lift (T.proj x)) z.val).symm.trans
    (congrArg (fun v => K v (U.shift a z.val)) ha)

private theorem project_step (R : ℕ) (x : Lattice) (μ : Fin 2) :
    (Periods.square R R).proj (x + unitStep μ) =
      (Periods.square R R).proj x + step R R μ := by
  fin_cases μ <;> simp [Periods.square,unitStep,step]

theorem folded_prediction_bound {a B C : ℝ} (hB : 0 < B)
    (g : Grid) (φ : ℝ → ℝ) (G : Lattice → Lattice → ℝ)
    (hGper : PlanePeriodic g G) (hGb : AbsBound G)
    (hφ : IsBump φ) (hp : PlanePredictionBound g φ G a B)
    (hC : ∀ x : Lattice, ∀ Y : g.Y,
        Summable (fun y : {y // (Periods.square g.coarse g.coarse).proj y = Y} =>
          Real.exp (-a * stepNorm (x-y.val)/1)) ∧
        (∑' y : {y // (Periods.square g.coarse g.coarse).proj y = Y},
          Real.exp (-a * stepNorm (x-y.val)/1)) ≤
          C * Real.exp (-(a/2) * siteDist ((Periods.square g.coarse g.coarse).proj x) Y/1)) :
    let T := rectangleQuotient g.fine g.fine
    let U := rectangleQuotient g.coarse g.coarse
    let P := T.fold U (g.liftP φ G)
    ∀ x Y μ, |P x Y| + g.L * |P (x + step g.fine g.fine μ) Y - P x Y| ≤
      (B*C) * Real.exp (-(a/2)*siteDist (g.index x) Y) := by
  dsimp only
  let T := rectangleQuotient g.fine g.fine
  let U := rectangleQuotient g.coarse g.coarse
  let P := g.liftP φ G
  have hPe : P = kerMul G (kerT (g.liftQ φ)) := rfl
  have hPb : AbsBound P := hPe.symm ▸ (hGb.mul (liftQ_abs g hφ).transpose).2
  have hGi : T.Invariant T G := by
    intro a x y
    change G (rectangleShift g.fine g.fine a+x) (rectangleShift g.fine g.fine a+y) = _
    have h : rectangleShift g.fine g.fine a = g.fine • a := by
      funext j
      fin_cases j <;> rfl
    rw [h,add_comm _ x,add_comm _ y,hGper]
  have hQi : U.Invariant T (g.liftQ φ) := by
    intro z Y x
    change g.liftQ φ (rectangleShift g.coarse g.coarse z+Y)
      (rectangleShift g.fine g.fine z+x) = _
    have h (R : ℕ) : rectangleShift R R z = R • z := by
      funext j
      fin_cases j <;> rfl
    rw [h,h,add_comm _ Y,add_comm _ x,liftQ_covariant]
  have hi : T.Invariant U P := hPe.symm ▸ hGi.mul hQi.transpose
  intro x Y μ
  let v := T.lift x
  let w := v + unitStep μ
  have hx : T.proj v = x := T.proj_lift x
  have hw : T.proj w = x + step g.fine g.fine μ := by
    change (Periods.square g.fine g.fine).proj (v + unitStep μ) = _
    rw [project_step]
    exact congrArg (· + step g.fine g.fine μ) hx
  have hf := fold_at_proj T U P hi v Y
  rw [hx] at hf
  have hf' := fold_at_proj T U P hi w Y
  rw [hw] at hf'
  rw [hf,hf']
  have hv := (hPb.row v).subtype (fun z => U.proj z = Y)
  have hw' := (hPb.row w).subtype (fun z => U.proj z = Y)
  have hdiff : Summable (fun z : {z // U.proj z = Y} => ‖P w z.val - P v z.val‖) :=
    (hw'.add hv).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_sub_le _ _)
  rw [← hw'.of_norm.tsum_sub hv.of_norm]
  have hh := hC (g.liftIndex v) Y
  change Summable (fun z : {z // U.proj z = Y} =>
    Real.exp (-a * stepNorm (g.liftIndex v-z.val)/1)) ∧ _ at hh
  have hb (z : {z // U.proj z = Y}) :
      |P v z.val| + g.L * |P w z.val - P v z.val| ≤
        B * Real.exp (-a * stepNorm (g.liftIndex v-z.val)/1) := by
    simpa only [div_one] using hp v z.val μ
  have hsum := hv.congr (fun _ => Real.norm_eq_abs _)
  have hd := hdiff.congr (fun _ => Real.norm_eq_abs _)
  have hvbound : |∑' z : {z // U.proj z = Y}, P v z.val| ≤
      ∑' z : {z // U.proj z = Y}, |P v z.val| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hv
  have hdbound : |∑' z : {z // U.proj z = Y}, (P w z.val - P v z.val)| ≤
      ∑' z : {z // U.proj z = Y}, |P w z.val - P v z.val| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff
  calc
    _ ≤ (∑' z : {z // U.proj z = Y}, |P v z.val|) +
        g.L * (∑' z : {z // U.proj z = Y}, |P w z.val-P v z.val|) :=
      add_le_add hvbound (mul_le_mul_of_nonneg_left hdbound (by positivity))
    _ = ∑' z : {z // U.proj z = Y}, (|P v z.val| + g.L * |P w z.val-P v z.val|) := by
      rw [hsum.tsum_add (hd.mul_left _),tsum_mul_left]
    _ ≤ ∑' z : {z // U.proj z = Y}, B * Real.exp (-a * stepNorm (g.liftIndex v-z.val)/1) :=
      (hsum.add (hd.mul_left _)).tsum_le_tsum hb (hh.1.mul_left _)
    _ ≤ (B*C) * Real.exp (-(a/2)*siteDist (g.index x) Y) := by
      rw [tsum_mul_left]
      have hindex : (Periods.square g.coarse g.coarse).proj (g.liftIndex v) = g.index x := by
        rw [liftIndex_proj]
        exact congrArg g.index hx
      change B * (∑' z : {z // (Periods.square g.coarse g.coarse).proj z = Y},
        Real.exp (-a * stepNorm (g.liftIndex v-z.val)/1)) ≤ _
      have hlast := mul_le_mul_of_nonneg_left hh.2 hB.le
      simpa only [hindex,div_one,mul_assoc] using hlast

end SigmaModel.Pred.Prediction

