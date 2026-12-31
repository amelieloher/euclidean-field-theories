module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-!
# Prediction kernel for `DriftHighPrediction`

L2310–L2315, L2338 and L2358–L2367. Absolute kernel sums give uniqueness
and block translation covariance throughout the scalar neighbourhood.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftHighPrediction

private theorem convolution_abs {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|) :
    ObsFold.AbsBound (convKer κ) := by
  let f (z : Lattice) := |κ z|
  let b := ∑' z, f z
  have hb : 0 ≤ b := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨b, b, hb, hb, ?_, ?_⟩
  · intro x
    let e := Equiv.subRight x
    simpa only [Real.norm_eq_abs, convKer, zero_mul, Real.exp_zero, one_mul,
      Function.comp_def, f, b, e, Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hκ) (e.tsum_eq f).le
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    simpa only [Real.norm_eq_abs, convKer, zero_mul, Real.exp_zero, one_mul,
      Function.comp_def, he, f, b] using And.intro (e.summable_iff.mpr hκ) (e.tsum_eq f).le

theorem covariance_unique {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    {C D : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C) (hD : g.IsCovariance κ D) :
    C = D := by
  have hprec : ObsFold.AbsBound (g.precision κ) := by
    rw [ObsFold.precision_eq hg.lawful]
    exact (convolution_abs hκ).add ((ObsFold.avg_abs hg).transpose.mul (ObsFold.avg_abs hg)).2
  have h := ObsFold.kerMul_assoc (ObsFold.cov_abs hC) hprec (ObsFold.cov_abs hD)
  rwa [hC.left, hD.right, ObsFold.kerMul_one_left, ObsFold.kerMul_one_right, eq_comm] at h

theorem scalar_summable {F : FormClass} {h ε : ℝ} (hh : 0 ≤ h) {κ : Lattice → ℝ}
    (hκ : IsDriftScalar F h ε κ) : Summable (fun x => |κ x|) :=
  hκ.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))

/-- Translations by a block preserve the scalar precision and its inverse. -/
theorem prediction_translate {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C) (x Y Z : Lattice) :
    g.pred C (x + g.mat *ᵥ Z) (Y + Z) = g.pred C x Y := by
  let t := g.mat *ᵥ Z
  let D (x y : Lattice) := C (x + t) (y + t)
  have hp (u v : Lattice) : g.precision κ (u + t) (v + t) = g.precision κ u v := by
    simp only [StepGrid.precision, convKer, add_sub_add_right_eq_sub, t, hg.lawful.index_add,
      add_left_inj, ObsFold.avg_translate]
  have hshift (K J : Lattice → Lattice → ℝ) (u v : Lattice) :
      kerMul (fun x y => K (x + t) (y + t)) (fun x y => J (x + t) (y + t)) u v =
        kerMul K J (u + t) (v + t) :=
    (Equiv.addRight t).tsum_eq fun q => K (u + t) q * J q (v + t)
  have hone (u v : Lattice) : kerOne (u + t) (v + t) = kerOne u v := by
    classical
    simp [kerOne]
  have hD : g.IsCovariance κ D := by
    constructor
    · obtain ⟨a, B, ha, hb⟩ := hC.decay
      refine ⟨a, B, ha, ?_, ?_⟩
      · intro u
        let f v := Real.exp (a * euclNorm (u + t - v)) * ‖C (u + t) v‖
        have h := hb.1 (u + t)
        exact ⟨by simpa [D, f, Function.comp_def] using (Equiv.addRight t).summable_iff.mpr h.1,
          by simpa [D, f] using ((Equiv.addRight t).tsum_eq f).le.trans h.2⟩
      · intro v
        let f u := Real.exp (a * euclNorm (u - (v + t))) * ‖C u (v + t)‖
        have h := hb.2 (v + t)
        exact ⟨by simpa [D, f, Function.comp_def] using (Equiv.addRight t).summable_iff.mpr h.1,
          by simpa [D, f] using ((Equiv.addRight t).tsum_eq f).le.trans h.2⟩
    · funext u v
      rw [← hone u v, ← congrFun (congrFun hC.left (u + t)) (v + t), ← hshift]
      simp only [hp, D]
    · funext u v
      rw [← hone u v, ← congrFun (congrFun hC.right (u + t)) (v + t), ← hshift]
      simp only [hp, D]
  have he (u v : Lattice) : C (u + t) (v + t) = C u v :=
    congrFun (congrFun (covariance_unique hg hκ hD hC) u) v
  unfold StepGrid.pred
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_add, show g.mat *ᵥ Y + g.mat *ᵥ Z + k = g.mat *ᵥ Y + k + t by
    dsimp only [t]; abel, he]

/-- The choice of the fine lift in a folded prediction can be shifted by a period. -/
theorem fold_prediction_at_lift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (P : Periods X) (Q : Periods Y) (hp : P.IsCoarse g Q)
    {p : Lattice → Lattice → ℝ}
    (ht : ∀ x Y Z, p (x + g.mat *ᵥ Z) (Y + Z) = p x Y)
    (x : Lattice) (y : Y) :
    foldKernel P.lift Q.proj p (P.proj x) y = ∑' z : {z // Q.proj z = y}, p x z := by
  have hzero : P.proj (x - P.lift (P.proj x)) = 0 := by simp [P.proj_lift]
  obtain ⟨Z, hZ, he⟩ := (hp _).mp hzero
  have hx : P.lift (P.proj x) + g.mat *ᵥ Z = x := by rw [← he]; abel
  let e : {z // Q.proj z = y} ≃ {z // Q.proj z = y} :=
    { toFun z := ⟨z.val + Z, by simp [z.property, hZ]⟩
      invFun z := ⟨z.val - Z, by simp [z.property, hZ]⟩
      left_inv z := Subtype.ext (add_sub_cancel_right _ _)
      right_inv z := Subtype.ext (sub_add_cancel _ _) }
  rw [foldKernel, ← e.tsum_eq (fun z => p x z.val)]
  exact tsum_congr fun z => (ht (P.lift (P.proj x)) z.val Z).symm.trans
    (congrArg (fun u => p u (z.val + Z)) hx)

end SigmaModel.DriftHighPrediction
