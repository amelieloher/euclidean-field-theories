module

public import SigmaModel.Proofs.Grad.ReferenceWeights.KernelBounds
public import SigmaModel.Proofs.Pred.ShortestLift.StripEntries
public import SigmaModel.Proofs.Stiff.JetStep.Kernel
public import SigmaModel.Proofs.Obs.Trace.RowEstimates
public import SigmaModel.Proofs.Tools.EdgeSide.KernelDifference

/-! Reference covariance and prediction perturbations, P2:L3240. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact SigmaModel.Pred SigmaModel.Pred.Distance ObsFold Tools.EdgeSide

noncomputable section

private theorem precision_difference (g : Grid) (φ : ℝ → ℝ) (κ κ₀ : Lattice → ℝ) :
    (fun x y => g.liftA φ (convKer κ₀) x y - g.liftA φ (convKer κ) x y) =
      (fun x y => κ₀ (y-x) - κ (y-x)) := by
  funext x y
  simp only [Grid.liftA, convKer]
  split <;> ring

private theorem resolver {A A₀ C C₀ : Lattice → Lattice → ℝ}
    (ha : AbsBound A) (ha₀ : AbsBound A₀) (hc : AbsBound C) (hc₀ : AbsBound C₀)
    (h : kerMul C A = kerOne) (h₀ : kerMul A₀ C₀ = kerOne) :
    (fun x y => C x y - C₀ x y) =
      kerMul C (kerMul (fun x y => A₀ x y - A x y) C₀) := by
  rw [← kerMul_sub_left ha₀ ha hc₀, ← kerMul_sub_right hc (ha₀.mul hc₀).2 (ha.mul hc₀).2,
    ← kerMul_assoc hc ha hc₀, h, h₀, kerMul_one_left, kerMul_one_right]

private theorem prediction_resolver {C C₀ E Q : Lattice → Lattice → ℝ}
    (hc : AbsBound C) (hc₀ : AbsBound C₀) (he : AbsBound E) (hq : AbsBound Q)
    (h : (fun x y => C x y - C₀ x y) = kerMul C (kerMul E C₀)) :
    (fun x y => kerMul C Q x y - kerMul C₀ Q x y) =
      kerMul C (kerMul E (kerMul C₀ Q)) := by
  rw [kerMul_sub_left hc hc₀ hq, h, kerMul_assoc hc (he.mul hc₀).2 hq,
    kerMul_assoc he hc₀ hq]

/-- The reference precision coefficient bound with a constant fixed before the kernels. -/
theorem uniform_reference_difference (F : FormClass) (h : ℝ) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B₀ b : ℝ} {κ κ₀ : Lattice → ℝ}, 0 < b → 0 ≤ B₀ →
      ReferenceBound F h B₀ b κ κ₀ →
      ∀ x y, |κ₀ (y-x) - κ (y-x)| ≤
        (D * B₀ / b) * Real.exp (-(h/2) * latticeDistance x y) := by
  obtain ⟨D, hD, hd⟩ := CutStripEntries.proof h (h/2) (by positivity) (by linarith)
  refine ⟨D, hD, ?_⟩
  intro B₀ b κ κ₀ hb hB₀ hr x y
  have hsum : Summable (fun x => |(κ-κ₀) x| * Real.exp (h * stepNorm x)) := by
    apply (hr.2.2.1.add hr.2.1).of_nonneg_of_le (fun x => by positivity)
    intro z
    simpa only [Pi.sub_apply, Pi.add_apply, add_mul] using
      mul_le_mul_of_nonneg_right (abs_sub (κ z) (κ₀ z)) (Real.exp_nonneg (h * stepNorm z))
  have he : ∀ z, (κ-κ₀) (-z) = (κ-κ₀) z :=
    FreeStep.even_of_turn fun z => by
      simp only [Pi.sub_apply, (hr.2.2.2.2.1 z).1, hr.1.turn]
  have hpt := (hd (κ-κ₀) (B₀/b) (by positivity) he hsum hr.2.2.2.2.2).1
  rw [abs_sub_comm, latticeDistance_comm x y, mul_div_assoc]
  exact hpt (y-x)

theorem comparison_identities {g : Grid} {φ : ℝ → ℝ} {A : ℕ → ℝ}
    {κ κ₀ : Lattice → ℝ} {C C₀ : Lattice → Lattice → ℝ}
    (hg : g.Legal) (hr : g.remainder = 0) (hreg : (ordinaryGrid φ g.L).IsRegular A)
    (hκ : Summable (fun x => |κ x|)) (hκ₀ : Summable (fun x => |κ₀ x|))
    (hC : g.IsLiftInverse φ (convKer κ) C) (hC₀ : (ordinaryGrid φ g.L).IsCovariance κ₀ C₀)
    (hc : AbsBound C) (he : AbsBound (fun x y => κ₀ (y-x) - κ (y-x))) :
    let E := fun x y : Lattice => κ₀ (y-x) - κ (y-x)
    (fun x y => C x y - C₀ x y) = kerMul C (kerMul E C₀) ∧
    (fun x Y => g.liftP φ C x Y - g.liftP φ C₀ x Y) =
      kerMul C (kerMul E (g.liftP φ C₀)) := by
  have hi := PredFinite.liftIndex_eq φ g hg hr
  have hq := PredFinite.equal_liftQ hg hr φ
  have heq (k : Lattice → ℝ) :
      g.liftA φ (convKer k) = (ordinaryGrid φ g.L).precision k :=
    funext fun x => funext fun y => PredFinite.equal_precision hi hq k x y
  have ha := DriftSchur.precision_abs_of_summable hreg hκ
  have ha₀ := DriftSchur.precision_abs_of_summable hreg hκ₀
  rw [← heq] at ha ha₀
  have hleft : kerMul C (g.liftA φ (convKer κ)) = kerOne := by
    funext x y
    classical
    by_cases heq : x = y <;> simpa only [kerMul, kerOne, heq, ite_true, ite_false] using
      (hC x y).2.tsum_eq
  have hrgt : kerMul (g.liftA φ (convKer κ₀)) C₀ = kerOne := by rw [heq]; exact hC₀.right
  have hc₀ := ObsFold.cov_abs hC₀
  have H := resolver ha ha₀ hc hc₀ hleft hrgt
  rw [precision_difference] at H
  refine ⟨H, ?_⟩
  have hqa : AbsBound (kerT (g.liftQ φ)) := by
    rw [show g.liftQ φ = (ordinaryGrid φ g.L).avg from funext fun Y => funext fun x => hq Y x]
    exact (ObsFold.avg_abs hreg).transpose
  exact prediction_resolver hc hc₀ he hqa H

theorem free_prediction_decay {g : Grid} {φ : ℝ → ℝ} {P : Lattice → Lattice → ℝ}
    {a B : ℝ} (hg : g.Legal) (hr : g.remainder = 0) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hP : ∀ x Y, |P x Y| ≤ B * Real.exp
      (-a * ((ordinaryGrid φ g.L).centreDist x Y / (ordinaryGrid φ g.L).side))) (x Y : Lattice) :
    |P x Y| ≤ B * Real.exp a * Real.exp (-(a/2) * blockDistance g x Y) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hh := ObsTrace.point_at_ancestor (ordinaryGrid_isLawful φ hL) ha hB hP x x Y
  have hd := DriftHighPrediction.stepNorm_le_two_eucl (Y - (ordinaryGrid φ g.L).index x)
  rw [← PredFinite.liftIndex_eq φ g hg hr x] at hd
  have hd' : (stepNorm (g.liftIndex x - Y) : ℝ) ≤ 2 * euclNorm (Y - g.liftIndex x) := by
    nth_rw 1 [← neg_sub Y (g.liftIndex x)]
    rwa [ObsLoads.stepNorm_neg]
  have hx : euclNorm (x-x) = 0 := by simp [euclNorm]
  rw [hx, zero_div, add_zero, mul_one] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  change -a * euclNorm (Y - (ordinaryGrid φ g.L).index x) ≤
    -(a/2) * (stepNorm (g.liftIndex x - Y) : ℝ)
  rw [← PredFinite.liftIndex_eq φ g hg hr x]
  nlinarith [mul_le_mul_of_nonneg_left hd' ha]

theorem free_prediction_bound {g : Grid} {φ : ℝ → ℝ} {C₀ : Lattice → Lattice → ℝ}
    {a B : ℝ} (hg : g.Legal) (hr : g.remainder = 0) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (he : ∀ x Y, g.liftP φ C₀ x Y = (ordinaryGrid φ g.L).pred C₀ x Y)
    (h : ∀ ds : List (Fin 2), ds.length ≤ 3 →
      KernelLe (fun x Y => (ordinaryGrid φ g.L).centreDist x Y / (ordinaryGrid φ g.L).side) a
        (fun x Y => latticeDiff ds (fun x => (ordinaryGrid φ g.L).pred C₀ x Y) x)
        (B / (g.L : ℝ)^ds.length) (B * (g.L : ℝ)^(2 - (ds.length : ℤ)))) :
    PlanePredictionBound g φ C₀ (a/2) (2*B*Real.exp a) := by
  intro x Y μ
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h₀ := free_prediction_decay (φ := φ) hg hr ha hB
    (fun x Y => by simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using
      (row_entry (h [] (by simp)) x Y)) x Y
  have h₁ := free_prediction_decay (φ := φ) hg hr ha (div_nonneg hB hL.le)
    (fun x Y => by simpa only [List.length_cons, List.length_nil, Nat.zero_add, pow_one] using
      (row_entry (h [μ] (by simp)) x Y)) x Y
  simp only [he, latticeDiff] at h₀ h₁ ⊢
  change _ ≤ (2*B*Real.exp a) * Real.exp (-(a/2) * blockDistance g x Y)
  have hh := mul_le_mul_of_nonneg_left h₁ hL.le
  rw [show (g.L : ℝ) * (B / g.L * Real.exp a * Real.exp (-(a/2)*blockDistance g x Y)) =
    B * Real.exp a * Real.exp (-(a/2)*blockDistance g x Y) by field_simp] at hh
  linarith only [hh, h₀]

theorem prediction_mono {g : Grid} {φ : ℝ → ℝ} {C : Lattice → Lattice → ℝ}
    {a a' B B' : ℝ} (ha : a' ≤ a) (hB : B ≤ B') (hB₀ : 0 ≤ B)
    (h : PlanePredictionBound g φ C a B) : PlanePredictionBound g φ C a' B' := by
  intro x Y μ
  refine (h x Y μ).trans ?_
  exact mul_le_mul hB (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _)))
    (Real.exp_nonneg _) (hB₀.trans hB)

theorem make_transport {g : Grid} {φ : ℝ → ℝ} {C : Lattice → Lattice → ℝ}
    {a B r D : ℝ} {N : ℕ} (hg : g.Legal) (hr : g.remainder = 0) (hL : N ≤ g.L)
    (h : PlanePredictionBound g φ C a B)
    (hc : ∀ x Y z, g.liftP φ C (x+g.L • z) (Y+z) = g.liftP φ C x Y)
    (hm : ∀ x, HasSum (g.liftP φ C x) 1)
    (hrows : ∀ g : Grid, g.Legal → N ≤ g.L → ∀ φ G, PlanePredictionBound g φ G a B →
      (∀ x, HasSum (g.liftP φ G x) 1) →
      (∀ x, Summable (fun Y => Real.exp (r*stepNorm (g.liftIndex x-Y))* |g.liftP φ G x Y|) ∧
        (∑' Y, Real.exp (r*stepNorm (g.liftIndex x-Y))* |g.liftP φ G x Y|) ≤ D) ∧
      ∀ z (f : Lattice → ℝ), HasSum f 0 →
        Summable (fun y => |f y| *Real.exp (r*stepNorm (y-z))) →
        (∀ Y, Summable (fun y => f y*g.liftP φ G y Y)) ∧
        Summable (fun Y => Real.exp (r*stepNorm (g.liftIndex z-Y))*
          |∑' y, f y*g.liftP φ G y Y|) ∧
        (∑' Y, Real.exp (r*stepNorm (g.liftIndex z-Y))* |∑' y, f y*g.liftP φ G y Y|) ≤
          D/g.L*(∑' y, |f y| *Real.exp (r*stepNorm (y-z)))) (ha : 0 < a) (hB : 0 < B) :
    Transport g (g.liftP φ C) r D (D/g.L) := by
  obtain ⟨hb, hz⟩ := hrows g hg hL φ C h hm
  refine ⟨hg, hr, hc, hm, (CutReferenceColumnSum.proof g hg hr φ C a B ha hB hc h hm).1,
    column_bound hg hr hc (by simpa only [Real.norm_eq_abs] using hb), ?_⟩
  intro z f hf hw
  have hw' : Summable (fun y => |f y| * Real.exp (r * stepNorm (y-z))) := by
    simpa only [Real.norm_eq_abs, ← show ∀ y, latticeDistance y z = (stepNorm (y-z) : ℝ)
      from fun _ => rfl, latticeDistance_comm z, mul_comm] using hw
  have hwEq (y : Lattice) : (stepNorm (y-z) : ℝ) = latticeDistance z y :=
    latticeDistance_comm y z
  simpa only [Real.norm_eq_abs, hwEq, blockDistance, latticeDistance, mul_comm] using
    (hz z f hf hw').2

end
end SigmaModel.GradReferenceWeights
