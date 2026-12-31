module

public import SigmaModel.Proofs.Pred.Matrices.PlaneBound
public import SigmaModel.Statements.Pred.MatrixFacts
import SigmaModel.Proofs.Tools.EdgeSide.KernelDifference
import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-!
# Localized plane resolvent estimate for `GradStripSigma` (P2:L3285–3290)

The size of the estimate depends on the covariance decay and the localized
precision difference. Absolute precision summability is used in the identity.
-/

public section

namespace SigmaModel.GradStripSigma

open SigmaModel.Pred ObsFold PredMatrices Tools.EdgeSide

/-- The plane resolvent with absolute summability of rows and columns. -/
theorem plane_resolvent_of_absBound {A A' C C' : Lattice → Lattice → ℝ}
    (hA : AbsBound A) (hA' : AbsBound A') (hC : AbsBound C) (hC' : AbsBound C')
    (hi : IsPlaneInverse A C) (hi' : IsPlaneInverse A' C') :
    (fun x y => C x y - C' x y) = kerMul (kerMul C (fun x y => A' x y - A x y)) C' := by
  have h₁ : kerMul C A = kerOne := funext fun x => funext fun y => (hi x y).2.tsum_eq
  have h₂ : kerMul A' C' = kerOne := funext fun x => funext fun y => (hi' x y).1.tsum_eq
  rw [← kerMul_sub_right hC hA' hA, ← kerMul_sub_left (hC.mul hA').2 (hC.mul hA).2 hC',
    kerMul_assoc hC hA' hC', h₁, h₂, kerMul_one_left, kerMul_one_right]

private theorem exp_linear_row (t : ℝ) (ht : 0 < t) (z : Lattice) :
    HasSum (fun y : Lattice => (1+(stepNorm (z-y) : ℝ))^2 * Real.exp (-t*stepNorm (z-y)))
      (∑' y : Lattice, (1+(stepNorm y : ℝ))^2 * Real.exp (-t*stepNorm y)) :=
  (Equiv.subLeft z).hasSum_iff.mpr (ShortestLift.summable_stepNorm_poly_exp ht).hasSum

/-- A localized row bound on the precision difference yields the corresponding
covariance estimate about the same anchor. -/
theorem localized_resolvent {t M : ℝ} (ht : 0 < t) (hM : 0 < M) :
    ∃ H : ℝ, 0 < H ∧ ∀ A A' C C' : Lattice → Lattice → ℝ,
      AbsBound A → AbsBound A' →
      IsPlaneInverse A C → IsPlaneInverse A' C' →
      (∀ x y, |C x y| ≤ M*Real.exp (-t*stepNorm (x-y)) ∧
        |C' x y| ≤ M*Real.exp (-t*stepNorm (x-y))) →
      ∀ (x : Lattice) (ε : ℝ), 0 ≤ ε →
      (∀ z, (∑' w, |A' z w-A z w|) ≤ ε*(1+stepNorm (x-z))) →
      ∀ u v, |C u v-C' u v| ≤ H*ε*(1+stepNorm (x-u)) := by
  let S := ∑' y : Lattice, (1+(stepNorm y : ℝ))^2 * Real.exp (-t*stepNorm y)
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨1+M^2*S, by positivity, ?_⟩
  intro A A' C C' hA hA' hi hi' hc x ε hε hd u v
  have hC := absBound_of_exp ht hM.le (fun x y => (hc x y).1)
  have hC' := absBound_of_exp ht hM.le (fun x y => (hc x y).2)
  let E := fun z w => A' z w-A z w
  have hn : AbsBound (fun x y => -A x y) := by
    obtain ⟨r,c,hr,hc,ha⟩ := hA
    exact ⟨r,c,hr,hc,by simpa only [Bg.KernelBound, norm_neg] using ha⟩
  have hE : AbsBound E := by simpa only [E, sub_eq_add_neg] using hA'.add hn
  have hres := plane_resolvent_of_absBound hA hA' hC hC' hi hi'
  have hentry := congrFun (congrFun hres u) v
  change C u v-C' u v = kerMul (kerMul C E) C' u v at hentry
  rw [hentry, kerMul_assoc hC hE hC']
  have hh (z : Lattice) : |kerMul E C' z v| ≤ M*ε*(1+stepNorm (x-z)) := by
    have hEz : Summable (fun w => |E z w|) := by
      simpa only [Real.norm_eq_abs] using hE.row z
    have hsup (w : Lattice) : |C' w v| ≤ M :=
      (hc w v).2.trans (mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _))))
    have hl (w : Lattice) : |E z w*C' w v| ≤ M*|E z w| := by
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hsup w) (abs_nonneg _)
    have hs := (hEz.mul_left M).of_nonneg_of_le (fun _ => abs_nonneg _) hl
    calc
      _ ≤ ∑' w, |E z w*C' w v| := by
        simpa only [kerMul, Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun w => E z w*C' w v) (by simpa only [Real.norm_eq_abs] using hs)
      _ ≤ ∑' w, M*|E z w| := hs.tsum_le_tsum hl (hEz.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hd z) hM.le
  let B := M^2*ε*(1+stepNorm (x-u))
  let f (z : Lattice) := C u z*kerMul E C' z v
  let w (z : Lattice) := (1 + (stepNorm (u-z) : ℝ))^2*Real.exp (-t*stepNorm (u-z))
  have hf (z : Lattice) : |f z| ≤ B*w z := by
    have htri := ObsLoads.stepNorm_add_le (x-u) (u-z)
    rw [sub_add_sub_cancel] at htri
    have htri' : (stepNorm (x-z) : ℝ) ≤ stepNorm (x-u) + stepNorm (u-z) := by
      exact_mod_cast htri
    have hpoly : 1+(stepNorm (x-z) : ℝ) ≤
        (1+(stepNorm (x-u) : ℝ))*(1+(stepNorm (u-z) : ℝ))^2 := by
      have hx : (0:ℝ) ≤ stepNorm (x-u) := by positivity
      have hu : (0:ℝ) ≤ stepNorm (u-z) := by positivity
      trans (1+(stepNorm (x-u) : ℝ))*(1+(stepNorm (u-z) : ℝ))
      · nlinarith [mul_nonneg hx hu]
      · gcongr
        nlinarith
    dsimp only [f]
    rw [abs_mul]
    refine (mul_le_mul (hc u z).1 (hh z) (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = (M^2*ε*Real.exp (-t*stepNorm (u-z)))*(1+stepNorm (x-z)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by dsimp [B,w]; ring)
  have hw : HasSum w S := exp_linear_row t ht u
  have hs := (hw.mul_left B).summable.of_nonneg_of_le (fun _ => abs_nonneg _) hf
  change |∑' z, f z| ≤ _
  calc
    _ ≤ ∑' z, |f z| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f)
        (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ ∑' z, B*w z := hs.tsum_le_tsum hf (hw.mul_left _).summable
    _ = (M^2*S)*ε*(1+stepNorm (x-u)) := by rw [(hw.mul_left B).tsum_eq]; dsimp [B]; ring
    _ ≤ _ := by gcongr; linarith

end SigmaModel.GradStripSigma

