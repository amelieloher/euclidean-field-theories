module

public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Grad.PositiveForms.Prediction
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-!
# GradSourceBound, localization of the moving frames
P2:L3146–3149 and P2:L3162–3166. Subtract the rotation at the base block and
bound the resulting coarse tangent, the averaged rotation, and the fine frame velocity.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad Finset

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
variable {w : g.Y → Amb (d+1)}

theorem generator_skew {n : ℕ} (e v : Amb n) : Bg.SpinSkew (Bg.spinGenerator e v) := by
  intro u t
  simp only [Bg.spinGenerator, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u e, real_inner_comm u v]
  ring

theorem generator_apply (hw : Tangent V w) (Y : g.Y) : generator V w Y (V Y) = w Y := by
  simp [generator, Bg.spinGenerator, real_inner_comm (V Y : Amb (d+1)), hw Y]

theorem skew_inner_self {n : ℕ} {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A) (u : Amb n) :
    inner ℝ u (A u) = 0 := by
  have h := hA u u
  rw [real_inner_comm] at h
  linarith

private theorem spinProj_bound {n : ℕ} (T u : Amb n) (hT : ‖T‖ = 1) :
    ‖Bg.spinProj T u‖ ≤ 2 * ‖u‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, Real.norm_eq_abs]
  have h := abs_real_inner_le_norm T u
  rw [hT, one_mul] at h
  linarith

theorem frameDot_eq {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (x : g.X) (u : Amb d) :
    (gradVariation D V E w).frameDot x u = frameVelocity D V w x (E x u) := by
  obtain ⟨e, he⟩ := (hE x).2.1
  have hs : ∑ j : Fin d, u j • E x (EuclideanSpace.single j 1) = E x u := by
    simp only [he]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [← hs, map_sum]
  simp only [gradVariation, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_smul, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Absorb the length of the coarse telescoping path at a fixed positive rate. -/
theorem generator_control {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (X Y : g.Y) :
    ‖generator V w Y - generator V w X‖ ≤
      Real.exp ((α + δ) * siteDist X Y) * (δ⁻¹ * edgeAverage α (generator V w) X) := by
  have h := GradCoordinateMoments.norm_sub_le_edgeAverage hα (generator V w) X Y
  have hD : (siteDist X Y : ℝ) ≤ δ⁻¹ * Real.exp (δ * siteDist X Y) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    linarith only [Real.add_one_le_exp (δ * siteDist X Y)]
  have he := mul_nonneg (Real.exp_nonneg (α * siteDist X Y))
    (GradCoordinateMoments.edgeAverage_nonneg α (generator V w) X)
  refine h.trans ((mul_le_mul_of_nonneg_right hD he).trans_eq ?_)
  rw [add_mul, Real.exp_add]
  ring

/-- Averages and fine-frame velocities stay close to the generator at the parent block. -/
theorem local_generators {a B S α δ : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hα : 0 ≤ α) (hδ : 0 < δ) (ha : α + δ ≤ a/2)
    (hmass : ∀ X : g.Y, ∑ Y, Real.exp (-(a/2) * siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    (hT : ∀ x, ‖D.pred V x‖ = 1) (hw : Tangent V w) (x : g.X) :
    let H := generator V w (g.index x)
    let t := δ⁻¹ * edgeAverage α (generator V w) (g.index x)
    ‖meanGenerator D V w x - H‖ ≤ B*S*t ∧
      ‖frameVelocity D V w x - H‖ ≤ 9*B*S*t := by
  intro H t
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hδ.le) (GradCoordinateMoments.edgeAverage_nonneg ..)
  have hgen (Y : g.Y) :
      ‖generator V w Y - H‖ ≤ Real.exp ((a/2) * siteDist (g.index x) Y) * t :=
    (generator_control hα hδ V w (g.index x) Y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))) ht)
  have hM : ‖meanGenerator D V w x - H‖ ≤ B*S*t :=
    GradVelocityPositiveForms.prediction_apply hB hmass hP hrow x ht (generator V w) H hgen
  let u (Y : g.Y) := (generator V w Y - H) (V Y : Amb (d+1))
  have hu (Y : g.Y) : ‖u Y - 0‖ ≤ Real.exp ((a/2) * siteDist (g.index x) Y) * t := by
    rw [sub_zero]
    refine ((generator V w Y - H).le_opNorm _).trans ?_
    simpa [u] using hgen Y
  have hu' := GradVelocityPositiveForms.prediction_apply hB hmass hP hrow x ht u 0 hu
  rw [sub_zero] at hu'
  let p := g.predict D.φ D.incoming.K V x
  let T := D.pred V x
  have hpt : ‖p‖ • T = p :=
    smul_inv_smul₀ (by have := hpred x; linarith : ‖p‖ ≠ 0) p
  have hH : inner ℝ T (H T) = 0 := skew_inner_self (generator_skew _ _) T
  have hsum : ∑ Y, g.P D.φ D.incoming.K x Y • w Y =
      (∑ Y, g.P D.φ D.incoming.K x Y • u Y) + H p := by
    rw [show p = ∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1)) from rfl, map_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    rw [map_smul, ← smul_add]
    simp only [u, sub_apply, sub_add_cancel, generator_apply hw]
  have hproj (v : Amb (d+1)) :
      Bg.spinProj T (v + H p) = Bg.spinProj T v + ‖p‖ • H T := by
    nth_rw 1 [← hpt]
    rw [map_smul, Bg.spinProj, Bg.spinProj, inner_add_right, real_inner_smul_right, hH]
    simp only [mul_zero, add_zero]
    abel
  have hdot : dotT D V w x - H T =
      ‖p‖⁻¹ • Bg.spinProj T (∑ Y, g.P D.φ D.incoming.K x Y • u Y) := by
    unfold dotT
    rw [hsum, hproj, smul_add, inv_smul_smul₀ (by have := hpred x; linarith : ‖p‖ ≠ 0),
      add_sub_cancel_right]
  have hdn : ‖dotT D V w x - H T‖ ≤ (8/3) * (B*S*t) := by
    rw [hdot, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hi : ‖p‖⁻¹ ≤ 4/3 :=
      (inv_anti₀ (by norm_num) (hpred x)).trans (by norm_num)
    refine (mul_le_mul hi ((spinProj_bound _ _ (hT x)).trans
      (mul_le_mul_of_nonneg_left hu' zero_le_two)) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  let M := meanGenerator D V w x - H
  have hgap : ‖dotT D V w x - meanGenerator D V w x T‖ ≤ (8/3) * (B*S*t) + B*S*t := by
    rw [show dotT D V w x - meanGenerator D V w x T = (dotT D V w x - H T) - M T by
      simp only [M, sub_apply]; abel]
    exact (norm_sub_le _ _).trans (add_le_add hdn
      (((M.le_opNorm T).trans_eq (by rw [hT x, mul_one])).trans hM))
  refine ⟨hM, ?_⟩
  rw [frameVelocity, add_sub_right_comm]
  have hg := LocFreeMoment.spinGenerator_norm T (dotT D V w x - meanGenerator D V w x T)
  rw [hT x, mul_one] at hg
  refine (norm_add_le _ _).trans ((add_le_add hM
    (hg.trans (mul_le_mul_of_nonneg_left hgap zero_le_two))).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hB hS) ht]

theorem shifted_frame {a B S η : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hη : 0 < η) (ha : 4*η ≤ a)
    (hmass : ∀ X : g.Y, ∑ Y, Real.exp (-(a/2) * siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    (hT : ∀ x, ‖D.pred V x‖ = 1) (hw : Tangent V w) (x y : g.X) :
    ‖frameVelocity D V w y - generator V w (g.index x)‖ ≤
      ((9*B*S+1)*η⁻¹) * Real.exp (2*η*siteDist (g.index x) (g.index y)) *
        edgeAverage η (generator V w) (g.index x) := by
  let X := g.index x
  let Y := g.index y
  let H := generator V w
  let t := edgeAverage η H X
  let s := (siteDist X Y : ℝ)
  have ht : 0 ≤ t := GradCoordinateMoments.edgeAverage_nonneg ..
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hg := (local_generators hB hS hη.le hη (by linarith only [ha])
    hmass hP hrow hpred hT hw y).2
  have hshift := GradCoordinateMoments.edgeAverage_shift hη.le H X Y
  have hgen := generator_control hη.le hη V w X Y
  rw [show η + η = 2*η by ring] at hgen
  have he : frameVelocity D V w y - H X = (frameVelocity D V w y-H Y) + (H Y-H X) := by
    abel
  change ‖frameVelocity D V w y - H X‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hg hgen).trans ?_)
  have hh : edgeAverage η H Y ≤ Real.exp (2*η*s)*t :=
    hshift.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hη.le hs])) ht)
  have hhh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hη.le))
    (show 0 ≤ 9*B*S by positivity)
  change 9*B*S*(η⁻¹*edgeAverage η H Y) + Real.exp (2*η*s)*(η⁻¹*t) ≤
    ((9*B*S+1)*η⁻¹)*Real.exp (2*η*s)*t
  calc
    _ ≤ 9*B*S*(η⁻¹*(Real.exp (2*η*s)*t)) + Real.exp (2*η*s)*(η⁻¹*t) :=
      add_le_add hhh le_rfl
    _ = _ := by ring

end

end SigmaModel.GradSourceBound

