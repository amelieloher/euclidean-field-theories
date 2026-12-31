module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Paths
public import SigmaModel.Proofs.Grad.PositiveForms.Prediction

/-!
# Prediction and frame bounds for GradVelocityExpansion
P2:L3363,L3376. Signed row weights preserve the constant spin, and their
normalization error is quadratic in its chords.
-/

public section

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact GradPathEstimates

noncomputable section

variable {g : Grid} {d : ℕ}

private theorem hat_chord {n : ℕ} {p : Amb n} (hp : 0 < ‖p‖) :
    ‖hat p-p‖ = |‖p‖-1| := by
  rw [show hat p-p = (‖p‖⁻¹-1) • p by rw [hat, sub_smul, one_smul]]
  rw [norm_smul, Real.norm_eq_abs]
  have h := abs_mul (‖p‖⁻¹-1) ‖p‖
  rw [abs_of_nonneg (norm_nonneg p), sub_mul, inv_mul_cancel₀ hp.ne', one_mul, abs_sub_comm] at h
  exact h.symm

private theorem abs_norm_sub_one_of_sq {r A : ℝ} (hr : 0 ≤ r) (h : |r^2-1| ≤ A) :
    |r-1| ≤ A := by
  refine le_trans ?_ h
  rw [show r^2-1 = (r-1)*(r+1) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

private theorem prediction_height {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {a B S K l : ℝ} (hB : 0 ≤ B) (hK : K = B*S)
    (hsum : ∀ X : g.Y, ∑ Y, Real.exp (-(a/2)*siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) (x : g.X)
    (h : ∀ Y, ‖(V Y : Amb (d+1))-V (g.index x)‖^2 ≤ Real.exp ((a/2)*siteDist (g.index x) Y)*l^2)
    (hp : ‖g.predict D.φ D.incoming.K V x - (V (g.index x) : Amb (d+1))‖ ≤ K*l) :
    |‖g.predict D.φ D.incoming.K V x‖-1| ≤ (K+K^2)*l^2 := by
  let e : Amb (d+1) := V (g.index x)
  let p := g.predict D.φ D.incoming.K V x
  let P := g.P D.φ D.incoming.K x
  have he : ‖e‖ = 1 := Tools.spin_norm _
  have hspin (Y : g.Y) :
      ‖(V Y : Amb (d+1))-e‖^2 = 2 - 2 * inner ℝ e (V Y : Amb (d+1)) := by
    rw [norm_sub_sq_real, Tools.spin_norm, he, real_inner_comm (V Y : Amb (d+1)) e]
    ring
  have hlin : (∑ Y, P Y * ‖(V Y : Amb (d+1))-e‖^2) =
      2 - 2 * inner ℝ e p := by
    simp_rw [hspin, mul_sub, Finset.sum_sub_distrib, mul_comm (P _) 2, ← Finset.mul_sum]
    rw [show ∑ Y, P Y = 1 from hrow x, mul_one]
    simp only [p, Grid.predict, inner_sum, real_inner_smul_right]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y _
    ring
  have hsp := GradVelocityPositiveForms.prediction_apply hB hsum hP hrow x
    (sq_nonneg l) (fun Y => ‖(V Y : Amb (d+1))-e‖^2) (0 : ℝ) (fun Y => by
      rw [sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
      exact h Y)
  simp only [smul_eq_mul, sub_zero, Real.norm_eq_abs, ← hK] at hsp
  have hrel : ‖p‖^2-1 = ‖p-e‖^2 - (∑ Y, P Y * ‖(V Y : Amb (d+1))-e‖^2) := by
    rw [hlin, norm_sub_sq_real, he, real_inner_comm p e]
    ring
  apply abs_norm_sub_one_of_sq (norm_nonneg _)
  rw [hrel]
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hp 2
  change ‖p-e‖^2 ≤ (K*l)^2 at hh
  change |∑ Y, P Y * ‖(V Y : Amb (d+1))-e‖^2| ≤ K*l^2 at hsp
  calc _ ≤ (K*l)^2+K*l^2 := add_le_add hh hsp
       _ = _ := by ring

/-- Local controls from the coarse path and the prediction row. -/
structure FrameBounds (D : ConditionalData g d) (α K : ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X) : Prop where
  pole : ‖D.pred V x-(V (g.index x) : Amb (d+1))‖ ≤ K*localScale D α V x
  height : ‖D.pred V x-g.predict D.φ D.incoming.K V x‖ ≤ K*localScale D α V x^2
  dot : ‖dotT D V w x-w (g.index x)‖ ≤ K*gradU D α V w x
  frame : ‖frameVelocity D V w x-generator V w (g.index x)‖ ≤ K*gradU D α V w x

theorem frame_bounds (D : ConditionalData g d) {α a B S τ : ℝ}
    (hB : 0 ≤ B) (hS0 : 0 ≤ S)
    (hα : 0 ≤ α) (haa : 8*α ≤ a/2)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτα : τ ≤ α) (hb : 0 ≤ D.b)
    (hsum : ∀ X : g.Y, ∑ Y, Real.exp (-(a/2)*siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (V : Config g.Y (d+1)) (hV : V ∈ chart τ)
    (w : g.Y → Amb (d+1)) (hw : Tangent V w)
    (x : g.X) (hl₁ : localScale D α V x ≤ 1) (hp : 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    (hpT : ‖D.pred V x‖ = 1) :
    FrameBounds D α (100*(1+B*S)^2) V w x := by
  set l := localScale D α V x
  set U := gradU D α V w x
  set K := B*S
  let e : Amb (d+1) := V (g.index x)
  let u := w (g.index x)
  let h := generator V w (g.index x)
  let P := g.P D.φ D.incoming.K x
  let p := g.predict D.φ D.incoming.K V x
  let T := D.pred V x
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl' : edgeAverage α (ambientConfig V) (g.index x) ≤ l :=
    le_add_of_nonneg_left (Real.rpow_nonneg hb _)
  have hl : 0 ≤ l := (GradCoordinateMoments.edgeAverage_nonneg ..).trans hl'
  have hU : 0 ≤ U := by dsimp [U, gradU, gradB]; positivity
  have h3 : l*‖u‖ ≤ U := le_add_of_nonneg_left (bvar_nonneg α (g.index x))
  have hpath (Y : g.Y) := coarse_paths hτ hτ1 hα hτα hV hw (g.index x) Y hl' hl₁
  have hExp (k : ℝ) (hk : k ≤ a/2) (Y : g.Y) :
      Real.exp (k*siteDist (g.index x) Y) ≤ Real.exp ((a/2)*siteDist (g.index x) Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  have hVp : ‖p-e‖ ≤ K*l := GradVelocityPositiveForms.prediction_apply hB hsum hP hrow x hl
    _ e (fun Y => (hpath Y).1.trans (mul_le_mul_of_nonneg_right (hExp _ (by linarith) Y) hl))
  have hPp : 0 < ‖p‖ := by change 3/4 ≤ ‖p‖ at hp; linarith
  have hTa : ‖T-p‖ = |‖p‖-1| := hat_chord hPp
  have hTe : ‖T-e‖ ≤ 2*K*l := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ p _).trans ?_
    rw [hTa, ← show ‖e‖ = 1 from Tools.spin_norm _]
    linarith only [hVp, abs_norm_sub_norm_le p e]
  have htP : ‖T-p‖ ≤ (K+K^2)*l^2 := by
    rw [hTa]
    refine prediction_height hB rfl hsum hP hrow x (fun Y => ?_) hVp
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hpath Y).1 2
    rw [mul_pow, ← Real.exp_nat_mul] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg l))
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right haa (Nat.cast_nonneg (siteDist (g.index x) Y))]
  have hPw : ‖(∑ Y, P Y • w Y)-u‖ ≤ K*(4*U) :=
    GradVelocityPositiveForms.prediction_apply hB hsum hP hrow x (by positivity) _ u
      (fun Y => (hpath Y).2.1.trans (by
        change 4*Real.exp (4*α*siteDist (g.index x) Y)*U ≤ _
        calc
          _ = Real.exp (4*α*siteDist (g.index x) Y)*(4*U) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hExp (4*α) (by linarith) Y) (by positivity)))
  have hPh : ‖meanGenerator D V w x-h‖ ≤ K*(10*U) :=
    GradVelocityPositiveForms.prediction_apply hB hsum hP hrow x (by positivity) _ h
      (fun Y => (hpath Y).2.2.trans (by
        change 10*Real.exp (4*α*siteDist (g.index x) Y)*U ≤ _
        calc
          _ = Real.exp (4*α*siteDist (g.index x) Y)*(10*U) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hExp (4*α) (by linarith) Y) (by positivity)))
  have huT : ‖spinProj T u-u‖ ≤ ‖T-e‖*‖u‖ := by
    have hu : inner ℝ e u = 0 := hw _
    have hh : inner ℝ T u = inner ℝ (T-e) u := by rw [inner_sub_left, hu, sub_zero]
    rw [spinProj, sub_sub_cancel_left, norm_neg, norm_smul, hpT, mul_one, Real.norm_eq_abs, hh]
    exact abs_real_inner_le_norm _ _
  have hinv : ‖p‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hPp]
    change 3/4 ≤ ‖p‖ at hp
    linarith
  have hlin : ‖T-p‖ ≤ K*l := by
    rw [hTa, ← show ‖e‖ = 1 from Tools.spin_norm _]
    exact (abs_norm_sub_norm_le p e).trans hVp
  have hdot : ‖dotT D V w x-u‖ ≤ 14*K*U := by
    have heq : dotT D V w x-u =
        ‖p‖⁻¹ • spinProj T ((∑ Y, P Y • w Y)-u) +
          ‖p‖⁻¹ • (spinProj T u-u) + (‖p‖⁻¹-1) • u := by
      have hh := GradPathEstimates.proj_add T ((∑ Y, P Y • w Y)-u) u
      rw [sub_add_cancel] at hh
      change ‖p‖⁻¹ • spinProj T (∑ Y, P Y • w Y)-u = _
      rw [hh, sub_smul, one_smul, smul_add, smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p))]
    have hsc : |‖p‖⁻¹-1| ≤ 2*(K*l) := by
      rw [show ‖p‖⁻¹-1 = ‖p‖⁻¹*(1-‖p‖) by field_simp,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), abs_sub_comm, ← hTa]
      exact mul_le_mul hinv hlin (norm_nonneg _) (by norm_num)
    have h₁ := (norm_proj_le T _ hpT).trans hPw
    have h₂ := huT.trans (mul_le_mul_of_nonneg_right hTe (norm_nonneg u))
    calc _ ≤ 2*(K*(4*U)) + 2*(2*K*l*‖u‖) + 2*(K*l)*‖u‖ := by gcongr
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h3 hK]
  have hhu : h e = u := by
    have hu : inner ℝ u e = 0 := (real_inner_comm e u).trans (hw _)
    have he : ‖e‖ = 1 := Tools.spin_norm _
    change spinGenerator e u e = u
    rw [LocFreeMoment.spinGenerator_apply, hu, zero_smul, sub_zero,
      real_inner_self_eq_norm_sq, he, one_pow, one_smul]
  have hframe : ‖frameVelocity D V w x-h‖ ≤ 100*K*U := by
    have hh : dotT D V w x-meanGenerator D V w x T =
        (dotT D V w x-u) - h (T-e) - (meanGenerator D V w x-h) T := by
      simp only [map_sub, sub_apply, hhu]
      abel
    have hs : ‖dotT D V w x-meanGenerator D V w x T‖ ≤ 28*K*U := by
      rw [hh]
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      have hnorm : ‖h‖ ≤ 2*‖u‖ := by
        simpa only [h, generator, e, u, Tools.spin_norm, mul_one] using
          LocFreeMoment.spinGenerator_norm e u
      have hv := (h.le_opNorm (T-e)).trans
        (mul_le_mul hnorm hTe (norm_nonneg _) (by positivity))
      have hm := ((meanGenerator D V w x-h).le_opNorm T).trans_eq (by rw [hpT, mul_one])
      nlinarith only [hdot, hv, hm, hPh, mul_le_mul_of_nonneg_left h3 hK]
    rw [frameVelocity, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have hg := LocFreeMoment.spinGenerator_norm T (dotT D V w x-meanGenerator D V w x T)
    rw [hpT, mul_one] at hg
    nlinarith only [hPh, hg, hs, mul_nonneg hK hU]
  have hC : 100*K ≤ 100*(1+K)^2 := by nlinarith [sq_nonneg K]
  have hC₁ : 2*K ≤ 100*(1+K)^2 := by nlinarith [sq_nonneg K]
  have hC₂ : K+K^2 ≤ 100*(1+K)^2 := by nlinarith [sq_nonneg K]
  refine ⟨hTe.trans (mul_le_mul_of_nonneg_right hC₁ hl),
    htP.trans (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg l)), ?_,
    hframe.trans (mul_le_mul_of_nonneg_right hC hU)⟩
  exact hdot.trans (mul_le_mul_of_nonneg_right
    (show 14*K ≤ 100*(1+K)^2 by nlinarith [sq_nonneg K]) hU)

end
end SigmaModel.GradVelocityExpansion


