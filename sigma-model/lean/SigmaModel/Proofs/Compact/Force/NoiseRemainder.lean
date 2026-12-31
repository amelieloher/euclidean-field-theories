module

public import SigmaModel.Proofs.Compact.Force.NoiseBounds

/-!
# Force and Hessian of the local normalized-mean correction (P2:L1040–1047)
-/

public section

open ContinuousLinearMap

namespace SigmaModel.CompactForce

open Compact

noncomputable section

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {T : Config g.X n} {V : Config g.Y n}
  {τ B η : ℝ}

theorem noiseCorrection_ball_smooth (u : ℝ × ℝ)
    (hu : ‖u‖ ≤ 1 / 2) : ContDiffAt ℝ 2 noiseCorrection u := by
  apply noiseCorrection_smooth
  have h : |u.1| ≤ ‖u‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  linarith [le_abs_self u.1]

theorem noiseCorrection_uniform :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M * ‖u‖ ∧ ‖fderiv ℝ (fderiv ℝ noiseCorrection) u‖ ≤ M := by
  obtain ⟨M, hM, hm⟩ := smooth_gradient_bound (r := 1 / 2) (by norm_num)
    (fun u hu => noiseCorrection_ball_smooth u
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu))
    noiseCorrection_zero
  exact ⟨M, hM, fun u hu => hm u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)⟩

@[expose] def noiseRemainder (T : Config g.X n) (φ : ℝ → ℝ) (V : Config g.Y n) :
    TangentCoords T → ℝ :=
  fun z => ∑ Y, noiseCorrection (meanDefects (V Y : Amb n) (graphMean T φ Y) z)

theorem noiseRemainder_smooth (H : NoiseData g φ T V τ B)
    (hs : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    ContDiffAt ℝ 2 (noiseRemainder T φ V) z := by
  unfold noiseRemainder
  apply ContDiffAt.sum
  intro Y _
  exact (noiseCorrection_ball_smooth _ ((meanDefects_value H z hz Y).trans hs)).comp z
    (meanDefects_smooth _ _ _ (graphMean_smooth z (fun i => by linarith [hz i, H.τ_le]) Y))

theorem noiseRemainder_force (H : NoiseData g φ T V τ B)
    (hs : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2)
    {M : ℝ} (hM : 0 < M) (hcoeff : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M * ‖u‖)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (noiseRemainder T φ V) z (Pi.single x v)| ≤
      M * (B + 1) ^ 2 * (4 * B + 4) * τ ^ 3 := by
  have ht := H.τ_pos
  have hB := H.B_ge
  have hzs (x : g.X) : ‖z x‖ < 1 := by linarith [hz x, H.τ_le]
  let F (Y : g.Y) := meanDefects (V Y : Amb n) (graphMean T φ Y)
  have hf (Y : g.Y) : ContDiffAt ℝ 2 (F Y) z :=
    meanDefects_smooth _ _ _ (graphMean_smooth z hzs Y)
  have hg (Y : g.Y) : ContDiffAt ℝ 2 noiseCorrection (F Y z) :=
    noiseCorrection_ball_smooth _ ((meanDefects_value H z hz Y).trans hs)
  have hcomp (Y : g.Y) : ContDiffAt ℝ 2 (noiseCorrection ∘ F Y) z := (hg Y).comp z (hf Y)
  unfold noiseRemainder
  change |fderiv ℝ (fun z => ∑ Y, (noiseCorrection ∘ F Y) z) z (Pi.single x v)| ≤ _
  rw [fderiv_fun_sum (fun Y _ => (hcomp Y).differentiableAt (by decide)), sum_apply]
  rw [Finset.sum_eq_single (g.index x)]
  · rw [fderiv_comp z ((hg _).differentiableAt (by decide))
      ((hf _).differentiableAt (by decide)), comp_apply, ← Real.norm_eq_abs]
    have h := (fderiv ℝ noiseCorrection (F (g.index x) z)).le_opNorm
      (fderiv ℝ (F (g.index x)) z (Pi.single x v))
    refine h.trans ?_
    have hv₁ := meanDefects_value H z hz (g.index x)
    have hv₂ := meanDefects_first_bound H z hz (g.index x) x v hv
    have hc := hcoeff (F (g.index x) z) (hv₁.trans hs)
    have hc' := hc.trans (mul_le_mul_of_nonneg_left hv₁ hM.le)
    have h' := mul_le_mul hc' hv₂ (norm_nonneg _) (by positivity)
    exact h'.trans_eq (by ring)
  · intro Y _ hY
    rw [fderiv_comp z ((hg Y).differentiableAt (by decide))
      ((hf Y).differentiableAt (by decide)), comp_apply]
    change fderiv ℝ noiseCorrection (F Y z)
      (fderiv ℝ (meanDefects (V Y : Amb n) (graphMean T φ Y)) z (Pi.single x v)) = 0
    rw [meanDefects_first_zero z hzs Y x v hY.symm, map_zero]
  · simp

theorem noiseRemainder_hessian (H : NoiseData g φ T V τ B)
    (hs : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2)
    {M : ℝ} (hM : 0 < M) (hcoeff : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M * ‖u‖ ∧ ‖fderiv ℝ (fderiv ℝ noiseCorrection) u‖ ≤ M)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (noiseRemainder T φ V) z ![Pi.single x v, Pi.single y w]| ≤
      M * ((4 * B + 4) ^ 2 + 16 * (B + 1) ^ 2) * τ ^ 2 *
        Real.exp (-η * siteDist (g.index x) (g.index y)) := by
  have ht := H.τ_pos
  have hB := H.B_ge
  have hz' (x : g.X) : ‖z x‖ ≤ 1 / 2 := by linarith [hz x, H.τ_le]
  have hzs (x : g.X) : ‖z x‖ < 1 := (hz' x).trans_lt (by norm_num)
  let F (Y : g.Y) := meanDefects (V Y : Amb n) (graphMean T φ Y)
  have hf (Y : g.Y) : ContDiffAt ℝ 2 (F Y) z :=
    meanDefects_smooth _ _ _ (graphMean_smooth z hzs Y)
  have hg (Y : g.Y) : ContDiffAt ℝ 2 noiseCorrection (F Y z) :=
    noiseCorrection_ball_smooth _ ((meanDefects_value H z hz Y).trans hs)
  have hcomp (Y : g.Y) : ContDiffAt ℝ 2 (noiseCorrection ∘ F Y) z := (hg Y).comp z (hf Y)
  unfold noiseRemainder
  change |iteratedFDeriv ℝ 2 (fun z => ∑ Y, (noiseCorrection ∘ F Y) z) z
    ![Pi.single x v, Pi.single y w]| ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun Y _ => hcomp Y),
    sum_apply]
  have hzero (Y : g.Y) (hx : g.index x ≠ Y ∨ g.index y ≠ Y) :
      iteratedFDeriv ℝ 2 (noiseCorrection ∘ F Y) z ![Pi.single x v, Pi.single y w] = 0 := by
    rw [second_comp_apply (hf Y) (hg Y)]
    have h₀ : iteratedFDeriv ℝ 2 (F Y) z ![Pi.single x v, Pi.single y w] = 0 :=
      meanDefects_second_zero z hz' Y x y v w hv hw hx
    rw [h₀, map_zero, add_zero]
    rcases hx with hx | hy
    · have he : fderiv ℝ (F Y) z (Pi.single x v) = 0 :=
        meanDefects_first_zero z hzs Y x v hx
      rw [he]
      exact ContinuousMultilinearMap.map_coord_zero _ 0 (by simp)
    · have he : fderiv ℝ (F Y) z (Pi.single y w) = 0 :=
        meanDefects_first_zero z hzs Y y w hy
      rw [he]
      exact ContinuousMultilinearMap.map_coord_zero _ 1 (by simp)
  rw [Finset.sum_eq_single (g.index x)]
  · by_cases he : g.index x = g.index y
    · rw [he]
      simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
        Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      rw [second_comp_apply (hf _) (hg _)]
      have hval := meanDefects_value H z hz (g.index y)
      obtain ⟨hc₁, hc₂⟩ := hcoeff (F (g.index y) z) (hval.trans hs)
      have h₁ := meanDefects_first_bound H z hz (g.index y) x v hv
      have h₂ := meanDefects_first_bound H z hz (g.index y) y w hw
      have h₃ := meanDefects_second_bound H z hz (g.index y) x y v w hv hw
      have h₄ := second_apply_bound (f := noiseCorrection) (F (g.index y) z)
        (fderiv ℝ (F (g.index y)) z (Pi.single x v))
        (fderiv ℝ (F (g.index y)) z (Pi.single y w))
      have h₅ := (fderiv ℝ noiseCorrection (F (g.index y) z)).le_opNorm
        (iteratedFDeriv ℝ 2 (F (g.index y)) z ![Pi.single x v, Pi.single y w])
      rw [Real.norm_eq_abs] at h₅
      refine (abs_add_le _ _).trans ?_
      have hs₁ := mul_le_mul (mul_le_mul hc₂ h₁ (norm_nonneg _) hM.le) h₂
        (norm_nonneg _) (by positivity : 0 ≤ M * ((4 * B + 4) * τ))
      have hs₂ := mul_le_mul (hc₁.trans (mul_le_mul_of_nonneg_left hval hM.le)) h₃
        (norm_nonneg _) (by positivity)
      exact (add_le_add (h₄.trans hs₁) (h₅.trans hs₂)).trans_eq (by ring)
    · rw [hzero _ (Or.inr (Ne.symm he))]
      simp only [abs_zero]
      positivity
  · intro Y _ hY
    exact hzero Y (Or.inl hY.symm)
  · simp

end
end SigmaModel.CompactForce
