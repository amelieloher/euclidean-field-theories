module

public import SigmaModel.Proofs.Del.SampleJoin.ShrinkSample
public import SigmaModel.Proofs.Del.SampleJoin.LogScale
public import SigmaModel.Proofs.Del.SampleJoin.Arc

/-!
# The shrinking arc for DelSampleJoin

The nodal profile varies Lipschitzly in log scale, which gives the required
maximum angular length, P2:L4511–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

theorem profile_shrink_arc {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (R : ℕ) [NeZero R], ∀ {s S : ℝ}, 0 < s → s ≤ S →
      ∀ {p : Site R R} {P Pflat : Finset (Site R R)}, Pflat ⊆ P →
      ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Spins R 3),
      (∀ x ∈ Pflat, (q x : Amb 3) = O (EuclideanSpace.single 2 1)) →
      (∀ x ∉ Pflat, 2 * (D * S) ≤ ‖faceOffset p x‖) →
      ∀ {t : Tests} {E : Spins R 3 → ℝ} {height δ : ℝ},
      (∀ u ∈ Set.Icc s S, marginAt t P δ (profileSample ψ D u p A O q) ∧
        E (profileSample ψ D u p A O q) ≤ height) →
      compactArc t P E height δ (Real.pi / 2 * (C * |Real.log s - Real.log S| + 1))
        (profileSample ψ D S p A O q) (profileSample ψ D s p A O q) := by
  obtain ⟨C, hC, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  refine ⟨C, hC, ?_⟩
  intro R _ s S hs hsS p P Pflat hP A O q hflat hout t E height δ hdata
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hS := hs.trans_le hsS
  obtain ⟨hsmooth, hbnds⟩ :=
    hreg A.toContinuousLinearEquiv A.toLinearIsometry.norm_toContinuousLinearMap_le
      A.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  let logTime := fun u : ℝ => Real.log S + u * (Real.log s - Real.log S)
  let scale := fun u => Real.exp (logTime u)
  have hscale₀ : scale 0 = S := by simp [scale, logTime, Real.exp_log hS]
  have hscale₁ : scale 1 = s := by
    have he : logTime 1 = Real.log s := by dsimp [logTime]; ring
    exact (congrArg Real.exp he).trans (Real.exp_log hs)
  have hscale (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : scale u ∈ Set.Icc s S := by
    have hlog := Real.log_le_log hs hsS
    rw [← Real.exp_log hs, ← Real.exp_log hS]
    exact ⟨Real.exp_le_exp.mpr (by
      dsimp [logTime]; nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hlog)]),
      Real.exp_le_exp.mpr (by
        have hmul := mul_nonpos_of_nonneg_of_nonpos hu.1 (sub_nonpos.mpr hlog)
        dsimp [logTime]
        linarith only [hmul])⟩
  have hC' : 0 ≤ C * |Real.log s - Real.log S| := mul_nonneg hC.le (abs_nonneg _)
  have harc := compactArc_of_chordSpeed (v := fun u => profileSample ψ D (scale u) p A O q)
    (show 0 < C * |Real.log s - Real.log S| + 1 by linarith)
    (t := t) (P := P) (E := E) (height := height) (δ := δ)
  rw [hscale₀, hscale₁] at harc
  apply harc
  · intro u hu
    refine ⟨fun x hx => ?_, hdata _ (hscale u hu)⟩
    have houtside := hout x (fun h => hx (hP h))
    rw [profileSample_apply_off houtside]
    exact (profileSample_apply_off ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hscale u hu).2 hD₀) (by norm_num)).trans houtside)).symm
  · intro u hu v hv x
    by_cases hx : x ∈ Pflat
    · have he (a : ℝ) :
          (profileSample ψ D (scale a) p A O q x : Amb 3) =
            O (insertionProfile ψ (D * scale a) (scale a) A.toContinuousLinearEquiv
              (faceOffset p x)) :=
        profileSample_apply_flat (hflat x hx) ((hbnds _ (Real.exp_pos _)).1 _)
          (fun h => (hbnds _ (Real.exp_pos _)).2.1 _ (by linarith only [h]))
      rw [he, he, ← map_sub, O.norm_map]
      let f : ℝ → Amb 3 := fun t => insertionProfile ψ (D * t) t A.toContinuousLinearEquiv
        (faceOffset p x)
      have hf (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ f t := by
        have hAt := (hsmooth (t, faceOffset p x) ht).contDiffAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
        change DifferentiableAt ℝ
          ((fun p : ℝ × E2 => insertionProfile ψ (D * p.1) p.1 A.toContinuousLinearEquiv p.2) ∘
            fun u : ℝ => (u, faceOffset p x)) t
        exact (hAt.differentiableAt (by simp)).comp t (differentiableAt_id.prodMk
          (differentiableAt_const (faceOffset p x)))
      have hbound (a : ℝ) (ha : 0 < a) : ‖deriv f a‖ ≤ C / a :=
        (hbnds a ha).2.2.2 _
      exact (norm_sub_le_log_scale (s := logTime u) (t := logTime v) hf hbound).trans (by
        have he : logTime u - logTime v = (u - v) * (Real.log s - Real.log S) := by
          dsimp [logTime]
          ring
        rw [he, abs_mul]
        nlinarith only [hC', abs_nonneg (u - v)])
    · have he (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : profileSample ψ D (scale a) p A O q x = q x :=
        profileSample_apply_off ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hscale a ha).2 hD₀) (by norm_num)).trans (hout x hx))
      rw [he u hu, he v hv, sub_self, norm_zero]
      positivity

end SigmaModel.DelSampleJoin
