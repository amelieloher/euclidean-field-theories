module

public import SigmaModel.Proofs.Geom.Profile.Common
public import SigmaModel.Proofs.Geom.Profile.Family
public import SigmaModel.Proofs.Geom.Profile.SectionJets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! InsertionProfileRegular, P2:L3978, P2:L4131–4144 and P2:L4511–4514.
Bounds at unit scale follow from compactness of the linear charts and of the support. -/

public section

namespace SigmaModel
namespace ProfileAux

private noncomputable def unitProfile (ψ : ℝ → ℝ) (D : ℝ) (p : Chart × E2) : Amb 3 :=
  let u := p.1 p.2
  let a := ψ (‖p.2‖ / D)
  let d := ‖u‖ ^ 2 + a ^ 2
  WithLp.toLp 2 ![2 * a * u 0 / d, -2 * a * u 1 / d, (‖u‖ ^ 2 - a ^ 2) / d]

private theorem unitProfile_eq (ψ : ℝ → ℝ) (D : ℝ) (A : E2 ≃L[ℝ] E2) :
    (fun x => unitProfile ψ D (A.toContinuousLinearMap, x)) =
      insertionProfile ψ D 1 A := by
  funext x
  simp [unitProfile, insertionProfile]

private theorem unitProfile_smooth {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {K D : ℝ} {B : Chart} (hB : B ∈ charts K) (x : E2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (unitProfile ψ D) (B, x) := by
  have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : Chart × E2 => p.1 p.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have ha : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : Chart × E2 => ψ (‖p.2‖ / D)) :=
    (cutoff_smooth hψ).comp contDiff_snd
  have hd : 0 < ‖B x‖ ^ 2 + ψ (‖x‖ / D) ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, hψ.2.2.1 0 zero_le_one]
    · have hBx : B x ≠ 0 := by
        intro h
        have h' := chart_lower hB x
        rw [h, norm_zero, mul_zero] at h'
        exact hx (norm_le_zero_iff.mp h')
      have := norm_pos_iff.mpr hBx
      positivity
  have hc i := contDiff_euclidean.mp hu i
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul ha).mul (hc 0)).contDiffAt.div
      ((hu.norm_sq ℝ).add (ha.pow 2)).contDiffAt hd.ne'
  · exact ((contDiff_const.mul ha).mul (hc 1)).contDiffAt.div
      ((hu.norm_sq ℝ).add (ha.pow 2)).contDiffAt hd.ne'
  · exact ((hu.norm_sq ℝ).sub (ha.pow 2)).contDiffAt.div
      ((hu.norm_sq ℝ).add (ha.pow 2)).contDiffAt hd.ne'

private theorem unitProfile_bounded {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {K D : ℝ} (hD : 1 ≤ D) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : E2 ≃L[ℝ] E2, A.toContinuousLinearMap ∈ charts K →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x : E2,
        ‖iteratedFDeriv ℝ k (insertionProfile ψ D 1 A) x‖ ≤ M := by
  let S := charts K ×ˢ Metric.closedBall (0 : E2) (2 * D)
  have hS : IsCompact S := (charts_compact K).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM, hjet⟩ := LiftFlatScore.JetAt.compact (r := 3) hS
    (fun p hp => (unitProfile_smooth hψ hp.1 p.2).of_le (by simp))
  refine ⟨M, by linarith, ?_⟩
  intro A hA k hk hk3 x
  by_cases hx : ‖x‖ ≤ 2 * D
  · rw [← unitProfile_eq]
    apply (norm_section_jet_le ((unitProfile_smooth hψ hA x).of_le (by simp))).trans
    exact (hjet (A.toContinuousLinearMap, x) ⟨hA, by simpa using hx⟩).norm_le k hk3
  · have he : insertionProfile ψ D 1 A =ᶠ[nhds x]
        fun _ => EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 := by
      have hn : ∀ᶠ y : E2 in nhds x, 2 * D < ‖y‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (lt_of_not_ge hx)
      filter_upwards [hn] with y hy
      have hzero := hψ.2.2.2 _ ((le_div_iff₀ (by linarith : 0 < D)).2 hy.le)
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
      have hAy : ‖A y‖ ≠ 0 := by simpa using hy0
      ext i
      fin_cases i <;> simp [insertionProfile, hzero, hAy]
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, norm_zero]
    linarith

private theorem scale_eq (ψ : ℝ → ℝ) (D t : ℝ) (ht : 0 < t)
    (A : E2 ≃L[ℝ] E2) :
    insertionProfile ψ (D * t) t A =
      fun x => insertionProfile ψ D 1 A (t⁻¹ • x) := by
  funext x
  rw [profile_coord_scale ψ (D * t) t t ht A x, mul_div_cancel_right₀ _ ht.ne',
    div_self ht.ne']

private theorem scale_speed {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {K D M : ℝ} (hD : 1 ≤ D) (hM : 0 < M)
    {A : E2 ≃L[ℝ] E2} (hA : A.toContinuousLinearMap ∈ charts K)
    (hb : ∀ x : E2, ‖fderiv ℝ (insertionProfile ψ D 1 A) x‖ ≤ M)
    {t : ℝ} (ht : 0 < t) (x : E2) :
    ‖deriv (fun s => insertionProfile ψ (D * s) s A x) t‖ ≤ (2 * D * M) / t := by
  let q := insertionProfile ψ D 1 A
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) q := by
    rw [show q = (fun y => unitProfile ψ D (A.toContinuousLinearMap, y)) from
      (unitProfile_eq ψ D A).symm]
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (unitProfile_smooth hψ hA y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun s => insertionProfile ψ (D * s) s A x) =ᶠ[nhds t]
      fun s => q (s⁻¹ • x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrFun (scale_eq ψ D s hs A) x
  by_cases hx : ‖x‖ ≤ 2 * D * t
  · have hd := ((hasDerivAt_id t).inv ht.ne').smul_const x
    have hh := ((hs.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := t⁻¹ • x)).comp_hasDerivAt t hd
    have hh' := hh.congr_of_eventuallyEq he
    rw [hh'.deriv]
    calc
      _ ≤ ‖fderiv ℝ q (t⁻¹ • x)‖ * ‖(-1 / t ^ 2 : ℝ) • x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖(-1 / t ^ 2 : ℝ) • x‖ :=
        mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
      _ ≤ 2 * D * M / t := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
          abs_of_nonneg (sq_nonneg t)]
        apply (le_div_iff₀ ht).2
        calc
          _ = M * ‖x‖ / t := by field_simp
          _ ≤ 2 * D * M := by
            apply (div_le_iff₀ ht).2
            nlinarith [mul_le_mul_of_nonneg_left hx hM.le]
  · have hn : ∀ᶠ s : ℝ in nhds t, 2 * D * s < ‖x‖ :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt_const (lt_of_not_ge hx)
    have hev : (fun s => insertionProfile ψ (D * s) s A x) =ᶠ[nhds t]
        fun _ => EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 := by
      filter_upwards [hn, Ioi_mem_nhds ht] with s hs hs0
      have hR : 0 < D * s := mul_pos (by linarith) hs0
      have hz := hψ.2.2.2 (‖x‖ / (D * s)) ((le_div_iff₀ hR).2 (by linarith))
      have hx0 : x ≠ 0 := by rintro rfl; simp at hs; nlinarith
      have hAx : ‖A x‖ ≠ 0 := by simpa using hx0
      ext i
      fin_cases i <;> simp [insertionProfile, hz, hAx]
    rw [hev.deriv_eq, deriv_const, norm_zero]
    positivity

end ProfileAux

open ProfileAux

theorem InsertionProfileRegular.proof : InsertionProfileRegular.Stmt := by
  intro ψ hψ K hK D hD
  obtain ⟨M, hM, hb⟩ := unitProfile_bounded hψ (K := K) hD
  refine ⟨M + 2 * D * M, by positivity, ?_⟩
  intro A hA hInv
  have hchart := chart_mem hA hInv
  have hf := InsertionProfileFamily.proof ψ hψ (Set.Ioi 0) isOpen_Ioi
    (fun s => D * s) id (fun _ => A) (contDiff_const.mul contDiff_id).contDiffOn
    contDiff_id.contDiffOn contDiff_const.contDiffOn
    (fun s hs => mul_pos (by linarith) hs)
  have hsmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun p : ℝ × E2 => insertionProfile ψ (D * p.1) p.1 A p.2) {p | 0 < p.1} :=
    hf.1.mono fun _ hp => ⟨hp, Or.inl hp⟩
  refine ⟨hsmooth, fun t ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact (hf.2 t ht x).1 (Or.inl ht)
  · intro x hx
    exact (hf.2 t ht x).2 (by linarith)
  · intro k hk hk3 x
    rw [scale_eq ψ D t ht A]
    have hs : ContDiff ℝ k (insertionProfile ψ D 1 A) := by
      rw [← unitProfile_eq, contDiff_iff_contDiffAt]
      intro y
      exact ((unitProfile_smooth hψ hchart y).of_le (by simp)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    rw [iteratedFDeriv_comp_const_smul t⁻¹ hs, norm_smul, Real.norm_eq_abs,
      abs_pow, abs_of_pos (inv_pos.mpr ht), inv_pow]
    rw [← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (hb A hchart k hk hk3 _).trans (by nlinarith)
  · intro x
    have hfirst (y : E2) : ‖fderiv ℝ (insertionProfile ψ D 1 A) y‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]
      exact hb A hchart 1 le_rfl (by decide) y
    exact (scale_speed hψ hD hM hchart hfirst ht x).trans
      (div_le_div_of_nonneg_right (by linarith) ht.le)

end SigmaModel
