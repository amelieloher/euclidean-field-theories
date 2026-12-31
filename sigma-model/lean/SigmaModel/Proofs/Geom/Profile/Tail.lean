module

public import SigmaModel.Proofs.Geom.Profile.Common
public import SigmaModel.Proofs.Geom.Profile.SectionJets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! InsertionProfileTail, P2:L4131–4135 and P2:L4334.
Factor out the scale-to-radius ratio from the difference with the north pole. -/

public section

namespace SigmaModel
namespace ProfileAux

private abbrev TailParam := Chart × ℝ × ℝ

private noncomputable def tailShape (ψ : ℝ → ℝ) (p : TailParam × E2) : Amb 3 :=
  let u := p.1.1 p.2
  let b := p.1.2.1
  let a := ψ (p.1.2.2 * ‖p.2‖)
  let d := ‖u‖ ^ 2 + (b * a) ^ 2
  WithLp.toLp 2 ![2 * a * u 0 / d, -2 * a * u 1 / d, -2 * b * a ^ 2 / d]

private theorem tailShape_smooth {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {K : ℝ} {B : Chart} (hB : B ∈ charts K) (b c : ℝ) {x : E2} (hx : x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (tailShape ψ) ((B, b, c), x) := by
  let p : TailParam × E2 := ((B, b, c), x)
  have hu : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : TailParam × E2 => p.1.1 p.2) p :=
    (contDiffAt_fst.comp p contDiffAt_fst).clm_apply contDiffAt_snd
  have hb : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : TailParam × E2 => p.1.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_fst)
  have hc : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : TailParam × E2 => p.1.2.2) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_fst)
  have ha : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : TailParam × E2 => ψ (p.1.2.2 * ‖p.2‖)) p :=
    hψ.1.contDiffAt.comp p (hc.mul (contDiffAt_snd.norm ℝ hx))
  have hBx : B x ≠ 0 := by
    intro h
    have h' := chart_lower hB x
    rw [h, norm_zero, mul_zero] at h'
    exact hx (norm_le_zero_iff.mp h')
  have hn := norm_pos_iff.mpr hBx
  have hd : 0 < ‖B x‖ ^ 2 + (b * ψ (c * ‖x‖)) ^ 2 := by positivity
  have hc' i := contDiffAt_euclidean.mp hu i
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ((contDiffAt_const.mul ha).mul (hc' 0)).div
      ((hu.norm_sq ℝ).add ((hb.mul ha).pow 2)) hd.ne'
  · exact ((contDiffAt_const.mul ha).mul (hc' 1)).div
      ((hu.norm_sq ℝ).add ((hb.mul ha).pow 2)) hd.ne'
  · exact ((contDiffAt_const.mul hb).mul (ha.pow 2)).div
      ((hu.norm_sq ℝ).add ((hb.mul ha).pow 2)) hd.ne'

private theorem tailShape_bound {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B ∈ charts K, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      ∀ c ∈ Set.Icc (0 : ℝ) 2, ∀ x : E2, ‖x‖ = 1 →
        ‖tailShape ψ ((B, b, c), x)‖ ≤ M ∧
        ‖fderiv ℝ (fun y => tailShape ψ ((B, b, c), y)) x‖ ≤ M := by
  let S := (charts K ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2)) ×ˢ
      Metric.sphere (0 : E2) 1
  have hc : IsCompact S :=
    ((charts_compact K).prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_sphere _ _)
  have hsmooth (p : TailParam × E2) (hp : p ∈ S) :
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (tailShape ψ) p := by
    have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
    have hx : p.2 ≠ 0 := by
      intro hh
      rw [hh, norm_zero] at hnorm
      norm_num at hnorm
    exact tailShape_smooth hψ hp.1.1 p.1.2.1 p.1.2.2 hx
  obtain ⟨M, hM, hjet⟩ := LiftFlatScore.JetAt.compact (r := 1) hc
    (fun p hp => (hsmooth p hp).of_le (by simp))
  refine ⟨M, by linarith, fun B hB b hb c hc' x hx => ?_⟩
  have hp : ((B, b, c), x) ∈ S := ⟨⟨hB, hb, hc'⟩, by simpa [dist_eq_norm] using hx⟩
  have hj := hjet _ hp
  refine ⟨?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hj.norm_le 0 (by decide)
  · rw [← norm_iteratedFDeriv_one]
    exact (norm_section_jet_le hj.smooth).trans (hj.norm_le 1 le_rfl)

private theorem tailShape_eq (ψ : ℝ → ℝ) (R t : ℝ) (_hR : 0 < R)
    (A : E2 ≃L[ℝ] E2) {x : E2} (hx : x ≠ 0) :
    insertionProfile ψ R t A x =
      EuclideanSpace.single 2 1 + t • tailShape ψ ((A.toContinuousLinearMap, t, R⁻¹), x) := by
  have hd : 0 < ‖A x‖ ^ 2 + (t * ψ (‖x‖ / R)) ^ 2 := by
    have : 0 < ‖A x‖ := by simpa using hx
    positivity
  have hc : R⁻¹ * ‖x‖ = ‖x‖ / R := by rw [div_eq_mul_inv, mul_comm]
  have hthird (u a : ℝ) (h : u ^ 2 + (t * a) ^ 2 ≠ 0) :
      (u ^ 2 - (t * a) ^ 2) / (u ^ 2 + (t * a) ^ 2) =
        1 + t * (-2 * t * a ^ 2 / (u ^ 2 + (t * a) ^ 2)) := by
    rw [← mul_div_assoc, ← div_self h, ← add_div]
    congr 1
    ring
  ext i
  fin_cases i
  · simp [insertionProfile, tailShape, hc]
    ring
  · simp [insertionProfile, tailShape, hc]
    ring
  · simpa [insertionProfile, tailShape, hc] using
      hthird ‖A x‖ (ψ (‖x‖ / R)) hd.ne'

end ProfileAux

open ProfileAux

theorem InsertionProfileTail.proof : InsertionProfileTail.Stmt := by
  intro ψ hψ K _hK
  obtain ⟨M, hM, hb⟩ := tailShape_bound hψ K
  refine ⟨M, hM, fun A hA hInv R t htR ht x htx => ?_⟩
  have hchart := chart_mem hA hInv
  have hR : 0 < R := ht.trans_le htR
  let r := ‖x‖
  have hr : 0 < r := ht.trans_le htx
  have hx : x ≠ 0 := norm_pos_iff.mp hr
  let q := insertionProfile ψ R t A
  let north : Amb 3 := EuclideanSpace.single 2 1
  by_cases hxR : r ≤ 2 * R
  · let b := t / r
    let c := r / R
    let F := fun y => tailShape ψ ((A.toContinuousLinearMap, b, c), y)
    have hb0 : b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hr).2 htx⟩
    have hc0 : c ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by positivity, (div_le_iff₀ hR).2 hxR⟩
    have hz : ‖r⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    have hbound := hb _ hchart b hb0 c hc0 _ hz
    have he : q =ᶠ[nhds x] fun y => north + b • F (r⁻¹ • y) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      have hy' : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hy
      rw [show q y = insertionProfile ψ (R / r) b A (r⁻¹ • y) from
        profile_coord_scale ψ R t r hr A y,
        tailShape_eq ψ (R / r) b (div_pos hR hr) A hy']
      have hc : (R / r)⁻¹ = c := by simp [c, div_eq_mul_inv, mul_comm]
      rw [hc]
    have he0 := he.eq_of_nhds
    refine ⟨?_, ?_⟩
    · change ‖q x - north‖ ≤ _
      rw [he0, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hb0.1]
      calc
        _ ≤ b * M := mul_le_mul_of_nonneg_left hbound.1 hb0.1
        _ = _ := by dsimp [b, r]; ring
    · change ‖fderiv ℝ q x‖ ≤ _
      rw [he.fderiv_eq, fderiv_const_add]
      rw [show (fun y => b • F (r⁻¹ • y)) = b • (fun y => F (r⁻¹ • y)) by rfl,
        fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
        norm_smul, norm_smul, Real.norm_of_nonneg hb0.1,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        _ ≤ b * (r⁻¹ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound.2
            (inv_nonneg.mpr hr.le)) hb0.1
        _ = _ := by dsimp [b, r]; ring
  · have he : q =ᶠ[nhds x] fun _ => north := by
      have hn : ∀ᶠ y : E2 in nhds x, 2 * R < ‖y‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (lt_of_not_ge hxR)
      filter_upwards [hn] with y hy
      have hz := hψ.2.2.2 _ ((le_div_iff₀ hR).2 hy.le)
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
      have hAy : ‖A y‖ ≠ 0 := by simpa using hy0
      ext i
      fin_cases i <;> simp [q, north, insertionProfile, hz, hAy]
    change ‖q x - north‖ ≤ _ ∧ ‖fderiv ℝ q x‖ ≤ _
    rw [he.eq_of_nhds, sub_self, norm_zero, he.fderiv_eq]
    simp [fderiv_fun_const, div_nonneg (mul_nonneg hM.le ht.le) (sq_nonneg ‖x‖)]
    positivity

end SigmaModel
