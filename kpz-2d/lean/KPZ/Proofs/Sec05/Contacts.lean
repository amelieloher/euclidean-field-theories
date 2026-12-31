module

public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.Sec05.Contacts.Profile
import KPZ.Proofs.Sec05.Contacts.ScaledSolution
import KPZ.Proofs.Sec05.Contacts.Iteration
import KPZ.Proofs.DiskProblem.Potential
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lemma 5.7, two contacts at once

The disk estimates and parabolic dilation give the normalized drift equation
of the proof of Lemma 5.7. Positive-time heat comparison uses a product of
free Gaussians with a spatial cutoff. The one-step contraction follows from
the two Gaussian barriers in the proof of Lemma 5.7 and iterates at every scale.
-/

open Filter InnerProductSpace Laplacian Metric Set

namespace KPZ

open Contacts

private theorem contactBalls_mono {k : ℕ} (y₀ : Fin k → Plane) {s r : ℝ} (h : s ≤ r) :
    contactBalls s y₀ ⊆ contactBalls r y₀ :=
  prod_mono (pi_mono fun _ _ => ball_subset_ball h) (prod_mono (ball_subset_ball h) (ball_subset_ball h))

private theorem contactCylinder_nonempty {k : ℕ} (y₀ : Fin k → Plane) {r : ℝ} (hr : 0 < r) :
    (contactCylinder r y₀).Nonempty := by
  refine ⟨(0, y₀, 0, 0), ⟨neg_neg_of_pos (sq_pos_of_pos hr), le_rfl⟩, ?_⟩
  exact ⟨mem_univ_pi.mpr fun _ => mem_ball_self hr, mem_ball_self hr, mem_ball_self hr⟩

private theorem scaled_potential_nonneg {η : Mollifier} {d v ρ : ℝ} (hv : 0 ≤ v) (z : Plane) :
    0 ≤ contactScaledPotential η d v ρ z := by
  unfold contactScaledPotential pairPotential rescale
  exact mul_nonneg (sq_nonneg _) (mul_nonneg hv
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (DiskProblem.diskAutocorr_nonneg η _)))

/-- Lemma 5.7, uniform oscillation decay for the two-contact quotient. -/
public theorem twoContacts : TwoContacts.Stmt := by
  intro η k
  obtain ⟨u₀, hu₀, hprofile⟩ := small_contact_profile η
  obtain ⟨θ, γ, hθ, hθ₁, hγ, hγ₁, hcontraction⟩ := contact_normalized_contraction k
  let ω := Real.log γ / Real.log θ
  have hω : 0 < ω := div_pos_of_neg_of_neg (Real.log_neg hγ hγ₁) (Real.log_neg hθ hθ₁)
  refine ⟨u₀, ω, γ⁻¹, hu₀, hω, ?_⟩
  intro d v hw χ hχ s r hs hsr hr' i _ y₀ G hGb hG hsp ht
  let U := fun q : ℝ × Position k => G q / (χ q.2.2.1 * χ q.2.2.2)
  change Metric.diam (U '' contactCylinder s y₀) ≤
    γ⁻¹ * (s / r) ^ ω * Metric.diam (U '' contactCylinder r y₀)
  have hr : 0 < r := hs.trans_le hsr
  have hr₁ : r ≤ 1 := hr'.trans (by norm_num)
  have hχsmall := hprofile hw hχ
  have hUb : Bornology.IsBounded (U '' contactCylinder r y₀) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hGb
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hz₁ : ‖p.2.2.1‖ < 1 := (mem_ball_zero_iff.mp hp.2.2.1).trans_le hr₁
    have hz₂ : ‖p.2.2.2‖ < 1 := (mem_ball_zero_iff.mp hp.2.2.2).trans_le hr₁
    have hden := one_le_mul_of_one_le_of_one_le (hχsmall _ hz₁).1 (hχsmall _ hz₂).1
    have hnon := zero_le_one.trans hden
    have hh : ‖U p‖ ≤ ‖G p‖ := by
      unfold U
      rw [norm_div, Real.norm_of_nonneg hnon]
      exact div_le_self (norm_nonneg _) hden
    exact hh.trans (hM _ (mem_image_of_mem _ hp))
  let B (ρ : ℝ) := Metric.diam (U '' contactCylinder ρ y₀)
  have hUB (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
      Bornology.IsBounded (U '' contactCylinder ρ y₀) :=
    hUb.subset (image_mono (contact_cylinder_mono y₀ hρ hρr))
  have hmono : MonotoneOn B (Ioc 0 r) := by
    intro ρ hρ ρ' hρ' hle
    exact diam_mono (image_mono (contact_cylinder_mono y₀ hρ.1 hle)) (hUB ρ' hρ'.1 hρ'.2)
  have hstep (ρ : ℝ) (hρr : ρ ∈ Ioc 0 r) : B (θ * ρ) ≤ γ * B ρ := by
    have hρ := hρr.1
    have h₁ := hρr.2.trans hr₁
    have hsub := contact_cylinder_mono y₀ hρ hρr.2
    have hbsub := contactBalls_mono y₀ hρr.2
    have htsub : Ioo (-ρ ^ 2) 0 ⊆ Ioo (-r ^ 2) 0 :=
      Ioo_subset_Ioo_left (neg_le_neg (pow_le_pow_left₀ hρ.le hρr.2 2))
    let h := contactScaledProfile ρ χ
    let V := fun q : ℝ × (ContactIndex k → Plane) =>
      G (contactScale ρ y₀ q) / contactPiWeight h q.2
    have hVeq : V = U ∘ contactScale ρ y₀ := rfl
    have hsol := contact_scaled_solution i hρ h₁ y₀ hχ hχsmall (hG.mono hsub)
      (fun t htime => (hsp t (htsub htime)).mono hbsub)
      (fun t htime p hp => ht t (htsub htime) p (hbsub hp))
    have hχ₂ := (contDiff_infty.mp hχ.contDiff) 2
    have hh : ContDiff ℝ 2 h := contactScaledProfile_smooth ρ hχ₂
    have hrad (x y : Plane) (he : ‖x‖ = ‖y‖) : h x = h y := by
      apply hχ.radial
      rw [norm_smul, norm_smul, he]
    have hsmall (z : Plane) (hz : ‖z‖ < 1) :
        0 < h z ∧ ‖z‖ * ‖gradient h z‖ ≤ h z / 4 :=
      let hh := contactScaledProfile_bounds hρ h₁ hχ₂ hχsmall z hz
      ⟨zero_lt_one.trans_le hh.1, hh.2⟩
    let E := U '' contactCylinder ρ y₀
    have hE := hUB ρ hρ hρr.2
    have hEn : E.Nonempty := (contactCylinder_nonempty y₀ hρ).image U
    have hi_lo : sInf E ≤ sSup E := csInf_le_csSup hEn hE.bddBelow hE.bddAbove
    have hval (q : ℝ × (ContactIndex k → Plane))
        (hq : q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) :
        sInf E ≤ V q ∧ V q ≤ sSup E := by
      have hm : V q ∈ E := ⟨_, contactScale_maps_closed hρ y₀ hq, rfl⟩
      exact ⟨csInf_le hE.bddBelow hm, le_csSup hE.bddAbove hm⟩
    have hc := hcontraction i h hh hrad hsmall (contactScaledPotential η d v ρ)
      (scaled_potential_nonneg hw.v_pos.le) (contactScaledProfile_eq hρ h₁ hχ)
      V hsol.1 hsol.2 (sInf E) (sSup E) hi_lo hval
    have himage : V '' contactUnitCylinder k θ = U '' contactCylinder (ρ * θ) y₀ := by
      rw [← contactScale_image hρ y₀ θ, image_image, hVeq]
      rfl
    rw [himage, mul_comm ρ θ, ← Real.diam_eq hE] at hc
    exact hc
  exact contact_oscillation_iteration hθ hθ₁ hγ hγ₁ hr diam_nonneg hmono hstep hs hsr

end KPZ
