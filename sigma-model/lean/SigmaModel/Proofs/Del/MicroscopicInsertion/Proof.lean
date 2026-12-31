module

public import SigmaModel.Statements.Del.Profiles
import SigmaModel.Proofs.Del.MicroscopicInsertion.FixedPhase
import SigmaModel.Proofs.Del.MicroscopicInsertion.Speed
import SigmaModel.Proofs.Del.MicroscopicInsertion.Energy
import SigmaModel.Proofs.Del.MicroscopicProfile.Energy
import SigmaModel.Proofs.Del.InsertionGeometry.Proof

/-!
# DelMicroscopicInsertion
P2:L3960–3978, L3985–3990, L3999–4001. A fixed-radius scale path on the microscopic torus
bounds the insertion cost on one face by the local gradient integral.
-/

public section

namespace SigmaModel

open Del Compact Grad MeasureTheory
open scoped ENNReal

noncomputable section

namespace DelMicroscopicInsertion

private theorem average_cost {R : ℕ} [NeZero R] {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) {D s : ℝ} (hr : 0 < D * s)
    (p : Site R R) (μ : Measure (Spins R 3)) [SFinite μ] {f : Spins R 3 → ℂ} (hm : Measurable f)
    {A : ℝ≥0∞}
    (h : ∀ v sign, ∫⁻ q in insertionEvent D s p, ENNReal.ofReal
      (‖f (insertionMap ψ (D * s) s frame p (baseSite D s p) v sign q) - f q‖^2) ∂μ ≤ A) :
    insertionCostOn ψ D s frame (baseSite D s) μ f {p} ≤ A := by
  let ν := μ.restrict (insertionEvent D s p)
  let : IsProbabilityMeasure (sphUnif 2) := isProbabilityMeasure_sphUnif (by decide)
  let F (sign : Fin 2) (q : Spins R 3) (v : Sph 2) := ENNReal.ofReal
    (‖f (insertionMap ψ (D * s) s frame p (baseSite D s p) v sign q) - f q‖^2)
  have hF (sign : Fin 2) : Measurable (Function.uncurry (F sign)) := by
    have hT : Measurable (fun z : Spins R 3 × Sph 2 =>
        insertionMap ψ (D * s) s frame p (baseSite D s p) z.2 sign z.1) := by
      let K (z : ℝ × (Spins R 3 × Sph 2)) :=
        insertionMap ψ (D * s) (z.1 * s) frame p (baseSite D s p) z.2.2 sign z.2.1
      have hK : Measurable K := measurable_path hψ hr hf s p (baseSite D s p) sign
      have hpair : Measurable (fun z : Spins R 3 × Sph 2 => ((1 : ℝ), z)) :=
        measurable_const.prodMk measurable_id
      have hcomp : Measurable (fun z : Spins R 3 × Sph 2 => K (1, z)) := hK.comp hpair
      simpa only [K, one_mul] using hcomp
    exact (((hm.comp hT).sub (hm.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal
  have havg (sign : Fin 2) : ∫⁻ q, ∫⁻ v, F sign q v ∂sphUnif 2 ∂ν ≤ A := by
    calc
      _ = ∫⁻ v, ∫⁻ q, F sign q v ∂ν ∂sphUnif 2 :=
        (lintegral_prod _ (hF sign).aemeasurable).symm.trans (lintegral_prod_symm' _ (hF sign))
      _ ≤ ∫⁻ _ : Sph 2, A ∂sphUnif 2 := lintegral_mono (fun v => h v sign)
      _ = A := by simp
  unfold insertionCostOn
  rw [Finset.sum_singleton]
  change ∫⁻ q, ((∑ sign : Fin 2, ∫⁻ v, F sign q v ∂sphUnif 2) / 2) ∂ν ≤ A
  simp_rw [ENNReal.div_eq_inv_mul]
  have hsum : Measurable (fun q => ∑ sign : Fin 2, ∫⁻ v, F sign q v ∂sphUnif 2) :=
    Finset.measurable_sum _ fun sign _ => (hF sign).lintegral_prod_right
  rw [lintegral_const_mul _ hsum, lintegral_finsetSum _
    (fun sign _ => (hF sign).lintegral_prod_right)]
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ∑ _sign : Fin 2, A :=
      mul_le_mul_right (Finset.sum_le_sum fun sign _ => havg sign) _
    _ = A := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul]
      rw [← two_mul, mul_comm (2 : ℝ≥0∞) A, ← ENNReal.div_eq_inv_mul,
        ENNReal.mul_div_cancel_right (by norm_num) ENNReal.ofNat_ne_top]

private theorem thresholds {C eps : ℝ} (heps : 0 < eps) :
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ D ≥ Dmin, ∃ smin : ℝ, 1 ≤ smin ∧
      ∀ s ≥ smin, 1 ≤ D ∧ 1 ≤ s ∧ 4 ≤ D * s ∧ C / D^2 + 20000 * D^3 / s ≤ eps := by
  refine ⟨max 1 (2 * C / eps), le_max_left _ _, fun D hD => ?_⟩
  have hD₁ := (le_max_left (1 : ℝ) (2 * C / eps)).trans hD
  have hD₂ : 2 * C ≤ D * eps := (div_le_iff₀ heps).mp ((le_max_right _ _).trans hD)
  refine ⟨max 4 (40000 * D^3 / eps), by linarith [le_max_left (4 : ℝ) (40000 * D^3 / eps)],
    fun s hs => ?_⟩
  have hs₄ := (le_max_left (4 : ℝ) (40000 * D^3 / eps)).trans hs
  have hs₂ : 40000 * D^3 ≤ s * eps := (div_le_iff₀ heps).mp ((le_max_right _ _).trans hs)
  have hs₀ : 0 ≤ s := by linarith
  refine ⟨hD₁, by linarith, hs₄.trans (le_mul_of_one_le_left hs₀ hD₁), ?_⟩
  have hb : C / D^2 ≤ eps / 2 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hsq : D ≤ D^2 := le_self_pow₀ hD₁ (by norm_num)
    have hprod := mul_le_mul_of_nonneg_left hsq heps.le
    nlinarith only [hD₂, hprod]
  have hc : 20000 * D^3 / s ≤ eps / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith only [hs₂])
  linarith

end DelMicroscopicInsertion

open DelMicroscopicInsertion

theorem DelMicroscopicInsertion.proof : DelMicroscopicInsertion.Stmt := by
  intro ψ hψ frame hf eps heps
  obtain ⟨C, -, hprofile⟩ := DelMicroscopicProfileEnergy.proof ψ hψ frame hf
  obtain ⟨Dmin, hDmin, hDcut⟩ := thresholds (C := C) heps
  refine ⟨Dmin, hDmin, fun D hD => ?_⟩
  obtain ⟨smin, hsmin, hscut⟩ := hDcut D hD
  refine ⟨smin, hsmin, fun s hs => ?_⟩
  obtain ⟨hD₁, hs₁, hDs, herr⟩ := hscut s hs
  have hr : 0 < D * s := by linarith
  obtain ⟨M, hM, hspeed⟩ := exists_speed hψ D s hr hf
  refine ⟨(11 * (D * s))^2 * M^2, by positivity, ?_⟩
  intro R hR _ β hβ f hm hfs p
  let : IsProbabilityMeasure (torusLaw β R R 3) :=
    isProbabilityMeasure_torusLaw (by decide) β R R
  have hbox := box_sizes hDs hR
  apply average_cost hψ hf hr p _ hm
  intro v sign
  let γ := fun u : ℝ => insertionMap ψ (D * s) (u * s) frame p (baseSite D s p) v sign
  have hcost (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) (q : Spins R 3)
      (hq : q ∈ insertionEvent D s p) :
      torusEnergy 1 (γ u q) ≤ torusEnergy 1 q + (4 * Real.pi + eps) := by
    have h₁ := hprofile D s hD₁ hs₁ R hR p (q (baseSite D s p)) v sign
      (u * s) (mul_nonneg hu.1.le (by linarith)) (mul_le_of_le_one_left (by linarith) hu.2)
    have h₂ := energy_increment hψ hf hD₁ hs₁ hbox p v sign (t := u * s) hq
    exact h₂.trans (by linarith)
  have hgeo := (DelInsertionGeometry.proof ψ hψ frame hf D s hD₁ hs₁ hDs R hR).2
  have harea (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      (productUnif (Site R R) 3).map (γ u) = productUnif (Site R R) 3 :=
    (hgeo (u * s) (mul_nonneg hu.1.le (by linarith))
      (mul_le_of_le_one_left (by linarith) hu.2) p).2.2 v sign
  have h := fixed_phase_cost hψ hf hbox (le_trans zero_le_one hβ)
    f hfs p v sign M hM.le γ rfl
    (fun q u hu w hw => hspeed hbox p (baseSite D s p) v sign q u w hu hw) harea hcost
  simpa [γ] using h

end

end SigmaModel
