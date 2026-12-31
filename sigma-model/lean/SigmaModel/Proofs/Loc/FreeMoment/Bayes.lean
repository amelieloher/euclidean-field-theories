module

public import SigmaModel.Proofs.Loc.FreeMoment.Conditional
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! One-site integration by parts in the reverse law for `LocFreeMoment` (L3078–L3082). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

theorem conditionalStein {G : Type*} [Fintype G] {n : ℕ}
    (s m : ℝ) (a c : G → ℝ) (e : Sph n) (d : Amb n)
    (he : inner ℝ (e : Amb n) d = 0) (hs : s ≠ 0)
    (k : ℕ) {ρ : Config G n → ℝ} {D : G → Config G n → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ q, 0 ≤ ρ q) (hD : ∀ j, Continuous (D j))
    (hrot : ∀ j q, HasDerivAt
      (fun t => ρ (rotateSite j (spinGenerator e d) (spinGenerator_skew _ _) t q))
      (-(ρ q * D j q)) 0) :
    let Z := residualReadout s a d m
    let S (q : Config G n) := ∑ j, extendedScore s (c j) e d j (D j) q
    let T (q : Config G n) := ∑ j, extendedDriver (c j) (a j) e d j q
    let ν := (productUnif G n).withDensity (fun q => ENNReal.ofReal (ρ q))
    (∫ q, Z q ^ (k + 1) * S q ∂ν) = ∫ q, (k + 1) * Z q ^ k * T q ∂ν := by
  intro Z S T ν
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  have hZ : Continuous Z := by
    unfold Z residualReadout
    exact (continuous_const.mul (continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((innerSL ℝ d).continuous.comp
        (continuous_subtype_val.comp (continuous_apply l))))).add continuous_const
  have hInt {f : Config G n → ℝ} (hf : Continuous f) : Integrable f (productUnif G n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hν (f : Config G n → ℝ) : (∫ q, f q ∂ν) =
      ∫ q, ρ q * f q ∂productUnif G n := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (.of_forall fun q => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]
  rw [hν, hν]
  simp only [S, T, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ =>
      conditionalSteinSite s (c j) m a e d he hs j k hρ (hD j) (hrot j)
  · exact fun j _ => hInt (hρ.mul ((continuous_const.mul (hZ.pow _)).mul
      (extendedDriver_continuous _ _ _ _ _)))
  · exact fun j _ => hInt (hρ.mul ((hZ.pow _).mul (extendedScore_continuous _ _ _ _ _ (hD j))))

theorem continuous_gradient {G : Type*} [Fintype G] {n : ℕ}
    {F : (G → Amb n) → ℝ} (hF : ContDiff ℝ 1 F) (hF₀ : ∀ q, 0 < F (ambientConfig q))
    (j : G) (A : Amb n →L[ℝ] Amb n) :
    Continuous (fun q : Config G n => negativeLogGradient F q j (A (q j))) := by
  have hf := hF.continuous.comp continuous_ambientConfig
  have hm : Continuous (fun q : Config G n => (F (ambientConfig q))⁻¹) :=
    hf.inv₀ fun q => (hF₀ q).ne'
  have hD := (hF.continuous_fderiv (by simp)).comp continuous_ambientConfig
  have hX : Continuous (fun q : Config G n => siteVelocity j (A (q j))) :=
    ((siteVelocity j).continuous.comp A.continuous).comp
    (continuous_subtype_val.comp (continuous_apply j))
  exact hm.neg.mul (hD.clm_apply hX)

theorem conditionalSteinBelow {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) (V : Config (X.Grp (i + 1)) n)
    (F : (X.Grp i → Amb n) → ℝ) (hF : ContDiff ℝ 1 F)
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q * X.locTransition g b i q V /
      X.locDensity g b β (i + 1) V)
    (hF₀ : ∀ q, 0 < F (ambientConfig q))
    (s m : ℝ) (a c : X.Grp i → ℝ) (e : Sph n) (d : Amb n)
    (he : inner ℝ (e : Amb n) d = 0) (hs : s ≠ 0) (k : ℕ) :
    let Z := residualReadout s a d m
    let S (q : Config (X.Grp i) n) := ∑ j, extendedScore s (c j) e d j
      (fun q => negativeLogGradient F q j (spinGenerator (e : Amb n) d (q j))) q
    let T (q : Config (X.Grp i) n) := ∑ j, extendedDriver (c j) (a j) e d j q
    (∫ q, Z q ^ (k + 1) * S q ∂X.locBelow g b β i V) =
      ∫ q, (k + 1) * Z q ^ k * T q ∂X.locBelow g b β i V := by
  intro Z S T
  have hν : X.locBelow g b β i V = (productUnif (X.Grp i) n).withDensity
      (fun q => ENNReal.ofReal (F (ambientConfig q))) := by
    unfold TorusChain.locBelow
    simp_rw [hF']
  rw [hν]
  exact conditionalStein s m a c e d he hs k (hF.continuous.comp continuous_ambientConfig)
    (fun q => (hF₀ q).le) (fun j => continuous_gradient hF hF₀ j (spinGenerator (e : Amb n) d))
    (fun j q => densityGradient_eq (hF.differentiable (by simp)) q (hF₀ q) j
      (spinGenerator (e : Amb n) d) (spinGenerator_skew _ _))

theorem gradient_div_const {G : Type*} [Fintype G] {n : ℕ}
    {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F) (q : Config G n)
    (hF₀ : 0 < F (ambientConfig q)) (j : G) {c : ℝ} (hc : 0 < c) :
    negativeLogGradient (fun p => F p / c) q j = negativeLogGradient F q j := by
  have hd : fderiv ℝ (fun p => F p / c) (ambientConfig q) =
      c⁻¹ • fderiv ℝ F (ambientConfig q) := by
    simpa only [div_eq_inv_mul] using ((hF (ambientConfig q)).hasFDerivAt.const_mul c⁻¹).fderiv
  ext v
  simp only [negativeLogGradient, hd, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp

theorem jointGradient_continuous {G H : Type*} [Fintype G] [Fintype H] {n : ℕ}
    {F : (G → Amb n) × (H → Amb n) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF₀ : ∀ (q : Config G n) (V : Config H n), 0 < F (ambientConfig q, ambientConfig V))
    (j : G) :
    Continuous (fun p : Config G n × Config H n × Amb n =>
      negativeLogGradient (fun q => F (q, ambientConfig p.2.1)) p.1 j p.2.2) := by
  let P (p : Config G n × Config H n × Amb n) := (ambientConfig p.1, ambientConfig p.2.1)
  let V (p : Config G n × Config H n × Amb n) := (siteVelocity j p.2.2, (0 : H → Amb n))
  have he (p : Config G n × Config H n × Amb n) :
      negativeLogGradient (fun q => F (q, ambientConfig p.2.1)) p.1 j p.2.2 =
        (-(F (P p))⁻¹) * fderiv ℝ F (P p) (V p) := by
    have hc := (hasFDerivAt_id (𝕜 := ℝ) (ambientConfig p.1)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (ambientConfig p.2.1) (ambientConfig p.1))
    have hd := ((hF.differentiable (by simp) (P p)).hasFDerivAt.comp (ambientConfig p.1) hc).fderiv
    change fderiv ℝ (fun u => F (u, ambientConfig p.2.1)) (ambientConfig p.1) = _ at hd
    simp only [negativeLogGradient, hd, P, V, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply, smul_eq_mul]
  simp_rw [he]
  have hp : Continuous P := (continuous_ambientConfig.comp continuous_fst).prodMk
    (continuous_ambientConfig.comp (continuous_fst.comp continuous_snd))
  have hv : Continuous V :=
    ((siteVelocity j).continuous.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const
  exact (((hF.continuous.comp hp).inv₀ (fun p => (hF₀ p.1 p.2.1).ne')).neg).mul
    (((hF.continuous_fderiv (by simp)).comp hp).clm_apply hv)

end

end SigmaModel.LocFreeMoment
