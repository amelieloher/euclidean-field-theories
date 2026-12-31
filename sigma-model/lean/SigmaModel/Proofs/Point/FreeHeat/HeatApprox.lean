module

public import SigmaModel.Proofs.Point.FreeHeat.HeatInputs
public import SigmaModel.Proofs.Point.FreeHeat.HeatComparison
public import SigmaModel.Proofs.Point.FreeHeat.DriftBound
public import SigmaModel.Proofs.Point.FreeHeat.Scales
public import SigmaModel.Proofs.Point.OffSupport.OffSupport
public import SigmaModel.Proofs.Point.FreeHeat.GibbsClosed

/-! # PointFreeHeatApprox, L7458–L7463, L7490–L7491 and survey §3.3.
The scalar free-square heat is lifted and its residual is bounded by the
large-weight off-support estimate. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel

namespace FreeHeat

open Bg Spectrum FormCalc

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ]

private theorem explicit_generator (hn : 0 < n) (hβ : 0 ≤ β) (hμ : IsGibbsLaw β μ)
    (o : Site t w) (m : ℕ) [IsProbabilityMeasure (rangeFreeLaw (n := n) β (square o m))]
    (a : ℝ) (hle : μ.map (square o m).restrict ≤
      ENNReal.ofReal a • rangeFreeLaw β (square o m))
    (f h : FunL2 (rangeFreeLaw (n := n) β (square o m)))
    (d : FormL2 (rangeFreeLaw (n := n) β (square o m)))
    (hg : WithLp.toLp 2 (f, d) ∈ gradGraph (rangeFreeLaw β (square o m)))
    (ha : GraphAdjoint (gradGraph (rangeFreeLaw β (square o m))) d h) :
    let I := square o m
    let L := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
    Spectrum.IsGenerator (gradGraph μ) (L f)
      (L h - (β : ℂ) • drift I ENNReal.ofReal_ne_top hle d) := by
  dsimp only
  let I := square o m
  let L := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
  let D := drift I ENNReal.ofReal_ne_top hle d
  obtain ⟨u, v, hu, hv, hgen⟩ := lift_generator hn hβ hμ o m f h d hg ha
  have hu' : u = L f := Lp.ext (hu.trans (pullLp_ae _ _ hle f).symm)
  have hv' : v = L h - (β : ℂ) • D := by
    apply Lp.ext
    filter_upwards [hv, Lp.coeFn_sub (L h) ((β : ℂ) • D), Lp.coeFn_smul (β : ℂ) D,
      pullLp_ae _ _ hle h, drift_ae I ENNReal.ofReal_ne_top hle d] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ ⊢
    rw [show L h q = _ from h₄, h₃, show D q = _ from h₅]
  rw [hu', hv'] at hgen
  exact hgen

private theorem residual_scale {β κ a R : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hR : 0 ≤ R) (m : ℕ) (hm : 0 < m) (hcard : 0 ≤ a) (hcard' : a ≤ (m : ℝ) ^ 2) :
    let α := (16 * β + 1) / κ
    let δ := 1 - Real.exp (-(16 * β + 1))
    β * (a * (4 / (Real.exp (α * (κ * m)) - 1)) *
      Real.sqrt (Real.exp (32 * β * m)) * R) ≤
      (4 * β / δ) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) * R := by
  dsimp only
  obtain ⟨hW, hgain⟩ := weight_gain hβ hκ hm
  have hd : 0 < 1 - Real.exp (-(16 * β + 1)) := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show -(16 * β + 1) < 0 by linarith))
  calc
    _ = 4 * β * a * R * (Real.sqrt (Real.exp (32 * β * m)) /
      (Real.exp ((16 * β + 1) / κ * (κ * m)) - 1)) := by ring
    _ ≤ 4 * β * a * R * (Real.exp (-(m : ℝ)) / (1 - Real.exp (-(16 * β + 1)))) :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    _ ≤ 4 * β * (m : ℝ) ^ 2 * R *
        (Real.exp (-(m : ℝ)) / (1 - Real.exp (-(16 * β + 1)))) := by
      gcongr
    _ = _ := by ring

private theorem positive_heat_error {κ : ℝ} (hn : 0 < n) (hβ : 0 < β) (hκ : 0 < κ)
    (hμ : IsGibbsLaw β μ) (hG : IsClosedGraph (gradGraph μ))
    (o : Site t w) (m : ℕ) (hm : 0 < m)
    [IsProbabilityMeasure (rangeFreeLaw (n := n) β (square o m))]
    (A : Finset (Site t w)) (hA : A.Nonempty) (hcollar : RangeCollar A (square o m) (κ * m))
    (fI : FunL2 (rangeFreeLaw (n := n) β (square o m))) {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (hle : μ.map (square o m).restrict ≤ ENNReal.ofReal (Real.exp (32 * β * m)) •
      rangeFreeLaw β (square o m))
    (hweighted : ∀ s ∈ Set.Ioo 0 τ, ∀ d : FormL2 (rangeFreeLaw (n := n) β (square o m)),
      WithLp.toLp 2 (heat (rangeFreeLaw β (square o m)) s fI, d) ∈
        gradGraph (rangeFreeLaw β (square o m)) →
      rangeWeightedNorm (fun x : square o m => rangeWeight A ((16 * β + 1) / κ) x - 1) d ^ 2 ≤
        ENNReal.ofReal ((R * ‖fI‖) ^ 2)) :
    let I := square o m
    let ν := rangeFreeLaw (n := n) β I
    let L := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
    ‖L (heat ν τ fI) - heat μ τ (L fI)‖ ≤
      τ * ((4 * β / (1 - Real.exp (-(16 * β + 1)))) *
        ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) * (R * ‖fI‖)) := by
  dsimp only
  let I := square o m
  let ν := rangeFreeLaw (n := n) β I
  let L := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
  let α := (16 * β + 1) / κ
  let δ := 1 - Real.exp (-(16 * β + 1))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show -(16 * β + 1) < 0 by linarith))
  have hGI := free_closed (n := n) hn β I
  obtain ⟨PI, hPI, _, hHI⟩ := ModelHeatCalculus.proof ν hGI
  obtain ⟨P, hP, _, hH⟩ := ModelHeatCalculus.proof μ hG
  let u (s : ℝ) := L (heat ν s fI)
  have hu : Continuous u := L.continuous.comp ((ModelHeatSemigroup.proof ν hGI).1 fI)
  let M := (4 * β / δ) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) * (R * ‖fI‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hres (s : ℝ) (hs : s ∈ Set.Ioo 0 τ) :
      ∃ a r : FunL2 μ, IsGenerator (gradGraph μ) (u s) a ∧
        HasDerivAt u (r - a) s ∧ ‖r‖ ≤ M := by
    obtain ⟨d, hd, _, _, hgen, hder⟩ :=
      SpectrumSmoothing.proof _ _ _ PI hPI s fI hs.1
    simp only [← hHI] at hd hgen hder
    let h := PI (fun r => (r : ℂ) * Spectrum.heatSymbol s r) fI
    obtain ⟨d', hd', ha⟩ := hgen
    have heq := RangeOffSupport.gradient_unique hGI hd hd'
    rw [← heq] at ha
    let D := drift I ENNReal.ofReal_ne_top hle d
    refine ⟨L h - (β : ℂ) • D, -(β : ℂ) • D, ?_, ?_, ?_⟩
    · exact explicit_generator hn hβ.le hμ o m _ hle _ _ _ hd ha
    · have hD := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      change HasDerivAt u (L (-h)) s at hD
      have he : -(β : ℂ) • D - (L h - (β : ℂ) • D) = L (-h) := by
        rw [map_neg, neg_smul]
        abel
      rw [he]
      exact hD
    · have hW := (weight_gain hβ hκ hm).1
      have hbound := drift_weight_le I A (Real.exp_nonneg _) hle hα hA hcollar hW d
        (mul_nonneg hR (norm_nonneg _)) (hweighted s hs d hd)
      have hcard : (I.card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hc : I.card ≤ m ^ 2 := by
          unfold I square
          exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, pow_two])
        exact_mod_cast hc
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      refine (mul_le_mul_of_nonneg_left hbound hβ.le).trans ?_
      exact residual_scale hβ hκ (mul_nonneg hR (norm_nonneg fI)) m hm
        (by positivity) hcard
  have hest := heat_residual_le P hP u hu hτ hM hres
  rw [← hH] at hest
  have hu0 : u 0 = L fI := by simp [u, heat, graphHeat]
  rw [hu0] at hest
  exact hest

end FreeHeat

open FreeHeat Bg Spectrum FormCalc

theorem PointFreeHeatApprox.proof :
    PointFreeHeatApprox.Stmt := by
  intro β T κ hβ hT hκ
  obtain ⟨C, hC, hOff⟩ := RangeHeatOffSupport.proof
  let α := (16 * β + 1) / κ
  let δ := 1 - Real.exp (-(16 * β + 1))
  let K := C * β * (Real.exp α - 1) ^ 2
  let R := Real.sqrt (K * Real.exp (K * T))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show -(16 * β + 1) < 0 by linarith))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let ε (m : ℕ) := (T * (4 * β / δ) * R) *
    ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ)))
  refine ⟨ε, fun m => by dsimp only [ε]; positivity, error_tendsto _, ?_⟩
  intro n t w hn ht hw μ _ hμ o m _ _
  dsimp only
  intro A hcollar f fI hf he τ hτ hτT
  let I := square o m
  let ν := rangeFreeLaw (n := n) β I
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure ν := free_probability hn' β I
  have hGI := free_closed (n := n) hn' β I
  have hG := gibbs_closed hn' hμ
  obtain ⟨hle, hge⟩ := marginal_comparison hn' hβ.le μ hμ o m
  let L := pullLp (E := ℂ) (Finset.measurable_restrict I) ENNReal.ofReal_ne_top hle
  have hLf : L fI = f := Lp.ext ((pullLp_ae _ _ hle fI).trans he.symm)
  have hsupp := supported_free I A hcollar.1 hge f fI hf he
  refine ⟨L (heat ν τ fI), pullLp_ae _ _ hle _, ?_⟩
  by_cases hA : A.Nonempty
  · by_cases hτ0 : τ = 0
    · subst τ
      simp [heat, graphHeat, hLf, ε]
      positivity
    have hτp : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have hm : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      obtain ⟨x, hx⟩ := hA
      have hx' := hcollar.1 hx
      simp [hm0, square] at hx'
    have hweighted (s : ℝ) (hs : s ∈ Set.Ioo 0 τ) (d : FormL2 ν)
        (hd : WithLp.toLp 2 (heat ν s fI, d) ∈ gradGraph ν) :
        rangeWeightedNorm (fun x : I => rangeWeight A α x - 1) d ^ 2 ≤
          ENNReal.ofReal ((R * ‖fI‖) ^ 2) := by
      let U : (I → Amb n) → ℝ :=
        pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0)
      let c := Real.log (Bg.CostSmooth.partition U)
      have hν : ν = expLaw (fun u => U u + c) := freeLaw_eq hn' β I
      have ho := hOff n t w hn ht hw β hβ I A hcollar.1 (fun _ => 0) c
      let W (ρ : Measure (Config I n)) : Prop :=
        ∀ (f : FunL2 ρ) (d : FormL2 ρ),
          RangeSupported (Finset.univ.filter fun x : I => (x : Site t w) ∈ A) f →
          WithLp.toLp 2 (heat ρ s f, d) ∈ gradGraph ρ →
          rangeWeightedNorm (fun x : I => rangeWeight A α x - 1) d ^ 2 ≤
            ENNReal.ofReal (K * Real.exp (K * s) * ‖f‖ ^ 2)
      have hw' : W (expLaw (fun u => U u + c)) := ho α s hα hs.1
      have hb := (hν.symm ▸ hw' : W ν) fI d hsupp hd
      refine hb.trans ?_
      apply ENNReal.ofReal_le_ofReal
      change K * Real.exp (K * s) * ‖fI‖ ^ 2 ≤ _
      rw [mul_pow, show R ^ 2 = K * Real.exp (K * T) from Real.sq_sqrt (by positivity)]
      gcongr
      exact hs.2.le.trans hτT
    have hest := positive_heat_error hn' hβ hκ hμ hG o m hm A hA hcollar fI hτp hR
      hle hweighted
    change ‖L (heat ν τ fI) - heat μ τ (L fI)‖ ≤ _ at hest
    rw [hLf] at hest
    rw [norm_sub_rev]
    refine hest.trans ?_
    dsimp only [ε]
    calc
      _ ≤ T * ((4 * β / δ) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ))) * (R * ‖fI‖)) :=
        mul_le_mul_of_nonneg_right hτT (by positivity)
      _ = _ := by ring
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hf0 : RangeSupported ∅ f := hAe ▸ hf
    have hfI0 : RangeSupported ∅ fI := by simpa [hAe] using hsupp
    obtain ⟨c, hc⟩ := empty_supported_constant f hf0
    obtain ⟨cI, hcI⟩ := empty_supported_constant fI hfI0
    rw [heat_constant hG f c hc τ, heat_constant hGI fI cI hcI τ, hLf, sub_self, norm_zero]
    dsimp only [ε]
    positivity

end SigmaModel

