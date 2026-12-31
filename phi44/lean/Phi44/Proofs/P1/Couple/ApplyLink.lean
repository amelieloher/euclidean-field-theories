module

public import Phi44.Proofs.P1.Couple.InitialMoment
public import Phi44.Proofs.P1.Couple.LinkStep
import Phi44.Proofs.P1.Couple.LinkMarginals
import Mathlib.MeasureTheory.Function.L2Space

/-! Applying One Link to a posterior mixture and separating its budget
from the error carried through the regression matrix, paper lines 3293–3325. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

private theorem lintegral_squares_lt_top {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    (μ : Measure Ω) (f : X → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
    (∫⁻ z, ENNReal.ofReal (∑ i, f i z ^ 2) ∂μ) < ⊤ := by
  have hi : Integrable (fun z => ∑ i, f i z ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private theorem gaussian_coordinate_memLp {X : Type} [Fintype X] [DecidableEq X]
    {S : Matrix X X ℝ} (hS : S.PosSemidef) (i : X) :
    MemLp (fun z : X → ℝ => z i) 2 (centredGaussian S) := by
  classical
  have hh := centredGaussian_dotProduct S hS (Pi.single i (1 : ℝ))
  have he : (fun z : X → ℝ => Pi.single i (1 : ℝ) ⬝ᵥ z) = fun z => z i := by
    funext z
    simp [dotProduct, Pi.single_apply, ite_mul]
  rw [he] at hh
  have hm : MemLp (id : ℝ → ℝ) 2 ((centredGaussian S).map fun z => z i) := by
    rw [hh]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp hm

/-- A posterior mixture and the unconditional score bound supply all
averaged moment hypotheses of One Link. The resulting lower coupling
retains the Gaussian marginal prescribed by the regression identity. -/
public theorem coupling_apply_backward_link {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hOne : OneLink.Stmt)
    (P : Measure ((Y → ℝ) × (Y → ℝ))) [IsProbabilityMeasure P]
    (A : Matrix X Y ℝ) (D : Matrix Y Y ℝ) (S C : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hD : D.PosSemidef) (hS : S.PosDef) (hC : C.PosSemidef)
    (hCov : C = S + (A * D) * Aᵀ) (hG : P.map Prod.snd = centredGaussian D)
    (κ : Kernel (Y → ℝ) (X → ℝ)) [IsMarkovKernel κ]
    (μ : Measure (X → ℝ)) (hμ : κ ∘ₘ (P.map Prod.fst) = μ)
    (hκ : ∀ y, κ y = linkLaw S V (A *ᵥ y))
    (hDen : ∀ y, HasGibbsDensity fun x =>
      (1 / 2) * ((x - A *ᵥ y) ⬝ᵥ (S⁻¹ *ᵥ (x - A *ᵥ y))) + V x)
    (hV : ContDiff ℝ ∞ V) {k smax ε B : ℝ}
    (hcurv : ∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x')
    (hsmax : 0 < smax) (hform : FormLE S (smax • (1 : Matrix X X ℝ))) (hε : 0 < ε)
    (hlower : ∀ x : X, MemLp (fun z => z x) 2 μ)
    (hupper : ∀ y : Y, MemLp (fun p => p.1 y) 2 P)
    (hgrad : ∀ x : X, MemLp (sitePartial x V) 2 μ)
    (hscore : ∀ u : X → ℝ, ∑ x, u x ^ 2 = 1 →
      (∫⁻ z, ENNReal.ofReal ((∑ x, u x * sitePartial x V z) ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B) :
    ∃ Q : Measure ((X → ℝ) × (X → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = centredGaussian C ∧
      ∀ v : X → ℝ,
        eLpNorm (fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
          (ENNReal.ofReal ε + ENNReal.ofReal smax * ENNReal.ofReal B) *
            ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) +
          eLpNorm (fun p : (Y → ℝ) × (Y → ℝ) => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)) 2 P := by
  let a := fun p : (Y → ℝ) × (Y → ℝ) => A *ᵥ p.1
  let ρ := P.map a
  have ha : Measurable a := (coupling_mulVec_measurable A).comp measurable_fst
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have hρ : (P.map Prod.fst).map (fun y => A *ᵥ y) = ρ :=
    Measure.map_map (coupling_mulVec_measurable A) measurable_fst
  obtain ⟨hDen', hμ'⟩ :=
    coupling_link_mixture (P.map Prod.fst) (fun y => A *ᵥ y) (coupling_mulVec_measurable A)
      κ μ hμ S V hV.continuous.measurable hκ hDen
  rw [hρ] at hDen' hμ'
  have hgMeas (x : X) : Measurable (sitePartial x V) := by
    change Measurable (fun z => fderiv ℝ V z (Pi.single x (1 : ℝ)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single x (1 : ℝ))).continuous.comp
      ((hV.fderiv_right (m := 0) (by simp)).continuous)).measurable
  have hm : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, φ x ^ 2) ∂linkLaw S V a ∂ρ) < ⊤ := by
    rw [hμ' _ (by fun_prop)]
    exact lintegral_squares_lt_top μ _ hlower
  have hforce : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, sitePartial x V φ ^ 2) ∂linkLaw S V a ∂ρ) < ⊤ := by
    rw [hμ' _ ((Finset.measurable_sum _ fun x _ => (hgMeas x).pow_const 2).ennreal_ofReal)]
    exact lintegral_squares_lt_top μ _ hgrad
  have hmean : (∫⁻ u, ENNReal.ofReal (∑ x, u x ^ 2) ∂ρ) < ⊤ := by
    rw [lintegral_map (by fun_prop) ha]
    refine lintegral_squares_lt_top P _ fun x => ?_
    unfold a Matrix.mulVec dotProduct
    exact memLp_finsetSum _ fun y _ => (hupper y).const_mul _
  have hinit := coupling_initialDiscrepancy_lt_top S V hV.continuous.measurable ρ hDen' hmean hm
    (lintegral_squares_lt_top (centredGaussian S) _ (gaussian_coordinate_memLp hS.posSemidef))
  have hdir : couplingDirectionalScore S V ρ ≤ ENNReal.ofReal B := by
    refine iSup_le fun u => iSup_le fun hu => ?_
    have huM : Measurable (fun z => ENNReal.ofReal ((∑ x, u x * sitePartial x V z) ^ 2)) :=
      ((Finset.measurable_sum _ fun x _ => (measurable_const (a := u x)).mul (hgMeas x)).pow_const 2).ennreal_ofReal
    rw [hμ' _ huM]
    exact hscore u hu
  obtain ⟨η, hη, hη₁, hη₂, hηcost⟩ := coupling_one_link_bound hOne S V k smax ε
    (ENNReal.ofReal B) hS hV hcurv hsmax hform hε ρ hDen' hm hforce hinit hdir
  exact coupling_backward_gaussian_step P A D S C V hD hS.posSemidef hC hCov hG η
    hη₂ hη₁ μ hμ' _ hηcost

/-- At the terminal level, apply the link estimate with deterministic mean
zero to start the descending construction. -/
public theorem coupling_apply_terminal_link {X : Type} [Fintype X] [DecidableEq X]
    (hOne : OneLink.Stmt) (C : Matrix X X ℝ) (hC : C.PosDef)
    (V : (X → ℝ) → ℝ) (hV : ContDiff ℝ ∞ V) {k smax ε B : ℝ}
    (hcurv : ∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x')
    (hs : 0 < smax) (hform : FormLE C (smax • (1 : Matrix X X ℝ))) (hε : 0 < ε)
    (μ : Measure (X → ℝ)) (hμ : linkLaw C V 0 = μ)
    (hDen : HasGibbsDensity fun x => (1 / 2) * (x ⬝ᵥ (C⁻¹ *ᵥ x)) + V x)
    (hL : ∀ x : X, MemLp (fun z => z x) 2 μ)
    (hgrad : ∀ x : X, MemLp (sitePartial x V) 2 μ)
    (hscore : ∀ u : X → ℝ, ∑ x, u x ^ 2 = 1 →
      (∫⁻ z, ENNReal.ofReal ((∑ x, u x * sitePartial x V z) ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B) :
    ∃ Q : Measure ((X → ℝ) × (X → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = centredGaussian C ∧
      ∀ v : X → ℝ, eLpNorm (fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
        (ENNReal.ofReal ε + ENNReal.ofReal smax * ENNReal.ofReal B) *
          ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) := by
  let ρ := Measure.dirac (0 : X → ℝ)
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  have hDirac (p : (X → ℝ) → Prop) (h : p 0) : ∀ᵐ a ∂ρ, p a := by
    refine (ae_eq_dirac (a := (0 : X → ℝ)) id).mono fun a ha => ?_
    change a = 0 at ha
    rwa [ha]
  have hDen' : ∀ᵐ a ∂ρ, HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (C⁻¹ *ᵥ (φ - a))) + V φ :=
    hDirac _ (by simpa only [sub_zero] using hDen)
  have hNorm (f : (X → ℝ) → ℝ≥0∞) :
      (∫⁻ a, ∫⁻ x, f x ∂linkLaw C V a ∂ρ) = ∫⁻ x, f x ∂μ := by
    rw [show ρ = Measure.dirac 0 from rfl, lintegral_dirac, hμ]
  have hm : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, φ x ^ 2) ∂linkLaw C V a ∂ρ) < ⊤ := by
    rw [hNorm]
    exact lintegral_squares_lt_top μ _ hL
  have hforce : (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, sitePartial x V φ ^ 2) ∂linkLaw C V a ∂ρ) < ⊤ := by
    rw [hNorm]
    exact lintegral_squares_lt_top μ _ hgrad
  have hmean : (∫⁻ u, ENNReal.ofReal (∑ x, u x ^ 2) ∂ρ) < ⊤ := by
    rw [show ρ = Measure.dirac 0 from rfl, lintegral_dirac]
    simp
  have hinit := coupling_initialDiscrepancy_lt_top C V hV.continuous.measurable ρ hDen' hmean hm
    (lintegral_squares_lt_top (centredGaussian C) _ (gaussian_coordinate_memLp hC.posSemidef))
  have hdir : couplingDirectionalScore C V ρ ≤ ENNReal.ofReal B := by
    refine iSup_le fun u => iSup_le fun hu => ?_
    rw [hNorm]
    exact hscore u hu
  obtain ⟨κ, hκ, hκ₁, hκ₂, hκCost⟩ := coupling_one_link_bound hOne C V k smax ε
    (ENNReal.ofReal B) hC hV hcurv hs hform hε ρ hDen' hm hforce hinit hdir
  have hLeft : (κ 0).map Prod.fst = μ := by
    have hh := hκ₁.and (ae_eq_dirac (a := (0 : X → ℝ)) id)
    obtain ⟨a, ha, hz⟩ := hh.exists
    change a = 0 at hz
    subst a
    exact ha.trans hμ
  have hRight : (κ 0).map Prod.snd = centredGaussian C := by
    simpa only [sub_zero] using hκ₂ 0
  refine ⟨κ 0, inferInstance, hLeft, hRight, fun v => ?_⟩
  have hv : Measurable (fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)) := by
    unfold dotProduct
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hv.aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hpw (x : ℝ) : ENNReal.ofReal |x| ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [Real.enorm_eq_ofReal_abs, hpw]
  have hh := hκCost v
  rwa [show ρ = Measure.dirac 0 from rfl, lintegral_dirac] at hh

end Phi44.Proofs
