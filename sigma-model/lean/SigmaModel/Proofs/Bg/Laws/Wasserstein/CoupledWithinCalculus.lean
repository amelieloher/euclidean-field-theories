module

public import SigmaModel.Statements.Bg.Laws.PathCalculus
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.Wasserstein
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Calculus for coupled path laws

Proves `CoupledWithinCalculus.Stmt` for the joint path cost at L505–L507 and
the interpolation and projection arguments at L8268–L8278 and L8299–L8304.
The triangle bound uses the product distance in `WithLp 2`.



-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.Bg

namespace CoupledWithinCalculus

variable {A S T : Type*}
  [PseudoEMetricSpace A] [PseudoEMetricSpace S] [PseudoEMetricSpace T]

private noncomputable def cost (p q : A × S) : ℝ≥0∞ := edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2

private theorem cost_eq (p q : A × S) :
    cost p q = edist (WithLp.toLp 2 p) (WithLp.toLp 2 q) ^ 2 := by
  rw [← ENNReal.rpow_two, WithLp.prod_edist_eq_add (by norm_num), ← ENNReal.rpow_mul]
  simp [cost]

variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace T]

private theorem symm (μ ν : Measure (A × S)) (c : ℝ) :
    CoupledWithin μ ν c → CoupledWithin ν μ c := by
  rintro ⟨π, D, h₁, h₂, hD, hle, hint⟩
  refine ⟨π.map Prod.swap, D ∘ Prod.swap, ?_, ?_, hD.comp measurable_swap, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h₂
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h₁
  · have hs : MeasurePreserving Prod.swap (π.map Prod.swap) π :=
      ⟨measurable_swap, by rw [Measure.map_map measurable_swap measurable_swap]; simp⟩
    filter_upwards [hs.quasiMeasurePreserving.ae hle] with p hp
    simpa [edist_comm] using hp
  · rw [lintegral_map (hD.comp measurable_swap) measurable_swap]
    simpa [Function.comp_def] using hint

variable [SecondCountableTopology A] [BorelSpace A]

private theorem measurable_cost [SecondCountableTopology S] [BorelSpace S] :
    Measurable fun p : (A × S) × (A × S) => cost p.1 p.2 := by
  unfold cost
  have h₁ : Measurable fun p : (A × S) × (A × S) => edist p.1.1 p.2.1 :=
    Measurable.edist (by fun_prop) (by fun_prop)
  have h₂ : Measurable fun p : (A × S) × (A × S) => edist p.1.2 p.2.2 :=
    Measurable.edist (by fun_prop) (by fun_prop)
  exact (h₁.pow_const 2).add (h₂.pow_const 2)

private theorem map_lipschitz [SecondCountableTopology T] [BorelSpace T]
    (μ ν : Measure (A × S)) (c : ℝ) (L : ℝ≥0) (F : A × S → A × T)
    (hF : Measurable F) (hL : ∀ p q, cost (F p) (F q) ≤ (L : ℝ≥0∞) ^ 2 * cost p q) :
    CoupledWithin μ ν c → CoupledWithin (μ.map F) (ν.map F) (L * c) := by
  rintro ⟨π, D, h₁, h₂, hD, hle, hint⟩
  have hFF : Measurable (Prod.map F F) := hF.prodMap hF
  refine ⟨π.map (Prod.map F F), fun p => cost p.1 p.2, ?_, ?_,
    measurable_cost, ae_of_all _ fun p => le_rfl, ?_⟩
  · rw [Measure.map_map measurable_fst hFF, ← h₁, Measure.map_map hF measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hFF, ← h₂, Measure.map_map hF measurable_snd]
    rfl
  · rw [lintegral_map measurable_cost hFF]
    calc
      ∫⁻ p, cost (F p.1) (F p.2) ∂π ≤ ∫⁻ p, (L : ℝ≥0∞) ^ 2 * D p ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [hle] with p hp
        exact (hL p.1 p.2).trans (mul_le_mul_right hp _)
      _ = (L : ℝ≥0∞) ^ 2 * ∫⁻ p, D p ∂π := lintegral_const_mul _ hD
      _ ≤ (L : ℝ≥0∞) ^ 2 * ENNReal.ofReal (c ^ 2) := mul_le_mul_right hint _
      _ = ENNReal.ofReal ((L * c) ^ 2) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow L.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

variable [SecondCountableTopology S] [BorelSpace S]

private theorem measurable_quadrature_edist :
    Measurable fun p : (A × S) × (A × S) => edist (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) := by
  convert (measurable_cost (A := A) (S := S)).pow_const (1 / 2 : ℝ) using 1
  funext p
  simp only [cost_eq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem of_joint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z Z' : Ω → A × S) (c : ℝ) (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P)
    (h : ∫⁻ o, cost (Z o) (Z' o) ∂P ≤ ENNReal.ofReal (c ^ 2)) :
    CoupledWithin (P.map Z) (P.map Z') c := by
  have hm : AEMeasurable (fun o => (Z o, Z' o)) P := hZ.prodMk hZ'
  refine ⟨P.map fun o => (Z o, Z' o), fun p => cost p.1 p.2, ?_, ?_,
    measurable_cost, ae_of_all _ fun p => le_rfl, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]
    rfl
  · rw [lintegral_map' measurable_cost.aemeasurable hm]
    exact h

private theorem root_le_of_le_sq {x : ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (h : x ≤ ENNReal.ofReal (c ^ 2)) :
    x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c := by
  calc
    x ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (c ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal c := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]

private theorem glued_cost_bound (γ : Measure ((A × S) × (A × S) × (A × S))) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : ∫⁻ p, cost p.1 p.2.1 ∂γ ≤ ENNReal.ofReal (c ^ 2))
    (h₂ : ∫⁻ p, cost p.2.1 p.2.2 ∂γ ≤ ENNReal.ofReal (d ^ 2)) :
    ∫⁻ p, cost p.1 p.2.2 ∂γ ≤ ENNReal.ofReal ((c + d) ^ 2) := by
  have hr : (∫⁻ p, cost p.1 p.2.2 ∂γ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (c + d) := by
    rw [ENNReal.ofReal_add hc hd]
    have htriangle := Wasserstein.rms_edist_triangle (P := γ)
      (f := fun p => WithLp.toLp 2 p.1) (g := fun p => WithLp.toLp 2 p.2.1)
      (h := fun p => WithLp.toLp 2 p.2.2)
      (measurable_quadrature_edist.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aemeasurable
      (measurable_quadrature_edist.comp measurable_snd).aemeasurable
    simp only [← cost_eq] at htriangle
    exact htriangle.trans (add_le_add (root_le_of_le_sq hc h₁) (root_le_of_le_sq hd h₂))
  calc
    ∫⁻ p, cost p.1 p.2.2 ∂γ = ((∫⁻ p, cost p.1 p.2.2 ∂γ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    _ ≤ ENNReal.ofReal (c + d) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hr (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (add_nonneg hc hd) (by norm_num)]
      norm_num

private theorem triangle [StandardBorelSpace A] [StandardBorelSpace S]
    (μ ν ξ : Measure (A × S)) [IsProbabilityMeasure ν] (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    CoupledWithin μ ν c → CoupledWithin ν ξ d → CoupledWithin μ ξ (c + d) := by
  rintro ⟨π, D, hπ₁, hπ₂, _, hle, hint⟩ ⟨σ, D', hσ₁, hσ₂, _, hle', hint'⟩
  have hπ : IsCoupling μ ν π := ⟨hπ₁, hπ₂⟩
  have hσ : IsCoupling ν ξ σ := ⟨hσ₁, hσ₂⟩
  obtain ⟨γ, hγ₁, hγ₂⟩ := CouplingGlue.proof (A × S) (A × S) (A × S) μ ν ξ π σ hπ hσ
  have hends := CouplingGlue.endpoints hπ hσ hγ₁ hγ₂
  refine ⟨γ.map fun p => (p.1, p.2.2), fun p => cost p.1 p.2, hends.1, hends.2,
    measurable_cost, ae_of_all _ fun p => le_rfl, ?_⟩
  rw [lintegral_map measurable_cost (by fun_prop)]
  have h₁ : ∫⁻ p, cost p.1 p.2.1 ∂γ ≤ ENNReal.ofReal (c ^ 2) := by
    calc
      ∫⁻ p, cost p.1 p.2.1 ∂γ = ∫⁻ p, cost p.1 p.2 ∂π := by
        rw [← hγ₁, lintegral_map measurable_cost (by fun_prop)]
      _ ≤ _ := (lintegral_mono_ae hle).trans hint
  have h₂ : ∫⁻ p, cost p.2.1 p.2.2 ∂γ ≤ ENNReal.ofReal (d ^ 2) := by
    calc
      ∫⁻ p, cost p.2.1 p.2.2 ∂γ = ∫⁻ p, cost p.1 p.2 ∂σ := by
        rw [← hγ₂, lintegral_map measurable_cost measurable_snd]
      _ ≤ _ := (lintegral_mono_ae hle').trans hint'
  exact glued_cost_bound γ hc hd h₁ h₂

end CoupledWithinCalculus

open CoupledWithinCalculus in
theorem CoupledWithinCalculus.proof : CoupledWithinCalculus.Stmt := by
  intro A S T _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun _ _ P Z Z' c => of_joint P Z Z' c, symm, map_lipschitz, ?_⟩
  intro _ _ μ ν ξ _ c d
  exact triangle μ ν ξ c d

end SigmaModel.Bg
