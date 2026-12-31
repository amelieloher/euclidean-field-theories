module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! The Gaussian lift to the spin law and its observation marginal,
paper lines 4607–4611. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs.Source

private theorem cast_field_add {N L : ℕ} (h : N = L) (u v : TorusField N) :
    castField h (u + v) = castField h u + castField h v := by
  subst L
  rfl

private theorem cast_field_measurable {N L : ℕ} (h : N = L) : Measurable (castField h) := by
  subst L
  exact measurable_id

private theorem cast_field_apply {N L : ℕ} (h : N = L) (u : TorusField N) (y : TorusSite L) :
    castField h u y = u (castSite h.symm y) := by
  subst L
  rfl

private theorem spin_mean_apply (Ch : ObservationChain) (j : ℕ) (hj : j ≤ Ch.M)
    (φ : TorusField (Ch.side 0)) :
    let e := Ch.extSide_spins j
    let A := Ch.meanMap 0 (j + 1) (by omega)
    castField e (A *ᵥ φ) =
      fun y => (Ch.spinBlockSum j hj *ᵥ φ) y / (Ch.b : ℝ) ^ j := by
  intro e A
  have hscale : Ch.extEll (0 + (j + 1)) / Ch.extEll 0 = (Ch.b : ℝ) ^ j := by
    rw [Nat.zero_add]
    change (Ch.b : ℝ) ^ j / 1 = _
    rw [div_one]
  funext y
  rw [cast_field_apply, div_eq_mul_inv]
  change (A *ᵥ φ) (castSite e.symm y) =
    ((Ch.blockSum 0 (j + 1) (by omega) *ᵥ φ) (castSite e.symm y)) * ((Ch.b : ℝ) ^ j)⁻¹
  rw [ObservationChain.blockSum, hscale]
  let φ' : TorusField (Ch.extSide 0) := φ
  change (A *ᵥ φ') (castSite e.symm y) =
    (((Ch.b : ℝ) ^ j • A) *ᵥ φ') (castSite e.symm y) * ((Ch.b : ℝ) ^ j)⁻¹
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change _ = ((Ch.b : ℝ) ^ j * (A *ᵥ φ) (castSite e.symm y)) * ((Ch.b : ℝ) ^ j)⁻¹
  have hb : (0 : ℝ) < Ch.b := by exact_mod_cast Ch.b_pos
  field_simp [pow_ne_zero _ hb.ne']
  rfl

/-- The joint law of the independent Gaussian noise and spins produces
the observed law when pushed forward by the affine observation. -/
public theorem spin_gaussian_mean (hL : LiftLaw.Stmt) (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side j)) := Ch.extLaw (j + 1)
    let ℓ := (b : ℝ) ^ j
    let B := Ch.spinBlockSum j hj
    ∃ η : Measure (TorusField (Ch.side j)), IsProbabilityMeasure η ∧
      (∀ φ, (Ch.forwardLaw 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) φ).map (castField (Ch.extSide_spins j)) =
        η.map (fun ξ => (fun y => (B *ᵥ φ) y / ℓ) + ξ)) ∧
      MeasurePreserving (fun p : TorusField (Ch.side 0) × TorusField (Ch.side j) =>
        (fun y => (B *ᵥ p.1) y / ℓ) + p.2) (μ.prod η) ν := by
  intro Ch μ ν ℓ B
  let e := Ch.extSide_spins j
  have he : 0 + (j + 1) ≤ Ch.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  obtain ⟨S, _, _, hLaw⟩ := hL Ch 0 (j + 1) he
  let γ := multivariateGaussian 0 S
  let ζ := fun ξ : EuclideanSpace ℝ (TorusSite (Ch.extSide (0 + (j + 1)))) => castField e (WithLp.ofLp ξ)
  have hζ : Measurable ζ := (cast_field_measurable e).comp (by fun_prop)
  let η := γ.map ζ
  have : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
  have hη : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hζ.aemeasurable).mpr ‹IsProbabilityMeasure γ›
  let P (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) :=
    (fun y => (B *ᵥ p.1) y / ℓ) + p.2
  have hP : Measurable P := by unfold P Matrix.mulVec dotProduct; fun_prop
  have hF (φ : TorusField (Ch.side 0)) :
      (Ch.forwardLaw 0 (j + 1) he φ).map (castField e) = η.map (fun ξ => P (φ, ξ)) := by
    rw [hLaw φ, Measure.map_map (cast_field_measurable e) (by fun_prop), Measure.map_map (by fun_prop) hζ]
    congr 1
    funext ξ
    change castField e (Ch.meanMap 0 (j + 1) he *ᵥ φ + _) = _
    rw [cast_field_add, spin_mean_apply]
    rfl
  refine ⟨η, hη, hF, ⟨hP, ?_⟩⟩
  have hMaj := TwoGrad.forwardLaw_marginal hD hCons b Q M mass g hg 0 (j + 1) he
  have hmap : (Ch.extLaw (0 + (j + 1))).map (castField e) = ν := by
    have hh {a d : ℕ} (h : a = d) : (Ch.extLaw a).map (castField (congrArg Ch.extSide h)) = Ch.extLaw d := by
      subst d
      exact Measure.map_id
    exact hh (Nat.zero_add (j + 1))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  change ∫⁻ y, f y ∂(μ.prod η).map P = ∫⁻ y, f y ∂ν
  rw [lintegral_map hf hP, lintegral_prod (fun p => f (P p)) (hf.comp hP).aemeasurable, ← hmap]
  rw [lintegral_map hf (cast_field_measurable e)]
  change (∫⁻ φ, ∫⁻ ξ, f (P (φ, ξ)) ∂η ∂μ) =
    ∫⁻ ψ, (f ∘ castField e) ψ ∂Ch.extLaw (0 + (j + 1))
  have hm : Ch.forwardLaw 0 (j + 1) he ∘ₘ μ = Ch.extLaw (0 + (j + 1)) := hMaj.2.2
  rw [← hm]
  have hbind := Measure.lintegral_bind (m := (show Measure (TorusField (Ch.extSide 0)) from μ))
    (show Measurable (Ch.forwardLaw 0 (j + 1) he) from hMaj.1).aemeasurable
    (hf.comp (cast_field_measurable e)).aemeasurable
  refine Eq.trans ?_ hbind.symm
  apply lintegral_congr
  intro φ
  rw [← lintegral_map hf (by fun_prop : Measurable (fun ξ => P (φ, ξ))), ← hF φ,
    lintegral_map hf (cast_field_measurable e)]
  rfl

end Phi44.Proofs.Source
