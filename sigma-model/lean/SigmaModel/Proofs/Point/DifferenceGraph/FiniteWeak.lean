module

public import SigmaModel.Proofs.Point.DifferenceGraph.Rotation

/-! Identification of weak rotation derivatives by the smooth product averages,
with the energy in the original finite marginal (L7429–L7435). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

/-- Two finite measures with mutually bounded densities. -/
structure ComparableMeasures {X : Type*} [MeasurableSpace X] (μ ν : Measure X) where
  c : ℝ≥0∞
  finite : c ≠ ∞
  le : μ ≤ c • ν
  ge : ν ≤ c • μ

namespace ComparableMeasures

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- Transfer square-integrable representatives from the first measure to the second. -/
def forward (h : ComparableMeasures μ ν) : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 ν :=
  Lp.LpToLpOfMeasureLeSMul h.finite h.ge

/-- The inverse transfer. -/
def backward (h : ComparableMeasures μ ν) : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul h.finite h.le

theorem forward_ae (h : ComparableMeasures μ ν) (f : Lp ℂ 2 μ) :
    h.forward f =ᵐ[ν] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.ge f

theorem backward_ae (h : ComparableMeasures μ ν) (f : Lp ℂ 2 ν) :
    h.backward f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.le f

theorem forward_backward (h : ComparableMeasures μ ν) (f : Lp ℂ 2 ν) :
    h.forward (h.backward f) = f := by
  apply Lp.ext
  exact (h.forward_ae _).trans ((Measure.absolutelyContinuous_of_le_smul h.ge).ae_eq
    (h.backward_ae f))

theorem backward_forward (h : ComparableMeasures μ ν) (f : Lp ℂ 2 μ) :
    h.backward (h.forward f) = f := by
  apply Lp.ext
  exact (h.backward_ae _).trans ((Measure.absolutelyContinuous_of_le_smul h.le).ae_eq
    (h.forward_ae f))

end ComparableMeasures

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {n : ℕ}
local notation "area" => productUnif ι n

/-- The rotation quotient considered in the weighted law. -/
def weightedQuotient {ν : Measure (Config ι n)} (h : ComparableMeasures ν area)
    (x : ι) (τ : RotPlane n) (θ : ℝ) (F : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  h.backward (quotient x τ θ (h.forward F))

theorem weightedQuotient_ae {ν : Measure (Config ι n)} (h : ComparableMeasures ν area)
    (x : ι) (τ : RotPlane n) (θ : ℝ) (F : Lp ℂ 2 ν) :
    weightedQuotient h x τ θ F =ᵐ[ν] fun q => θ⁻¹ • (F (move x τ θ q) - F q) := by
  have hab := Measure.absolutelyContinuous_of_le_smul h.le
  refine ((h.backward_ae _).trans (hab.ae_eq (quotient_ae x τ θ (h.forward F)))).trans ?_
  have hf := h.forward_ae F
  have hm := move_preserving x τ θ
  have hf' : ∀ᵐ q ∂area, h.forward F (move x τ θ q) = F (move x τ θ q) :=
    ae_of_ae_map hm.measurable.aemeasurable (show h.forward F =ᵐ[Measure.map (move x τ θ) area] F by
      rw [hm.map_eq]; exact hf)
  filter_upwards [hab.ae_eq hf, hab.ae_eq hf'] with q h₁ h₂
  rw [h₁, h₂]

private theorem weightedQuotient_forward {ν : Measure (Config ι n)}
    (h : ComparableMeasures ν area) (x : ι) (τ : RotPlane n) (θ : ℝ) (F : Lp ℂ 2 ν) :
    h.forward (weightedQuotient h x τ θ F) = quotient x τ θ (h.forward F) :=
  h.forward_backward _

/-- A bounded family of weighted difference quotients determines the weak derivatives.
Every smooth zonal average has these derivatives averaged by the same kernel. -/
theorem finite_weak_derivatives {ν : Measure (Config ι n)} [IsFiniteMeasure area]
    (h : ComparableMeasures ν area) (hn : 0 < n) (x : ι) (τ : RotPlane n)
    (F : J → Lp ℂ 2 ν) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ δ > 0, ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ∑ j, ‖weightedQuotient h x τ θ (F j)‖ ^ 2 ≤ K + δ) :
    ∃ D : J → Lp ℂ 2 ν, (∑ j, ‖D j‖ ^ 2 ≤ K) ∧
      ∀ (o : Sph n) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 → ∀ j q,
        fderiv ℝ (smoothAverage o ε (h.forward (F j))) (ambientConfig q)
          (Pi.single x (planeGenerator τ (q x : Amb n))) =
        smoothAverage o ε (h.forward (D j)) (ambientConfig q) := by
  let H := PiLp 2 (fun _ : J => Lp ℂ 2 ν)
  let V (θ : ℝ) : H := WithLp.toLp 2 fun j => weightedQuotient h x τ θ (F j)
  have hV (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ‖V θ‖ ≤ Real.sqrt K + δ := by
    filter_upwards [hb (δ ^ 2) (by positivity)] with θ hθ
    have hv : ‖V θ‖ ^ 2 ≤ K + δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact hθ
    have hs := Real.sq_sqrt hK
    have hsd := mul_nonneg (Real.sqrt_nonneg K) hδ.le
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    nlinarith
  obtain ⟨d, hd, htest⟩ := weak_cluster_of_eventually_norm_le V (Real.sqrt K) hV
  refine ⟨fun j => d.ofLp j, ?_, ?_⟩
  · rw [← PiLp.norm_sq_eq_of_L2]
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (Real.sq_sqrt hK)
  · intro o ε hε hε' j q
    let L : H →L[ℝ] ℂ := (kernelEvaluation o hε q).comp
      (h.forward.comp (PiLp.proj 2 (fun _ : J => Lp ℂ 2 ν) j))
    let r := fderiv ℝ (smoothAverage o ε (h.forward (F j))) (ambientConfig q)
      (Pi.single x (planeGenerator τ (q x : Amb n)))
    have he (θ : ℝ) : L (V θ) =
        kernelEvaluation o hε q (quotient x τ θ (h.forward (F j))) := by
      change kernelEvaluation o hε q (h.forward (weightedQuotient h x τ θ (F j))) = _
      rw [weightedQuotient_forward]
    have ht : Tendsto (fun θ => L (V θ)) (𝓝[≠] 0) (𝓝 r) := by
      simpa only [he] using average_quotient_tendsto o hn hε hε' x τ (h.forward (F j)) q
    have hr := htest (Complex.reCLM.comp L) r.re (Complex.reCLM.continuous.tendsto r |>.comp ht)
    have hi := htest (Complex.imCLM.comp L) r.im (Complex.imCLM.continuous.tendsto r |>.comp ht)
    have hr' : L d = r := Complex.ext hr hi
    change kernelEvaluation o hε q (h.forward (d.ofLp j)) = r at hr'
    rw [kernelEvaluation_eq o hε] at hr'
    exact hr'.symm

end

end SigmaModel.DifferenceGraph
