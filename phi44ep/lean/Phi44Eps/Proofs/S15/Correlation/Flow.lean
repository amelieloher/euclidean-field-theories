module

public import Phi44Eps.Defs.P1b.Langevin
public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S15.Correlation.Jensen
import Phi44Eps.Proofs.S15.Correlation.Tangent
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The time derivative of the covariance of a finite Langevin system

Paper `paper/phi44eps.tex`, lines 5741–5757 (Steps 1 and 2 of the proof of Lemma 15.7), for a finite system with a symmetric interaction `A` whose entries off the diagonal are at most zero.
Let `S t u w` be the solution at the time `t` as a function of the initial field `u` and the path `w` of the noise. Then `𝔼[φ(0,x) φ(t,y)] = ∫ u(x) S t u w y`, the derivative in `t` is
`-∫ ∂S t u w y / ∂u(x)`, and the bounds of the tangent flow (`tangent_bounds`) are integrated.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs.Correlation

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem fderiv_coord (y : X) (u : X → ℝ) : fderiv ℝ (fun φ : X → ℝ => φ y) u = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).fderiv

omit [DecidableEq X] in
private theorem growth_coord (y : X) : HasPolyGrowth fun φ : X → ℝ => φ y :=
  ⟨1, 1, fun φ => by
    rw [one_mul, pow_one]
    exact (norm_le_pi_norm φ y).trans (le_add_of_nonneg_left zero_le_one)⟩

private theorem isPolyC1_coord (y : X) : IsPolyC1 fun φ : X → ℝ => φ y := by
  refine isPolyC1_of_fderiv (contDiff_apply ℝ ℝ y) (growth_coord y) ?_
  rw [funext fun u => fderiv_coord y u]
  exact HasPolyGrowth.const _

omit [Fintype X] in
private theorem spinGradient_coord (x : X) (u : X → ℝ) : spinGradient (fun φ : X → ℝ => φ x) u = Pi.single x 1 := by
  funext z
  rw [spinGradient, fderiv_coord, ContinuousLinearMap.proj_apply]
  simp only [Pi.single_apply, eq_comm]

omit [DecidableEq X] in
/-- The initial field and the path of the noise have the law `μ ⊗ m`. -/
private theorem map_initial_noise {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
    {W : X → ℝ≥0 → Ω → ℝ} {φ₀ : Ω → X → ℝ} (h : IsNoiseWithInitialField μ W φ₀ P) :
    AEMeasurable (fun ω => (φ₀ ω, noiseDriver W ω)) P ∧ P.map (fun ω => (φ₀ ω, noiseDriver W ω)) = μ.prod (Wiener.wienerMeasure X) := by
  have hS2 : Measurable (WithLp.toLp 2 : (X → ℝ) → EuclideanSpace ℝ X) := (PiLp.continuous_toLp 2 _).measurable
  have hSo : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := (PiLp.continuous_ofLp 2 _).measurable
  obtain ⟨h1, h2⟩ := map_initial_noiseDriver h hS2
  refine ⟨(hSo.prodMap measurable_id).comp_aemeasurable h1, ?_⟩
  have e : (fun ω => (φ₀ ω, noiseDriver W ω)) = Prod.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) id ∘ fun ω => (WithLp.toLp 2 (φ₀ ω), noiseDriver W ω) := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (hSo.prodMap measurable_id).aemeasurable h1, h2, ← Measure.map_prod_map _ _ hSo measurable_id, Measure.map_map hSo hS2,
    Measure.map_id]
  congr 1
  exact Measure.map_id

/-- **The time derivative of the covariance of a finite system** (e.vol.tangent and lines 5747–5757). `K` is the solution of `K(t) = 1 - ∫₀ᵗ (A + m) K(s) ds`. -/
theorem finite_correlation_bounds {A : Matrix X X ℝ} (hA : A.IsSymm) (m : ℝ) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤)
    {J : Matrix X X ℝ} (hJdef : J = -(A + Matrix.diagonal fun _ => m)) (hoff : ∀ x y, x ≠ y → 0 ≤ J x y)
    {K : ℝ≥0 → Matrix X X ℝ} (hK : Continuous K) (hKeq : ∀ t x y, K t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (J * K s.toNNReal) x y)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → X → ℝ}
    (h : IsLangevinFrom A m g.toReal (ferroLaw g 0 J 0) W φ P) (x y : X) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (timeCorr φ P x y) t ∧ 0 ≤ -deriv (timeCorr φ P x y) t ∧ -deriv (timeCorr φ P x y) t ≤ K t.toNNReal y x ∧
      Real.exp (t * (J x x - 3 * g.toReal * ∫ u, u x ^ 2 ∂ferroLaw g 0 J 0)) ≤ -deriv (timeCorr φ P x x) t := by
  have hJ : J.IsSymm := by
    rw [hJdef]
    exact (hA.add (Matrix.isSymm_diagonal _)).neg
  obtain ⟨hU, hlaw, -, -, hpath⟩ := Phi44Eps.Proofs.spinEnergy X g 0 J 0 hg hg' hJ
  have hprob := hU.isProbabilityMeasure
  have hμ := integrable_rho_pow hU.moments
  rw [hlaw] at h ⊢
  set U := Phi44Eps.spinEnergy g 0 J 0 with hUdef
  let m' := Wiener.wienerMeasure X
  obtain ⟨S, hS, hid, hcomp⟩ := exists_randomFlow (B := (1 : Matrix X X ℝ)) (by simp) hU
  -- the flow is the family of the solutions
  have hsol (w : Wiener.WienerPath X) (u : X → ℝ) : S 0 u w = u ∧ IsDiffusionPath 1 U (fun x s => w s x) fun s => S s u w := by
    have hw (x : X) : Continuous fun s => w s x := (PiLp.continuous_apply 2 (fun _ : X => ℝ) x).comp w.continuous
    obtain ⟨v, ⟨hv0, hv⟩, -⟩ := (diffusionPathExistsUnique X 1 U (by simp) hU.contDiff hU.semiconvex).2 (fun x s => w s x) hw u
    have he : v = fun s => S s u w := funext fun s => hv0 ▸ hid (fun x s => w s x) w (fun _ => rfl) v hv s
    exact ⟨(congrFun he 0).symm.trans hv0, he ▸ hv⟩
  have hinv (s : ℝ≥0) : MeasurePreserving (fun z : (X → ℝ) × Wiener.WienerPath X => S s z.1 z.2) ((gibbsMeasure U).prod m') (gibbsMeasure U) :=
    ⟨hS.measurable s, hS.invariant s⟩
  have hsq (x : X) : HasPolyGrowth fun φ : X → ℝ => φ x ^ 2 := by simpa only [sq] using growth_mul (growth_coord x) (growth_coord x)
  have hsqm (x : X) : AEStronglyMeasurable (fun φ : X → ℝ => φ x ^ 2) (gibbsMeasure U) := (Continuous.pow (continuous_apply x) 2).aestronglyMeasurable
  -- the covariance
  have hcorr (x y : X) : timeCorr φ P x y = fun s : ℝ => ∫ u, u x * DiffusionGradient.average m' S s.toNNReal (fun φ => φ y) u ∂gibbsMeasure U := by
    funext s
    obtain ⟨hZ, hZlaw⟩ := map_initial_noise h.data
    have hsm : Measurable fun z : (X → ℝ) × Wiener.WienerPath X => z.1 x * S s.toNNReal z.1 z.2 y :=
      ((measurable_pi_apply x).comp measurable_fst).mul ((measurable_pi_apply y).comp (hS.measurable _))
    have hi : Integrable (fun z : (X → ℝ) × Wiener.WienerPath X => z.1 x * S s.toNNReal z.1 z.2 y) ((gibbsMeasure U).prod m') := by
      have h1 := (integrable_of_growth hμ (hsq x) (hsqm x)).comp_fst m'
      have h2 := (hinv s.toNNReal).integrable_comp_of_integrable (integrable_of_growth hμ (hsq y) (hsqm y))
      refine (h1.add h2).mono' hsm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply, Function.comp_apply]
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith only [sq_nonneg (z.1 x + S s.toNNReal z.1 z.2 y), sq_nonneg (z.1 x), sq_nonneg (S s.toNNReal z.1 z.2 y)]
      · nlinarith only [sq_nonneg (z.1 x - S s.toNNReal z.1 z.2 y), sq_nonneg (z.1 x), sq_nonneg (S s.toNNReal z.1 z.2 y)]
    have hae : (fun ω => φ 0 ω x * φ s.toNNReal ω y) =ᵐ[P]
        (fun z : (X → ℝ) × Wiener.WienerPath X => z.1 x * S s.toNNReal z.1 z.2 y) ∘ fun ω => (φ 0 ω, noiseDriver W ω) := by
      have h0 : ∀ᵐ ω ∂P, ∀ x, W x 0 ω = 0 := ae_all_iff.2 fun x => (h.data.noise.brownian x).eval_zero_ae_eq_zero
      filter_upwards [ae_continuous_noise h.data.noise, h.solution, h0] with ω hω hs h0
      have hs' := (hpath A m rfl hJdef (noisePath W ω) (fun t => φ t ω) h0).1 hs
      rw [Function.comp_apply, hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (fun t => φ t ω) hs' s.toNNReal]
    rw [timeCorr, integral_congr_ae hae]
    refine (integral_map hZ hsm.aestronglyMeasurable).symm.trans ?_
    rw [hZlaw, integral_prod _ hi]
    simp only [integral_const_mul]
    rfl
  -- the derivative in the initial value
  let G : X → X → (X → ℝ) × Wiener.WienerPath X → ℝ := fun x y z => fderiv ℝ (fun v => S t.toNNReal v z.2) z.1 (Pi.single x 1) y
  have hGb (x y : X) (z : (X → ℝ) × Wiener.WienerPath X) : (0 ≤ G x y z ∧ G x y z ≤ K t.toNNReal y x) ∧
      Real.exp (∫ s in (0 : ℝ)..t.toNNReal, (J x x - 3 * g.toReal * S s.toNNReal z.1 z.2 x ^ 2)) ≤ G x x z := by
    have hw (x : X) : Continuous fun s => z.2 s x := (PiLp.continuous_apply 2 (fun _ : X => ℝ) x).comp z.2.continuous
    obtain ⟨D, hD, hb, hl⟩ := tangent_bounds hg hg' hJ hoff hK hKeq hw (Φ := fun u s => S s u z.2) (fun u => hsol z.2 u) t.toNNReal z.1
    have hGD (x y : X) : G x y z = D y x := by
      simp only [G]
      rw [hD.fderiv]
      simp [Matrix.toLin'_apply]
    rw [hGD, hGD]
    exact ⟨hb y x, hl x⟩
  have hGm (x y : X) : Measurable (G x y) := by
    have h1 : Continuous (Function.uncurry fun (w : Wiener.WienerPath X) (v : X → ℝ) => S t.toNNReal v w) := (hS.continuous _).comp continuous_swap
    exact (measurable_pi_apply y).comp ((measurable_fderiv_apply_const_with_param ℝ h1 (Pi.single x 1)).comp measurable_swap)
  have hGi (x y : X) : Integrable (G x y) ((gibbsMeasure U).prod m') :=
    (integrable_const (K t.toNNReal y x)).mono' (hGm x y).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hGb x y z).1.1]
      exact (hGb x y z).1.2)
  have hder (x y : X) : HasDerivAt (timeCorr φ P x y) (-∫ z, G x y z ∂(gibbsMeasure U).prod m') t := by
    have h1 := hS.paired_derivative hμ 1 hcomp (isPolyC1_coord y) (isPolyC1_coord x) ht
    rw [← hcorr] at h1
    refine h1.congr_deriv ?_
    rw [integral_prod _ (hGi x y)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [Matrix.one_mulVec, spinGradient_coord, single_dotProduct, one_mul]
    rw [spinGradient, hS.fderiv_average hμ (isPolyC1_coord y), ContinuousLinearMap.integral_apply (hS.hasFDerivAt hμ (isPolyC1_coord y) _ u).1]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [RandomFlow.integrand, fderiv_coord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, G]
  refine ⟨(hder x y).differentiableAt, ?_, ?_, ?_⟩
  · rw [(hder x y).deriv, neg_neg]
    exact integral_nonneg fun z => (hGb x y z).1.1
  · rw [(hder x y).deriv, neg_neg]
    refine (integral_mono (hGi x y) (integrable_const _) fun z => (hGb x y z).1.2).trans_eq ?_
    simp
  · rw [(hder x x).deriv, neg_neg]
    have hi := integrable_of_growth hμ (hsq x) (hsqm x)
    have hq (s : ℝ≥0) : ∫ z, S s z.1 z.2 x ^ 2 ∂(gibbsMeasure U).prod m' = ∫ u, u x ^ 2 ∂gibbsMeasure U := by
      have h1 := integral_map (μ := (gibbsMeasure U).prod m') (hS.measurable s).aemeasurable (f := fun u : X → ℝ => u x ^ 2)
        (Continuous.pow (continuous_apply x) 2).aestronglyMeasurable
      rw [hS.invariant s] at h1
      exact h1.symm
    have h1 := exp_le_integral (ν := (gibbsMeasure U).prod m') (R := fun s z => S s z.1 z.2 x) (fun z => (continuous_apply x).comp (hsol z.2 z.1).2.continuous)
      (fun s => (measurable_pi_apply x).comp (hS.measurable s)) (fun s => (hinv s).integrable_comp_of_integrable hi) hq t.toNNReal (J x x) (3 * g.toReal)
      (hGi x x) fun z => (hGb x x z).2
    rwa [Real.coe_toNNReal t ht.le] at h1

end Phi44Eps.Proofs.Correlation
