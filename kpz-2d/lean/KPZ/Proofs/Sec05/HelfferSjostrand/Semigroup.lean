module

public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Continuity
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Law

/-!
# The derivative of the height semigroup

In (2.4) and (2.5), the derivative of the conditional expectation is `n_t(h)[a] =
E_h[DΦ(H_t)[J_{0,t} a]]` (Step 2 of Proposition 5.1). The Markov property gives `n_{δ+t}(h)[a]
= E_h[n_t(H_δ)[J_{0,δ} a]]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.Foundations.SemigroupDerivative

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

local notation "E" => PeriodicHeight l

private theorem mean_add (b : Parameters η d v ξ P) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hi : ∀ g, Integrable (fun ω => f (state η d v ξ (δ + t) g ω)) P) :
    mean η d v P ξ (δ + t) f = mean η d v P ξ δ (mean η d v P ξ t f) := by
  let F : Height → ℝ := fun h => f (toPeriodic l h)
  have hF : Measurable F := hf.continuous.measurable.comp
    (measurable_toPeriodic b.period_pos b.period_lt_top)
  funext g
  have he := scalar_semigroup (η := η) b.cutoff_pos b.strength_nonneg b.cutoff_le
    b.period_lt_top b.noise g.isPeriodic hδ ht hF (hi g)
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [b.ae_periodic hδ g.isPeriodic] with ω hw
  unfold mean
  exact congrArg (fun h : Height => ∫ z, F (flow η d v ξ 0 t h z) ∂P)
    (PeriodicHeight.toContinuousMap_toPeriodic b.period_pos b.period_lt_top hw).symm

private theorem derivative_add (b : Parameters η d v ξ P)
    (h1 : SmoothStart.Stmt) (h2 : FlowTangent.Stmt) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (g a : E) :
    Integrable (fun ω => sampleDerivative η d v ξ (mean η d v P ξ t f) δ g ω a) P ∧
      fderiv ℝ (mean η d v P ξ (δ + t) f) g a =
        ∫ ω, sampleDerivative η d v ξ (mean η d v P ξ t f) δ g ω a ∂P := by
  have hG := b.mean_contDiff h1 h2 hf hC hg ht
  obtain ⟨C', hC', hg'⟩ := b.mean_growth h1 h2 hf hC hg t
  have hh := hg' t ⟨ht, le_rfl⟩
  refine ⟨b.integrable_sample h1 h2 hG hh hδ g a, ?_⟩
  rw [mean_add b hf hδ ht (b.integrable_test h1 hf hC hg (add_nonneg hδ ht))]
  exact (b.fderiv_mean_apply h1 h2 hG hC' hh hδ g).2 a

private theorem raw_mean (b : Parameters η d v ξ P) (Φ : Height → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    onTorus l (fun h => ∫ ω, Φ (flow η d v ξ 0 t h ω) ∂P) =
      mean η d v P ξ t (onTorus l Φ) := by
  funext g
  change (∫ ω, Φ (flow η d v ξ 0 t g.1.toContinuousMap ω) ∂P) =
    ∫ ω, onTorus l Φ (state η d v ξ t g ω) ∂P
  apply integral_congr_ae
  filter_upwards [b.ae_periodic ht g.isPeriodic] with ω hw
  exact (PeriodicHeight.onTorus_toPeriodic b.period_pos b.period_lt_top Φ hw).symm

private theorem field_eq (b : Parameters η d v ξ P) (Φ : Height → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (h : Height) :
    fieldDeriv η d v P ξ t Φ h =
      fderiv ℝ (mean η d v P ξ t (onTorus l Φ)) (toPeriodic l h) := by
  unfold fieldDeriv
  rw [raw_mean b Φ ht]

private theorem raw_formulas (b : Parameters η d v ξ P)
    (h1 : SmoothStart.Stmt) (h2 : FlowTangent.Stmt) {Φ : Height → ℝ}
    (hf : ContDiff ℝ 1 (onTorus l Φ)) {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hg : ∀ z, ‖fderiv ℝ (onTorus l Φ) z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) {h : Height} (hh : IsPeriodic l h) :
    Integrable (fun ω => Φ (flow η d v ξ 0 t h ω)) P ∧
    ∀ a : E,
      let X := fun ω => fderiv ℝ (onTorus l Φ) (toPeriodic l (flow η d v ξ 0 t h ω))
        (flowTangent η d v ξ 0 t h ω a)
      let Y := fun (δ : ℝ) ω => fieldDeriv η d v P ξ t Φ (flow η d v ξ 0 δ h ω)
        (flowTangent η d v ξ 0 δ h ω a)
      Integrable X P ∧ fieldDeriv η d v P ξ t Φ h a = ∫ ω, X ω ∂P ∧
      ∀ δ : ℝ, 0 ≤ δ → Integrable (Y δ) P ∧
        fieldDeriv η d v P ξ (δ + t) Φ h a = ∫ ω, Y δ ω ∂P := by
  let g := toPeriodic l h
  have hrep : g.1.toContinuousMap = h :=
    PeriodicHeight.toContinuousMap_toPeriodic b.period_pos b.period_lt_top hh
  have hi := b.integrable_test h1 hf hC hg ht g
  refine ⟨hi.congr ?_, fun a => ?_⟩
  · filter_upwards [b.ae_periodic ht hh] with ω hw
    change onTorus l Φ (toPeriodic l (flow η d v ξ 0 t g.1.toContinuousMap ω)) = _
    rw [hrep]
    exact PeriodicHeight.onTorus_toPeriodic b.period_pos b.period_lt_top Φ hw
  · dsimp only
    have hX : (fun ω => sampleDerivative η d v ξ (onTorus l Φ) t g ω a) =
        (fun ω => fderiv ℝ (onTorus l Φ) (toPeriodic l (flow η d v ξ 0 t h ω))
          (flowTangent η d v ξ 0 t h ω a)) := by
      funext ω
      change fderiv ℝ (onTorus l Φ) (toPeriodic l (flow η d v ξ 0 t g.1.toContinuousMap ω))
        (flowTangent η d v ξ 0 t g.1.toContinuousMap ω a) = _
      rw [hrep]
    have hI := b.integrable_sample h1 h2 hf hg ht g a
    have hE := (b.fderiv_mean_apply h1 h2 hf hC hg ht g).2 a
    rw [hX] at hI hE
    refine ⟨hI, (congrArg (fun L : E →L[ℝ] ℝ => L a) (field_eq b Φ ht h)).trans hE, ?_⟩
    intro δ hδ
    have hY : (fun ω => sampleDerivative η d v ξ (mean η d v P ξ t (onTorus l Φ)) δ g ω a) =
        (fun ω => fieldDeriv η d v P ξ t Φ (flow η d v ξ 0 δ h ω)
          (flowTangent η d v ξ 0 δ h ω a)) := by
      funext ω
      change fderiv ℝ (mean η d v P ξ t (onTorus l Φ))
        (toPeriodic l (flow η d v ξ 0 δ g.1.toContinuousMap ω))
        (flowTangent η d v ξ 0 δ g.1.toContinuousMap ω a) = _
      rw [hrep, field_eq b Φ ht]
    obtain ⟨hI', hE'⟩ := derivative_add b h1 h2 hf hC hg hδ ht g a
    rw [hY] at hI' hE'
    exact ⟨hI', (congrArg (fun L : E →L[ℝ] ℝ => L a)
      (field_eq b Φ (add_nonneg hδ ht) h)).trans hE'⟩

end KPZ.Foundations.SemigroupDerivative

namespace KPZ.Foundations

open SemigroupDerivative

/-- The derivative of the conditional expectation in (2.4) and (2.5), its continuity, and its
composition law from the Markov property. -/
public theorem semigroupDerivative_of (h1 : SmoothStart.Stmt) (h2 : FlowTangent.Stmt) :
    SemigroupDerivative.Stmt := by
  intro η d v l hd hv hdl hlt Ω mΩ P hP ξ hξ Φ hf hpoly
  let b : Parameters η d v ξ P := ⟨hd, hv, hdl, hlt, hξ⟩
  obtain ⟨C, N, hg⟩ := hpoly
  have hC : 0 ≤ C := by
    simpa only [norm_zero, add_zero, one_pow, mul_one] using (norm_nonneg _).trans (hg 0)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨(raw_mean b Φ ht).symm ▸ b.mean_contDiff h1 h2 hf hC hg ht,
      fun h hh => raw_formulas b h1 h2 hf hC hg ht hh⟩
  · intro T
    obtain ⟨K, _, hK⟩ := b.mean_growth h1 h2 hf hC hg T
    exact ⟨K, N, fun t ht h _ => (field_eq b Φ ht.1 h).symm ▸ hK t ht (toPeriodic l h)⟩
  · intro K hK t ht h _
    exact (field_eq b Φ ht h).symm ▸ b.mean_norm_le h1 h2 hf hC hg hK ht (toPeriodic l h)
  · intro a q hq
    have he : ∀ p ∈ (Ici 0 ×ˢ univ : Set (ℝ × PeriodicHeight l)),
        fderiv ℝ (mean η d v P ξ p.1 (onTorus l Φ)) p.2 a =
          fieldDeriv η d v P ξ p.1 Φ p.2.1.toContinuousMap a := by
      intro p hp
      rw [field_eq b Φ hp.1 p.2.1.toContinuousMap]
      exact congrArg (fun z => fderiv ℝ (mean η d v P ξ p.1 (onTorus l Φ)) z a)
        (PeriodicHeight.toPeriodic_coe p.2).symm
    exact ((b.mean_direction_continuous h1 h2 hf hC hg a).congr
      (fun p hp => (he p hp).symm)) q hq
  · intro t ht g
    apply (b.mean_mixed h1 h2 hf hC hg ht g).congr'
    have hq : ∀ᶠ q : ℝ × PeriodicHeight l in (𝓝[Ici 0] t ×ˢ 𝓝 g), 0 ≤ q.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hq] with q hq'
    rw [field_eq b Φ hq' q.2.1.toContinuousMap, field_eq b Φ hq' g.1.toContinuousMap]
    rw [show toPeriodic l q.2.1.toContinuousMap = q.2 from PeriodicHeight.toPeriodic_coe q.2,
      show toPeriodic l g.1.toContinuousMap = g from PeriodicHeight.toPeriodic_coe g]

end KPZ.Foundations
