module

public import KPZ.Proofs.Foundations.Flow.Existence.Jets
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.SmoothMeasurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A measurable representative of the flow at positive times

The semigroup property allows restarting over a fixed duration on each
compact interval away from the initial time. Tonelli then gives pathwise
time integrability of spatial derivative envelopes.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.FlowExistence

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {s : ℝ} {h : Ω → Height}

/-- A process of smooth periodic heights agreeing with the flow at each positive time. -/
public structure InteriorFlow (P : Measure Ω) (F : ℝ → Ω → Height) (s : ℝ) where
  height : ℝ × Ω → Height
  measurable_height : Measurable height
  smooth : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (height p)
  periodic : ∀ p, IsPeriodic l (height p)
  ae_eq : ∀ q, s < q → ∀ᵐ ω ∂P, height (q, ω) = F q ω

private theorem ae_smooth_flow (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    {q : ℝ} (hq : s < q) :
    ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (flow η d v ξ s q (h ω) ω) := by
  let τ := min (q - s) 1
  let a := q - τ
  have hτ : 0 < τ := lt_min (sub_pos.mpr hq) zero_lt_one
  have ha : s ≤ a := by
    dsimp [a, τ]
    linarith only [min_le_left (q - s) (1 : ℝ)]
  have he : q - a = τ := by dsimp [a]; ring
  obtain ⟨C, k, hk, hC⟩ := h2 η d l hd hdl hlt 0 τ v hτ
  obtain ⟨A, κ, hA, hκ, hκ01, hκE, hEA, hreg⟩ :=
    hC v hv le_rfl Ω P ξ hξ a q he.ge (he.trans_le (min_le_right _ _))
  have hb := h3 η d v l hd hv hdl hlt Ω P ξ hξ s a ha
  filter_upwards [hper, hb.2.2.1, hb.2.2.2.2.1 q (by linarith only [he, hτ]), hreg]
    with ω hω hperiod hcompose hregular
  rw [← hcompose (h ω) hω]
  exact (hregular _ (hperiod _ hω).1).2.2.1

public theorem exists_interiorFlow (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hm : Measurable h)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω)) :
    Nonempty (InteriorFlow (l := l) P (fun q ω => flow η d v ξ s q (h ω) ω) s) := by
  classical
  have hΨ (n : ℕ) := (h3 η d v l hd hv hdl hlt Ω P ξ hξ s (s + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))).2.1
  choose Ψ hΨm hΨe using hΨ
  let n (q : ℝ) := ⌈q - s⌉₊
  let U (p : ℝ × Ω) := Ψ (n p.1) ((p.1, h p.2), p.2)
  have hUm : Measurable U := by
    have hmap (k : ℕ) : Measurable fun p : ℝ × Ω => Ψ k ((p.1, h p.2), p.2) :=
      ((hΨm k).mono (by
        unfold MeasurableSpace.prod
        exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ.toIsWhiteNoise)))
        le_rfl).comp
        ((measurable_fst.prodMk (hm.comp measurable_snd)).prodMk measurable_snd)
    have hall : Measurable (fun z : ℕ × (ℝ × Ω) => Ψ z.1 ((z.2.1, h z.2.2), z.2.2)) :=
      measurable_from_prod_countable_right hmap
    exact hall.comp ((Nat.measurable_ceil.comp (measurable_fst.sub_const s)).prodMk measurable_id)
  let A : Set (ℝ × Ω) := U ⁻¹' ({u : Height | ContDiff ℝ (⊤ : ℕ∞) u} ∩ {u | IsPeriodic l u})
  have hAm : MeasurableSet A := hUm
    (StationaryProof.measurableSet_smooth.inter (Tools.measurableSet_isPeriodic l))
  refine ⟨⟨A.piecewise U 0, hUm.piecewise hAm measurable_const, ?_, ?_, ?_⟩⟩
  · intro p
    by_cases hp : p ∈ A
    · rw [piecewise_eq_of_mem A U 0 hp]
      exact hp.1
    · rw [piecewise_eq_of_notMem A U 0 hp]
      exact contDiff_const
  · intro p
    by_cases hp : p ∈ A
    · rw [piecewise_eq_of_mem A U 0 hp]
      exact hp.2
    · rw [piecewise_eq_of_notMem A U 0 hp]
      exact fun _ _ _ => rfl
  · intro q hq
    have hmem : q ∈ Icc s (s + n q) :=
      ⟨hq.le, by have := Nat.le_ceil (q - s); dsimp [n]; linarith only [this]⟩
    have hp := (h3 η d v l hd hv hdl hlt Ω P ξ hξ s q hq.le).2.2.1
    filter_upwards [hΨe (n q) q hmem, hp, hper, ae_smooth_flow h2 h3 hd hv hdl hlt hξ hper hq]
      with ω hrep hperiod hinit hsm
    have he : U (q, ω) = flow η d v ξ s q (h ω) ω := (hrep (h ω) hinit).symm
    rw [piecewise_eq_of_mem A U 0 (show (q, ω) ∈ A from
      ⟨he ▸ hsm, he ▸ (hperiod (h ω) hinit).1⟩), he]

/-- Countable expression for the supremum of a continuous jet's norm. -/
@[expose] public noncomputable def jetSup (j : ℕ) (u : Height) : ℝ≥0∞ :=
  ⨆ k : ℕ, ‖spatialJet j u (denseSeq Plane k)‖ₑ

public theorem measurable_jetSup (j : ℕ) : Measurable (jetSup j) :=
  Measurable.iSup fun k => ((ContinuousMap.measurable_eval (denseSeq Plane k)).comp
    (measurable_spatialJet j)).enorm

public theorem enorm_spatialJet_le (j : ℕ) (u : Height) (x : Plane) :
    ‖spatialJet j u x‖ₑ ≤ jetSup j u :=
  (denseRange_denseSeq Plane).induction_on x
    (isClosed_le (spatialJet j u).continuous.enorm continuous_const)
    (fun k => le_iSup (fun k => ‖spatialJet j u (denseSeq Plane k)‖ₑ) k)

public theorem jetSup_moment_on (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ s q (h ω) ω) s)
    {r : ℝ} (hr : s < r) {j : ℕ} (hj : 1 ≤ j) (p : ℕ) :
    ∃ C : ℝ, ∀ q, r ≤ q → ∫⁻ ω, jetSup j (U.height (q, ω)) ^ p ∂P ≤ ENNReal.ofReal C := by
  let τ := min (r - s) 1
  have hτ : 0 < τ := lt_min (sub_pos.mpr hr) zero_lt_one
  obtain ⟨C, k, hk, hC⟩ := h2 η d l hd hdl hlt j τ v hτ
  refine ⟨C p, fun q hq => ?_⟩
  let a := q - τ
  have ha : s ≤ a := by
    dsimp [a, τ]
    linarith only [min_le_left (r - s) (1 : ℝ), hq]
  have he : q - a = τ := by dsimp [a]; ring
  obtain ⟨A, κ, hA, hκ, hκ01, hκE, hEA, hreg⟩ :=
    hC v hv le_rfl Ω P ξ hξ a q he.ge (he.trans_le (min_le_right _ _))
  have hb := h3 η d v l hd hv hdl hlt Ω P ξ hξ s a ha
  refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (Real.exp ((p : ℝ) * A ω))) ?_).trans (hEA p)
  filter_upwards [hper, hb.2.2.1, hb.2.2.2.2.1 q (by linarith only [he, hτ]), hreg,
    U.ae_eq q (hr.trans_le hq)] with ω hω hperiod hcompose hregular hU
  obtain ⟨_, _, hs, hjet, _⟩ := hregular _ (hperiod _ hω).1
  have hbound : jetSup j (U.height (q, ω)) ≤ ENNReal.ofReal (Real.exp (A ω)) := by
    unfold jetSup
    apply iSup_le
    intro k
    rw [hU, ← hcompose (h ω) hω, spatialJet_apply j hs, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hjet j hj le_rfl _)
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  exact pow_le_pow_left' hbound p

public theorem ae_integrable_jetSup (h2 : FlowSmoothing.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hper : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ s q (h ω) ω) s)
    {r t : ℝ} (hr : s < r) {j : ℕ} (hj : 1 ≤ j) (p : ℕ) :
    ∀ᵐ ω ∂P, (∫⁻ q in Icc r t, jetSup j (U.height (q, ω)) ^ p) < ⊤ := by
  let μ : Measure ℝ := volume.restrict (Icc r t)
  let f (z : ℝ × Ω) := jetSup j (U.height z) ^ p
  have hfm : Measurable f := ((measurable_jetSup j).comp U.measurable_height).pow_const p
  obtain ⟨C, hC⟩ := jetSup_moment_on h2 h3 hd hv hdl hlt hξ hper U hr hj p
  have hfin : ∫⁻ z, f z ∂(μ.prod P) < ⊤ := by
    rw [lintegral_prod _ hfm.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_).trans_lt ?_
    · exact (ae_restrict_mem measurableSet_Icc).mono fun q hq => hC q hq.1
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
  rw [lintegral_prod_symm _ hfm.aemeasurable] at hfin
  exact ae_lt_top (hfm.lintegral_prod_left' (μ := μ)) hfin.ne

end KPZ.Foundations.FlowExistence
