module

public import Phi44Eps.Proofs.Foundations.Reversible.PathLaw.ChainReversal
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianSemigroup
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Restart
import Phi44Eps.Proofs.Foundations.Reversible.Flow.WienerRestart
import Mathlib.Probability.Independence.Basic

/-!
# The Markov property of the stationary gradient diffusion

Finite-dimensional marginals of the diffusion `dX = -∇Ψ(X) dt + √2 dB` started from a probability measure
`ν` which is invariant for the transition kernels: the expectation of a product of test functions at
increasing times is the nested kernel integral of the operator word `itemOps`.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.Reversible.PathLaw

open Phi44Eps.Proofs.Reversible.Flow Phi44Eps.Proofs.Reversible.Wiener

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

/-- The driver stopped at time `s`. -/
@[expose] def pastPath (s : ℝ≥0) (w : WienerPath ι) : WienerPath ι :=
  ⟨fun t => w (min t s), w.continuous.comp (continuous_id.min continuous_const)⟩

theorem continuous_pastPath (s : ℝ≥0) : Continuous (pastPath (ι := ι) s) :=
  ContinuousMap.continuous_precomp
    (⟨fun t => min t s, continuous_id.min continuous_const⟩ : C(ℝ≥0, ℝ≥0))

theorem measurable_pastPath_filtration (s : ℝ≥0) :
    Measurable[wienerFiltration ι s] (pastPath s : WienerPath ι → WienerPath ι) := by
  have hm : Measurable[wienerFiltration ι s] (fun w : WienerPath ι => fun t => w (min t s)) := by
    let : MeasurableSpace (WienerPath ι) := wienerFiltration ι s
    apply measurable_pi_iff.2
    intro t
    exact measurable_eval_wienerFiltration (ι := ι) (min_le_right t s)
  apply Measurable.of_comap_le
  have he := congrArg (fun m : MeasurableSpace (WienerPath ι) => m.comap (pastPath s))
    (Wiener.measurableSpace_eq_comap_coe (ι := ι))
  exact he.le.trans (by
    rw [MeasurableSpace.comap_comp]
    exact hm.comap_le)

theorem indepFun_past_shift (s : ℝ≥0) :
    IndepFun (pastPath s) (semigroupShiftDriver s : WienerPath ι → WienerPath ι)
      (wienerMeasure ι) :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (semigroupShiftDriver_indep_past ι s)
      (measurable_pastPath_filtration s).comap_le)

theorem lintegral_comp_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → α} {V : Ω → β}
    (hP : Measurable P) (hV : Measurable V) (hind : IndepFun P V μ)
    {Φ : α × β → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (P ω, V ω) ∂μ = ∫⁻ a, ∫⁻ b, Φ (a, b) ∂(μ.map V) ∂(μ.map P) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hV.aemeasurable).1 hind
  have hPV : Measurable (fun ω => (P ω, V ω)) := hP.prodMk hV
  have : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (μ.map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 ‹_›
  rw [← lintegral_map hΦ hPV, h, lintegral_prod _ hΦ.aemeasurable]

/-- The state at time `t` of the gradient diffusion started at `x`, driven by `√2 w`. -/
@[expose] noncomputable def diffState (t : ℝ≥0) (ω : EuclideanSpace ℝ ι × WienerPath ι) :
    EuclideanSpace ℝ ι :=
  gradientDiffusionPath Ψ hΨ K hess ω.1 (Real.sqrt 2 • ω.2) t

theorem measurable_diffState (t : ℝ≥0) : Measurable (diffState Ψ hΨ K hess (ι := ι) t) :=
  ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
    (f := fun p : EuclideanSpace ℝ ι × WienerPath ι => (p.1, Real.sqrt 2 • p.2))
    (continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd))).measurable

theorem diffState_past (s t : ℝ≥0) (hts : t ≤ s) (x : EuclideanSpace ℝ ι) (w : WienerPath ι) :
    diffState Ψ hΨ K hess t (x, pastPath s w) = diffState Ψ hΨ K hess t (x, w) := by
  refine (gradientDiffusionPath_eq_of_eqOn Ψ hΨ K hess x _ _ t fun r hr => ?_).symm
  simp only [ContinuousMap.smul_apply, pastPath, ContinuousMap.coe_mk]
  rw [min_eq_left (show r ≤ s from (show r ≤ t from hr).trans hts)]

theorem diffState_restart (s δ : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : WienerPath ι) :
    diffState Ψ hΨ K hess (s + δ) (x, w) =
      gradientDiffusionPath Ψ hΨ K hess (diffState Ψ hΨ K hess s (x, w))
        (Real.sqrt 2 • semigroupShiftDriver s w) δ := by
  have h := gradientDiffusionPath_restart Ψ hΨ K hess x (Real.sqrt 2 • w) s δ
  have hshift : semigroupShiftDriver s (Real.sqrt 2 • w) =
      Real.sqrt 2 • semigroupShiftDriver s w := by
    apply ContinuousMap.ext
    intro u
    change Real.sqrt 2 • w (s + u) - Real.sqrt 2 • w s = Real.sqrt 2 • (w (s + u) - w s)
    rw [smul_sub]
  rw [hshift] at h
  exact h

theorem lintegral_brownianKernel {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (δ : ℝ≥0) (y : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(gradientBrownianKernel Ψ hΨ K hess δ y) =
      ∫⁻ v, f (gradientDiffusionPath Ψ hΨ K hess y (Real.sqrt 2 • v) δ) ∂(wienerMeasure ι) := by
  rw [gradientBrownianKernel_apply, lintegral_map hf]
  exact ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess δ).comp
    (f := fun p : WienerPath ι => (y, Real.sqrt 2 • p))
    (continuous_const.prodMk (continuous_const_smul _))).measurable

theorem continuous_diffState_right (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Continuous (fun p : WienerPath ι => diffState Ψ hΨ K hess t (x, p)) :=
  (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
    (f := fun p : WienerPath ι => (x, Real.sqrt 2 • p))
    (continuous_const.prodMk (continuous_const_smul _))

/-- One step of the Markov property: the future increment is independent of the past. -/
theorem markov_step (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] (s δ : ℝ≥0)
    {G : EuclideanSpace ℝ ι × WienerPath ι → ℝ≥0∞} (hG : Measurable G)
    {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, G (ω.1, pastPath s ω.2) * f (diffState Ψ hΨ K hess (s + δ) ω)
        ∂(ν.prod (wienerMeasure ι)) =
      ∫⁻ ω, G (ω.1, pastPath s ω.2) *
        kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s ω)
        ∂(ν.prod (wienerMeasure ι)) := by
  have hpast : Measurable (fun ω : EuclideanSpace ℝ ι × WienerPath ι => (ω.1, pastPath s ω.2)) :=
    measurable_fst.prodMk ((continuous_pastPath s).measurable.comp measurable_snd)
  have hTf : Measurable (kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f) :=
    hf.lintegral_kernel
  have hm1 : Measurable (fun ω : EuclideanSpace ℝ ι × WienerPath ι =>
      G (ω.1, pastPath s ω.2) * f (diffState Ψ hΨ K hess (s + δ) ω)) :=
    (hG.comp hpast).mul (hf.comp (measurable_diffState Ψ hΨ K hess (s + δ)))
  have hm2 : Measurable (fun ω : EuclideanSpace ℝ ι × WienerPath ι =>
      G (ω.1, pastPath s ω.2) *
        kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s ω)) :=
    (hG.comp hpast).mul (hTf.comp (measurable_diffState Ψ hΨ K hess s))
  rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun x => ?_
  set W := wienerMeasure ι with hW
  have hc1 := continuous_diffState_right Ψ hΨ K hess s x
  let Φ : WienerPath ι × WienerPath ι → ℝ≥0∞ := fun q =>
    G (x, q.1) * f (diffState Ψ hΨ K hess δ (diffState Ψ hΨ K hess s (x, q.1), q.2))
  have hΦ : Measurable Φ := by
    have h1 : Measurable (fun q : WienerPath ι × WienerPath ι => (x, q.1)) :=
      measurable_const.prodMk measurable_fst
    have h2 : Measurable (fun q : WienerPath ι × WienerPath ι =>
        (diffState Ψ hΨ K hess s (x, q.1), q.2)) :=
      (hc1.measurable.comp measurable_fst).prodMk measurable_snd
    exact (hG.comp h1).mul (hf.comp ((measurable_diffState Ψ hΨ K hess δ).comp h2))
  have e1 : ∀ w : WienerPath ι, G (x, pastPath s w) * f (diffState Ψ hΨ K hess (s + δ) (x, w)) =
      Φ (pastPath s w, semigroupShiftDriver s w) := by
    intro w
    simp only [Φ]
    rw [diffState_restart, diffState_past Ψ hΨ K hess s s le_rfl x w]
    rfl
  have hmeas : Measurable (fun a : WienerPath ι => G (x, a) *
      kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s (x, a))) :=
    (hG.comp (measurable_const.prodMk measurable_id)).mul (hTf.comp hc1.measurable)
  have e2 : ∀ w : WienerPath ι, G (x, pastPath s w) *
      kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s (x, w)) =
      (fun a => G (x, a) * kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f
        (diffState Ψ hΨ K hess s (x, a))) (pastPath s w) := by
    intro w
    simp only
    rw [diffState_past Ψ hΨ K hess s s le_rfl x w]
  have key : ∀ a : WienerPath ι, ∫⁻ b, Φ (a, b) ∂W = G (x, a) *
      kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s (x, a)) := by
    intro a
    simp only [Φ]
    rw [lintegral_const_mul]
    · rw [kerOp, lintegral_brownianKernel Ψ hΨ K hess δ _ hf]
      rfl
    · exact hf.comp ((measurable_diffState Ψ hΨ K hess δ).comp
        (measurable_const.prodMk measurable_id))
  show ∫⁻ w, G (x, pastPath s w) * f (diffState Ψ hΨ K hess (s + δ) (x, w)) ∂W =
    ∫⁻ w, G (x, pastPath s w) *
      kerOp (gradientBrownianKernel Ψ hΨ K hess δ) f (diffState Ψ hΨ K hess s (x, w)) ∂W
  rw [lintegral_congr e1, lintegral_congr e2]
  rw [← lintegral_map hmeas (continuous_pastPath s).measurable]
  rw [lintegral_comp_of_indepFun (continuous_pastPath s).measurable
    (measurable_semigroupShiftDriver ι s) (indepFun_past_shift s) hΦ,
    semigroupShiftDriver_map_wiener]
  exact lintegral_congr key

/-- At a single time the law of the state is the invariant measure. -/
theorem lintegral_diffState (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (t : ℝ≥0) (hinv : (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν)
    {g : EuclideanSpace ℝ ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (diffState Ψ hΨ K hess t ω) ∂(ν.prod (wienerMeasure ι)) = ∫⁻ x, g x ∂ν := by
  have hm : Measurable (fun ω : EuclideanSpace ℝ ι × WienerPath ι =>
      g (diffState Ψ hΨ K hess t ω)) := hg.comp (measurable_diffState Ψ hΨ K hess t)
  rw [lintegral_prod _ hm.aemeasurable]
  have e : ∀ x, ∫⁻ w, g (diffState Ψ hΨ K hess t (x, w)) ∂(wienerMeasure ι) =
      ∫⁻ z, g z ∂(gradientBrownianKernel Ψ hΨ K hess t x) := fun x =>
    (lintegral_brownianKernel Ψ hΨ K hess t x hg).symm
  simp_rw [e]
  have h3 : ν.bind (fun x => gradientBrownianKernel Ψ hΨ K hess t x) = ν := hinv
  have h2 := Measure.lintegral_bind (m := ν) (μ := fun x => gradientBrownianKernel Ψ hΨ K hess t x)
    (f := g) (Kernel.aemeasurable _) (by rw [h3]; exact hg.aemeasurable)
  rw [h3] at h2
  exact h2.symm

/-- The product of the test functions along the state at the chain times. -/
@[expose] noncomputable def cylinderFn (items : List (Item (EuclideanSpace ℝ ι)))
    (ω : EuclideanSpace ℝ ι × WienerPath ι) : ℝ≥0∞ :=
  (items.map fun p => p.2 (diffState Ψ hΨ K hess p.1 ω)).prod

theorem measurable_cylinderFn :
    ∀ items : List (Item (EuclideanSpace ℝ ι)), (∀ p ∈ items, Measurable p.2) →
      Measurable (cylinderFn Ψ hΨ K hess items)
  | [], _ => by
    have : cylinderFn Ψ hΨ K hess ([] : List (Item (EuclideanSpace ℝ ι))) = fun _ => 1 := by
      funext ω
      simp [cylinderFn]
    rw [this]
    exact measurable_const
  | p :: r, hm => by
    have h1 := measurable_cylinderFn r (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    have h2 : Measurable (fun ω : EuclideanSpace ℝ ι × WienerPath ι =>
        p.2 (diffState Ψ hΨ K hess p.1 ω)) :=
      (hm p (by simp)).comp (measurable_diffState Ψ hΨ K hess p.1)
    have : cylinderFn Ψ hΨ K hess (p :: r) = fun ω =>
        p.2 (diffState Ψ hΨ K hess p.1 ω) * cylinderFn Ψ hΨ K hess r ω := by
      funext ω
      simp [cylinderFn]
    rw [this]
    exact h2.mul h1

theorem cylinderFn_append (L M : List (Item (EuclideanSpace ℝ ι)))
    (ω : EuclideanSpace ℝ ι × WienerPath ι) :
    cylinderFn Ψ hΨ K hess (L ++ M) ω =
      cylinderFn Ψ hΨ K hess L ω * cylinderFn Ψ hΨ K hess M ω := by
  simp [cylinderFn, List.map_append, List.prod_append]

theorem cylinderFn_past (s : ℝ≥0) :
    ∀ (L : List (Item (EuclideanSpace ℝ ι))), (∀ r ∈ L, r.1 ≤ s) →
      ∀ (x : EuclideanSpace ℝ ι) (w : WienerPath ι),
        cylinderFn Ψ hΨ K hess L (x, pastPath s w) = cylinderFn Ψ hΨ K hess L (x, w)
  | [], _, _, _ => rfl
  | r :: L, hL, x, w => by
    have h1 := cylinderFn_past s L (fun a ha => hL a (List.mem_cons_of_mem _ ha)) x w
    have : ∀ (M : List (Item (EuclideanSpace ℝ ι))) (ω : EuclideanSpace ℝ ι × WienerPath ι),
        cylinderFn Ψ hΨ K hess (r :: M) ω =
          r.2 (diffState Ψ hΨ K hess r.1 ω) * cylinderFn Ψ hΨ K hess M ω := by
      intro M ω
      simp [cylinderFn]
    rw [this, this, h1, diffState_past Ψ hΨ K hess s r.1 (hL r (by simp)) x w]

/-- The Markov chain formula for the stationary gradient diffusion. -/
theorem lintegral_cylinderFn (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hinv : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν) :
    ∀ (n : ℕ) (items : List (Item (EuclideanSpace ℝ ι))), items.length = n →
      (∀ p ∈ items, Measurable p.2) → items.Pairwise (fun p q => p.1 ≤ q.1) →
      ∫⁻ ω, cylinderFn Ψ hΨ K hess items ω ∂(ν.prod (wienerMeasure ι)) =
        ∫⁻ x, (itemOps (gradientBrownianKernel Ψ hΨ K hess) items).foldr
          (fun X w => X w) 1 x ∂ν := by
  intro n
  induction n with
  | zero =>
    intro items hl
    obtain rfl := List.length_eq_zero_iff.mp hl
    intro _ _
    simp [cylinderFn, itemOps]
  | succ n ih =>
    intro items hl hm hs
    rcases n with _ | n
    · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
      have : cylinderFn Ψ hΨ K hess [p] = fun ω => p.2 (diffState Ψ hΨ K hess p.1 ω) := by
        funext ω
        simp [cylinderFn]
      rw [this]
      simp only [itemOps, List.foldr_cons, List.foldr_nil, mulOp, Pi.one_apply, mul_one]
      exact lintegral_diffState Ψ hΨ K hess ν p.1 (hinv p.1) (hm p (by simp))
    · rcases List.eq_nil_or_concat items with h0 | ⟨L, q, rfl⟩
      · simp [h0] at hl
      rcases List.eq_nil_or_concat L with h0 | ⟨L'', p, rfl⟩
      · simp [h0] at hl
      have e : L'' ++ [p] ++ [q] = L'' ++ [p, q] := by simp
      simp only [List.concat_eq_append] at hl hm hs ⊢
      rw [e] at hl hm hs ⊢
      have hlen : L''.length = n := by simpa using hl
      obtain ⟨hL'', hrest, hcross⟩ := List.pairwise_append.mp hs
      have hpq : p.1 ≤ q.1 := by simpa using hrest
      have hLp : ∀ r ∈ L'', r.1 ≤ p.1 := fun r hr => hcross r hr p (by simp)
      have hmp : Measurable p.2 := hm p (by simp)
      have hmq : Measurable q.2 := hm q (by simp)
      have hmL : ∀ r ∈ L'', Measurable r.2 := fun r hr => hm r (by simp [hr])
      set κ := gradientBrownianKernel Ψ hΨ K hess with hκ
      set T : EuclideanSpace ℝ ι → ℝ≥0∞ := kerOp (κ (q.1 - p.1)) q.2 with hT
      have hmT : Measurable T := hmq.lintegral_kernel
      have cyl_single : ∀ (r : Item (EuclideanSpace ℝ ι)) ω,
          cylinderFn Ψ hΨ K hess [r] ω = r.2 (diffState Ψ hΨ K hess r.1 ω) := by
        intro r ω
        simp [cylinderFn]
      let G : EuclideanSpace ℝ ι × WienerPath ι → ℝ≥0∞ := fun ω =>
        cylinderFn Ψ hΨ K hess L'' ω * p.2 (diffState Ψ hΨ K hess p.1 ω)
      have hG : Measurable G :=
        (measurable_cylinderFn Ψ hΨ K hess L'' hmL).mul
          (hmp.comp (measurable_diffState Ψ hΨ K hess p.1))
      have hstep := markov_step Ψ hΨ K hess ν p.1 (q.1 - p.1) hG hmq
      rw [add_tsub_cancel_of_le hpq] at hstep
      have hGpast : ∀ ω : EuclideanSpace ℝ ι × WienerPath ι,
          G (ω.1, pastPath p.1 ω.2) = G ω := by
        intro ω
        simp only [G]
        rw [cylinderFn_past Ψ hΨ K hess p.1 L'' hLp ω.1 ω.2,
          diffState_past Ψ hΨ K hess p.1 p.1 le_rfl ω.1 ω.2]
      have hA : ∫⁻ ω, cylinderFn Ψ hΨ K hess (L'' ++ [p, q]) ω ∂(ν.prod (wienerMeasure ι)) =
          ∫⁻ ω, cylinderFn Ψ hΨ K hess (L'' ++ [(p.1, p.2 * T)]) ω
            ∂(ν.prod (wienerMeasure ι)) := by
        have l1 : ∀ ω, cylinderFn Ψ hΨ K hess (L'' ++ [p, q]) ω =
            G (ω.1, pastPath p.1 ω.2) * q.2 (diffState Ψ hΨ K hess q.1 ω) := by
          intro ω
          rw [hGpast, show [p, q] = [p] ++ [q] from rfl, ← List.append_assoc,
            cylinderFn_append, cylinderFn_append, cyl_single, cyl_single]
        have l2 : ∀ ω, cylinderFn Ψ hΨ K hess (L'' ++ [(p.1, p.2 * T)]) ω =
            G (ω.1, pastPath p.1 ω.2) * T (diffState Ψ hΨ K hess p.1 ω) := by
          intro ω
          rw [hGpast, cylinderFn_append, cyl_single]
          simp only [G, Pi.mul_apply]
          ring
        simp_rw [l1, l2]
        exact hstep
      have hB : (itemOps κ (L'' ++ [p, q])).foldr (fun X w => X w) 1 =
          (itemOps κ (L'' ++ [(p.1, p.2 * T)])).foldr (fun X w => X w) 1 := by
        obtain ⟨pre, hpre⟩ := itemOps_snoc_eq κ L'' p.1
        have h1 := hpre p.2
        rw [Prod.mk.eta] at h1
        rw [itemOps_append_two, h1, hpre, List.foldr_append, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil]
        have key : mulOp p.2 (kerOp (κ (q.1 - p.1)) (mulOp q.2 1)) = mulOp (p.2 * T) 1 := by
          funext x
          simp [mulOp, kerOp, hT]
        rw [key]
        simp [List.foldr_append]
      rw [hA, hB]
      refine ih (L'' ++ [(p.1, p.2 * T)]) (by simp [hlen]) ?_ ?_
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hmL r h
        · rw [List.mem_singleton] at h
          rw [h]
          exact hmp.mul hmT
      · rw [List.pairwise_append]
        exact ⟨hL'', by simp, fun a ha b hb => by
          rw [List.mem_singleton] at hb
          rw [hb]
          exact hLp a ha⟩

end Phi44Eps.Proofs.Reversible.PathLaw
