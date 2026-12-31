module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Tilt.PathGain.Variation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# GapParallel: total variation of conditionally independent simulations

P2:L5800. Two maps which agree off a small set have close image laws. A common Markov kernel
contracts variation, and two kernels consuming separate functions of the input contract the
distance of the joint law of these functions from the product of its marginals.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapParallel

/-- The image laws of two maps differ at most by the mass of the set where the maps differ. -/
theorem tv_map_le_measure_ne {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g) :
    Bg.tv (μ.map f) (μ.map g) ≤ μ {z | f z ≠ g z} := by
  refine Bg.TotalVariation.le_iff_event.mpr fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA]
  constructor
  · refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases h : f z = g z
    · exact Or.inl (show g z ∈ A from h ▸ hz)
    · exact Or.inr h
  · refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases h : f z = g z
    · exact Or.inl (show f z ∈ A from h.symm ▸ hz)
    · exact Or.inr h

/-- A Markov kernel contracts total variation. -/
theorem tv_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ : Kernel X Y)
    [IsMarkovKernel κ] : Bg.tv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ Bg.tv μ ν := by
  refine Bg.TotalVariation.le_iff_event.mpr fun A hA => ?_
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
  have h := fun (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] =>
    TiltPathGain.lintegral_le_add_mul_tv μ ν (fun x => κ x A) 1 fun x => prob_le_one
  constructor
  · simpa using h μ ν
  · simpa [Bg.TotalVariation.symm ν μ] using h ν μ

/-- Two kernels reading separate coordinates of an input: the joint output law is as close to
the product of its marginals as the input law of the two coordinates. -/
theorem tv_parallel_le {U V X Y : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSpace Y] (γ : Measure (U × V)) [IsProbabilityMeasure γ]
    (κ : Kernel U X) (η : Kernel V Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Bg.tv ((κ ∥ₖ η) ∘ₘ γ) ((κ ∘ₘ γ.fst).prod (η ∘ₘ γ.snd)) ≤
      Bg.tv γ (γ.fst.prod γ.snd) := by
  have h : (κ ∘ₘ γ.fst).prod (η ∘ₘ γ.snd) = (κ ∥ₖ η) ∘ₘ (γ.fst.prod γ.snd) := by
    rw [Measure.prod_comp_left, Measure.prod_comp_right, Measure.comp_assoc,
      Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]
  rw [h]
  exact tv_comp_le _ _ _

theorem fst_parallel_comp {U V X Y : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSpace Y] (γ : Measure (U × V))
    (κ : Kernel U X) (η : Kernel V Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((κ ∥ₖ η) ∘ₘ γ).fst = κ ∘ₘ γ.fst := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA κ.aemeasurable, Measure.fst, lintegral_map (κ.measurable_coe hA)
    measurable_fst]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Y) by ext; simp,
    Measure.prod_prod, measure_univ, mul_one]

theorem snd_parallel_comp {U V X Y : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSpace Y] (γ : Measure (U × V))
    (κ : Kernel U X) (η : Kernel V Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((κ ∥ₖ η) ∘ₘ γ).snd = η ∘ₘ γ.snd := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA η.aemeasurable, Measure.snd, lintegral_map (η.measurable_coe hA)
    measurable_snd]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, show Prod.snd ⁻¹' A = (Set.univ : Set X) ×ˢ A by ext; simp,
    Measure.prod_prod, measure_univ, one_mul]

/-- A pair with one constant component is independent. -/
theorem map_prodMk_of_const {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → X} {g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g) (h : (∃ c, ∀ z, f z = c) ∨ ∃ c, ∀ z, g z = c) :
    μ.map (fun z => (f z, g z)) = (μ.map f).prod (μ.map g) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  refine (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp ?_
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [show f = fun _ => c from funext hc]
    exact indepFun_const_left c g
  · rw [show g = fun _ => c from funext hc]
    exact indepFun_const_right f c

/-- The joint law of the two members of a family over `Fin 2` with product law on `univ`. -/
theorem map_two_of_pi {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]
    (m : Measure (∀ i, X i)) (κ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (κ i)]
    (h : m.map (fun z (a : (Finset.univ : Finset (Fin 2))) => z a.val) =
      Measure.pi fun a : (Finset.univ : Finset (Fin 2)) => κ a.val) :
    m.map (fun z => (z 0, z 1)) = (κ 0).prod (κ 1) := by
  let a : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ _⟩
  let b : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ _⟩
  have hab : a ≠ b := fun e => by simpa [a, b] using congrArg Subtype.val e
  set ν := Measure.pi fun a : (Finset.univ : Finset (Fin 2)) => κ a.val with hν
  have hind : iIndepFun (fun (i : (Finset.univ : Finset (Fin 2))) (w : ∀ i :
      (Finset.univ : Finset (Fin 2)), X i.val) => w i) ν :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_pi_apply b).aemeasurable).mp (hind.indepFun hab)
  have ea : ν.map (fun w => w a) = κ 0 :=
    (measurePreserving_eval (fun i : (Finset.univ : Finset (Fin 2)) => κ i.val) a).map_eq
  have eb : ν.map (fun w => w b) = κ 1 :=
    (measurePreserving_eval (fun i : (Finset.univ : Finset (Fin 2)) => κ i.val) b).map_eq
  rw [ea, eb, ← h, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  exact h2

/-- Variation from product of two observables of an experiment which are simulated, up to
errors `e₀, e₁`, from separate functions `π₀, π₁` of a variable `q` by conditionally
independent kernels. -/
theorem tv_le_of_simulation {Ω Q U V X Y W : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] (P : Measure Ω) [IsProbabilityMeasure P] {q : Ω → Q} {f₀ : Ω → X}
    {f₁ : Ω → Y} {π₀ : Q → U} {π₁ : Q → V} {z₀ : W → X} {z₁ : W → Y}
    (hq : Measurable q) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hπ₀ : Measurable π₀)
    (hπ₁ : Measurable π₁) (hz₀ : Measurable z₀) (hz₁ : Measurable z₁)
    (η₀ : Kernel U X) (η₁ : Kernel V Y) [IsMarkovKernel η₀] [IsMarkovKernel η₁]
    (K : Kernel Q W) [IsMarkovKernel K] (μ : Measure (Ω × W)) [IsProbabilityMeasure μ]
    (hfst : μ.map Prod.fst = P) (hjoint : μ.map (fun z => (q z.1, z.2)) = P.map q ⊗ₘ K)
    (hpair : ∀ x, (K x).map (fun w => (z₀ w, z₁ w)) = (η₀ (π₀ x)).prod (η₁ (π₁ x)))
    (hm₀ : μ.map (fun z => z₀ z.2) = P.map f₀) (hm₁ : μ.map (fun z => z₁ z.2) = P.map f₁)
    {e₀ e₁ : ℝ≥0∞} (he₀ : μ {z | f₀ z.1 ≠ z₀ z.2} ≤ e₀)
    (he₁ : μ {z | f₁ z.1 ≠ z₁ z.2} ≤ e₁) :
    Bg.tv (P.map fun w => (f₀ w, f₁ w)) ((P.map f₀).prod (P.map f₁)) ≤ e₀ + e₁ +
      Bg.tv ((P.map q).map fun x => (π₀ x, π₁ x))
        (((P.map q).map π₀).prod ((P.map q).map π₁)) := by
  set lam := P.map q with hlam
  have : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  set γ := lam.map (fun x => (π₀ x, π₁ x)) with hγ
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hπ₀.prodMk hπ₁).aemeasurable).2 inferInstance
  have hγ₀ : γ.fst = lam.map π₀ :=
    (Measure.map_map measurable_fst (hπ₀.prodMk hπ₁)).trans rfl
  have hγ₁ : γ.snd = lam.map π₁ :=
    (Measure.map_map measurable_snd (hπ₀.prodMk hπ₁)).trans rfl
  set g : Ω × W → X × Y := fun z => (z₀ z.2, z₁ z.2) with hg
  have hzm : Measurable fun w => (z₀ w, z₁ w) := hz₀.prodMk hz₁
  have hgm : Measurable g := hzm.comp measurable_snd
  have hρ : μ.map g = (η₀ ∥ₖ η₁) ∘ₘ γ := by
    have h2 : Measurable fun p : Q × W => (z₀ p.2, z₁ p.2) := hzm.comp measurable_snd
    have h3 : Measurable fun z : Ω × W => (q z.1, z.2) :=
      (hq.comp measurable_fst).prodMk measurable_snd
    have h4 : μ.map g = (lam ⊗ₘ K).map (fun p => (z₀ p.2, z₁ p.2)) := by
      rw [← hjoint, Measure.map_map h2 h3]
      rfl
    refine Measure.ext fun A hA => ?_
    rw [h4, Measure.map_apply h2 hA, Measure.compProd_apply (h2 hA),
      Measure.bind_apply hA (Kernel.aemeasurable _), hγ,
      lintegral_map ((η₀ ∥ₖ η₁).measurable_coe hA) (hπ₀.prodMk hπ₁)]
    refine lintegral_congr fun x => ?_
    rw [Kernel.parallelComp_apply, ← hpair x, Measure.map_apply hzm hA]
    rfl
  have hmS : P.map f₀ = η₀ ∘ₘ γ.fst := by
    rw [← fst_parallel_comp γ η₀ η₁, ← hρ]
    exact hm₀.symm.trans (Measure.map_map measurable_fst hgm).symm
  have hmT : P.map f₁ = η₁ ∘ₘ γ.snd := by
    rw [← snd_parallel_comp γ η₀ η₁, ← hρ]
    exact hm₁.symm.trans (Measure.map_map measurable_snd hgm).symm
  have hsim : Bg.tv (P.map (fun w => (f₀ w, f₁ w))) (μ.map g) ≤ e₀ + e₁ := by
    have e : P.map (fun w => (f₀ w, f₁ w)) = μ.map (fun z => (f₀ z.1, f₁ z.1)) := by
      rw [← hfst, Measure.map_map (hf₀.prodMk hf₁) measurable_fst]
      rfl
    have hfm : Measurable fun z : Ω × W => (f₀ z.1, f₁ z.1) :=
      (hf₀.prodMk hf₁).comp measurable_fst
    rw [e]
    refine (tv_map_le_measure_ne μ hfm hgm).trans ?_
    refine (measure_mono (t := {z | f₀ z.1 ≠ z₀ z.2} ∪ {z | f₁ z.1 ≠ z₁ z.2})
      fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add he₀ he₁))
    by_contra h
    rw [Set.mem_union, not_or] at h
    have a : f₀ z.1 = z₀ z.2 := not_not.mp h.1
    have b : f₁ z.1 = z₁ z.2 := not_not.mp h.2
    exact hz (Prod.ext a b)
  rw [hmS, hmT, ← hγ₀, ← hγ₁]
  refine (Bg.TotalVariation.triangle _ (μ.map g) _).trans (add_le_add hsim ?_)
  rw [hρ]
  exact tv_parallel_le γ η₀ η₁

end SigmaModel.GapParallel
