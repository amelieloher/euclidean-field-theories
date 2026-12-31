module

public import SigmaModel.Proofs.FieldLimit.Coupling.GeneratorCore
public import SigmaModel.Proofs.FieldLimit.Coupling.ResolventGraph
public import SigmaModel.Proofs.Field.Reverse.Generator
public import SigmaModel.Proofs.FieldLimit.GraphTime.Approx
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! # Real components of smooth generator-core tests, L8186–L8191. -/

public section

open MeasureTheory

namespace SigmaModel.FieldCouplingProof

open Bg FormCalc Penalty

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {n : ℕ}

/-- The real part of a complex scalar L² class. -/
def realClass (μ : Measure (Config ι n)) : FunL2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem realClass_ae (μ : Measure (Config ι n)) (f : FunL2 μ) :
    (realClass μ f : Config ι n → ℝ) =ᵐ[μ] fun q => (f q).re :=
  Complex.reCLM.coeFn_compLpL f

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem realClass_norm_le (μ : Measure (Config ι n)) (f : FunL2 μ) :
    ‖realClass μ f‖ ≤ ‖f‖ := by
  unfold realClass
  have h := Complex.reCLM.norm_compLp_le f
  have hnorm : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact Complex.abs_re_le_norm z
  exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))

/-- A real smooth test has the generator given by the negative signed spin
generator, with the value and generator represented on L². -/
theorem real_test_generator (hn : 0 < n) (V : (ι → Amb n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hμ : μ = spinEnergyLaw V) (F : (ι → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ f g : FunL2 μ, Spectrum.IsGenerator (gradGraph μ) f g ∧
      (f : Config ι n → ℂ) =ᵐ[μ] (fun q => (F (ambient q) : ℂ)) ∧
      (g : Config ι n → ℂ) =ᵐ[μ] (fun q => (-spinDiffusionGen V F (ambient q) : ℝ)) := by
  subst μ
  let G : C(Config ι n, ℝ) :=
    onSpins (spinDiffusionGen V F) (FieldReverse.generator_smooth hV hF).continuous
  let f := continuousToL2 (spinEnergyLaw V) (onSpins F hF.continuous)
  let g := -continuousToL2 (spinEnergyLaw V) G
  refine ⟨f, g, TorusProcessExists.generator_smooth hn hV hF G (fun q => rfl), ?_, ?_⟩
  · exact TorusProcessExists.continuousToL2_ae _ _
  · filter_upwards [Lp.coeFn_neg (continuousToL2 (spinEnergyLaw V) G),
      TorusProcessExists.continuousToL2_ae (spinEnergyLaw V) G] with q hq hg
    rw [hq, Pi.neg_apply, hg]
    push_cast
    rfl

/-- The scalar generator class of a smooth complex form has the expected real
component under the signed spin generator. -/
theorem smoothScalarGenerator_real_ae (hn : 0 < n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (hG : Spectrum.IsClosedGraph (gradGraph (expLaw U))) (a : Smooth ℂ ι n 0) :
    (realClass (expLaw U) (smoothScalarGenerator U a) : Config ι n → ℝ) =ᵐ[expLaw U]
      fun q => -spinDiffusionGen V (fun u => (smoothScalar a u).re) (ambient q) := by
  let μ := expLaw U
  let F := smoothScalar a
  have hF := smoothScalar_smooth a
  let R := fun u => (F u).re
  let I := fun u => (F u).im
  obtain ⟨fR, gR, hRgen, hfR, hgR⟩ := real_test_generator hn V hV μ hμ R
    (Complex.reCLM.contDiff.comp hF)
  obtain ⟨fI, gI, hIgen, hfI, hgI⟩ := real_test_generator hn V hV μ hμ I
    (Complex.imCLM.contDiff.comp hF)
  have hgen := generator_add hRgen (generator_smul Complex.I hIgen)
  have hf : smoothScalarClass μ a = fR + Complex.I • fI := by
    apply Lp.ext
    filter_upwards [smoothScalarClass_ae μ a, Lp.coeFn_add fR (Complex.I • fI),
      Lp.coeFn_smul Complex.I fI, hfR, hfI] with q hq hsum hsm hr hi
    rw [hq, hsum, Pi.add_apply, hsm, Pi.smul_apply, hr, hi]
    simpa [R, I, F, smul_eq_mul, mul_comm] using
      (Complex.re_add_im (smoothScalar a (ambient q))).symm
  rw [← hf] at hgen
  have hg : smoothScalarGenerator U a = gR + Complex.I • gI :=
    generator_value_unique hG (smoothScalar_isGenerator U hU a) hgen
  rw [hg]
  filter_upwards [realClass_ae μ (gR + Complex.I • gI),
    Lp.coeFn_add gR (Complex.I • gI), Lp.coeFn_smul Complex.I gI, hgR, hgI] with q hq hadd hs hr hi
  rw [hq, hadd, Pi.add_apply, hs, Pi.smul_apply, hr, hi]
  simp [R, F, smul_eq_mul, Complex.mul_re]

/-- A smooth real ambient test, with its value and generator class in real L². -/
def realSmoothTests : Submodule ℝ ((ι → Amb n) → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  zero_mem' := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ι → Amb n => (0 : ℝ))
    exact contDiff_const
  add_mem' := fun {f g} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) =>
    hf.add hg
  smul_mem' := fun c f (hf : ContDiff ℝ (⊤ : ℕ∞) f) => hf.const_smul c

def realSmoothValue (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : realSmoothTests (ι := ι) (n := n)) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ
    (onSpins f.val (show ContDiff ℝ (⊤ : ℕ∞) f.val from f.property).continuous)

def realSmoothGenerator (V : (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : realSmoothTests (ι := ι) (n := n)) : Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ (onSpins (fun v => -spinDiffusionGen V f.val v)
    (FieldReverse.generator_smooth hV f.property).continuous.neg)

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem realSmoothValue_ae (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : realSmoothTests (ι := ι) (n := n)) :
    (realSmoothValue μ f : Config ι n → ℝ) =ᵐ[μ] fun q => f.val (ambient q) :=
  ContinuousMap.coeFn_toLp μ _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem realSmoothGenerator_ae (V : (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : realSmoothTests (ι := ι) (n := n)) :
    (realSmoothGenerator V hV μ f : Config ι n → ℝ) =ᵐ[μ]
      fun q => -spinDiffusionGen V f.val (ambient q) :=
  ContinuousMap.coeFn_toLp μ _

/-- Real graph approximation for the scalar generator; taking real parts
preserves the two graph norm bounds. -/
theorem real_scalar_generator_core (hn : 2 ≤ n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (hG : Spectrum.IsClosedGraph (gradGraph (expLaw U)))
    (f g : FunL2 (expLaw U)) (hg : Spectrum.IsGenerator (gradGraph (expLaw U)) f g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : realSmoothTests (ι := ι) (n := n),
      ‖realClass (expLaw U) f - realSmoothValue (expLaw U) a‖ < ε ∧
      ‖realClass (expLaw U) g - realSmoothGenerator V hV (expLaw U) a‖ < ε := by
  let μ := expLaw U
  obtain ⟨a, hfa, hga⟩ := scalar_generator_core hn U hU f g hg ε hε
  let b : realSmoothTests (ι := ι) (n := n) :=
    ⟨fun u => (smoothScalar a u).re, Complex.reCLM.contDiff.comp (smoothScalar_smooth a)⟩
  have hb : realClass μ (smoothScalarClass μ a) = realSmoothValue μ b := by
    apply Lp.ext
    filter_upwards [realClass_ae μ (smoothScalarClass μ a), smoothScalarClass_ae μ a,
      realSmoothValue_ae μ b] with q hq hqa hqb
    rw [hq, hqa, hqb]
  have hc : realClass μ (smoothScalarGenerator U a) = realSmoothGenerator V hV μ b := by
    apply Lp.ext
    exact (smoothScalarGenerator_real_ae (by omega) U V hU hV hμ hG a).trans
      (realSmoothGenerator_ae V hV μ b).symm
  refine ⟨b, ?_, ?_⟩
  · rw [← hb, ← map_sub]
    exact (realClass_norm_le μ _).trans_lt hfa
  · rw [← hc, ← map_sub]
    exact (realClass_norm_le μ _).trans_lt hga

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem spinDiffusionGen_add (V : (ι → Amb n) → ℝ)
    {f g : (ι → Amb n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : ι → Amb n) :
    spinDiffusionGen V (f + g) v = spinDiffusionGen V f v + spinDiffusionGen V g v := by
  let F : Fin 2 → (ι → Amb n) → ℝ := ![f, g]
  have hF (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (F i) := by
    fin_cases i
    · exact hf
    · exact hg
  change spinDiffusionGen V (fun w => f w + g w) v = _
  simpa [F, Fin.sum_univ_two] using
    FieldReverse.generator_sum Finset.univ F (fun i _ => hF i) V (fun _ => 1) v

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem spinDiffusionGen_smul (V : (ι → Amb n) → ℝ)
    {f : (ι → Amb n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) (v : ι → Amb n) :
    spinDiffusionGen V (a • f) v = a * spinDiffusionGen V f v := by
  change spinDiffusionGen V (fun w => a * f w) v = _
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
    FieldReverse.generator_sum (Finset.univ : Finset (Fin 1)) (fun _ => f)
      (fun _ _ => hf) V (fun _ => a) v

/-- The value and generator pair of a smooth real test is linear in the test. -/
def realSmoothPair (V : (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    realSmoothTests (ι := ι) (n := n) →ₗ[ℝ] (Lp ℝ 2 μ × Lp ℝ 2 μ) where
  toFun f := (realSmoothValue μ f, realSmoothGenerator V hV μ f)
  map_add' := by
    intro f g
    symm
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [Lp.coeFn_add (realSmoothValue μ f) (realSmoothValue μ g),
        realSmoothValue_ae μ f, realSmoothValue_ae μ g, realSmoothValue_ae μ (f + g)]
        with x ha hf hg hfg
      simp only [Prod.fst_add]
      rw [ha, Pi.add_apply, hf, hg, hfg]
      rfl
    · filter_upwards [Lp.coeFn_add (realSmoothGenerator V hV μ f)
        (realSmoothGenerator V hV μ g), realSmoothGenerator_ae V hV μ f,
        realSmoothGenerator_ae V hV μ g, realSmoothGenerator_ae V hV μ (f + g)]
        with x ha hf hg hfg
      simp only [Prod.snd_add]
      rw [ha, Pi.add_apply, hf, hg, hfg]
      change _ = -spinDiffusionGen V (f.val + g.val) _
      rw [spinDiffusionGen_add V f.property g.property, neg_add]
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply]
    symm
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [Lp.coeFn_smul c (realSmoothValue μ f), realSmoothValue_ae μ f,
        realSmoothValue_ae μ (c • f)] with x hs hf hcf
      simp only [Prod.smul_fst]
      rw [hs, Pi.smul_apply, hf, hcf]
      rfl
    · filter_upwards [Lp.coeFn_smul c (realSmoothGenerator V hV μ f),
        realSmoothGenerator_ae V hV μ f, realSmoothGenerator_ae V hV μ (c • f)]
        with x hs hf hcf
      simp only [Prod.smul_snd]
      rw [hs, Pi.smul_apply, hf, hcf]
      change _ = -spinDiffusionGen V (c • f.val) _
      rw [spinDiffusionGen_smul V f.property, smul_eq_mul, mul_neg]

/-- Range of the smooth-test graph map used in the graph-time approximation. -/
def realSmoothGraph (V : (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  LinearMap.range (realSmoothPair V hV μ)

theorem real_graph_closure (hn : 2 ≤ n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (hG : Spectrum.IsClosedGraph (gradGraph (expLaw U)))
    (f g : FunL2 (expLaw U)) (hg : Spectrum.IsGenerator (gradGraph (expLaw U)) f g) :
    (realClass (expLaw U) f, realClass (expLaw U) g) ∈
      closure (realSmoothGraph V hV (expLaw U) : Set (Lp ℝ 2 (expLaw U) × Lp ℝ 2 (expLaw U))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, hb⟩ := real_scalar_generator_core hn U V hU hV hμ hG f g hg ε hε
  refine ⟨(realSmoothValue (expLaw U) a, realSmoothGenerator V hV (expLaw U) a), ⟨a, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨ha, hb⟩

/-- Finite polynomial in time with coefficients smooth in the spin variables. -/
def smoothTimePoly {k : ℕ} (b : Fin k → realSmoothTests (ι := ι) (n := n)) (t : ℝ) :
    realSmoothTests (ι := ι) (n := n) :=
  ∑ i, t ^ i.val • b i

def smoothTimePolyDeriv {k : ℕ} (b : Fin k → realSmoothTests (ι := ι) (n := n)) (t : ℝ) :
    realSmoothTests (ι := ι) (n := n) :=
  ∑ i, ((i.val : ℝ) * t ^ (i.val - 1)) • b i

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem smoothTimePoly_smooth {k : ℕ} (b : Fin k → realSmoothTests (ι := ι) (n := n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ι → Amb n) => (smoothTimePoly b z.1).val z.2) := by
  have he : (fun z : ℝ × (ι → Amb n) => (smoothTimePoly b z.1).val z.2) =
      fun z => ∑ i, z.1 ^ i.val * (b i).val z.2 := by
    ext z
    simp [smoothTimePoly, Finset.sum_apply, smul_eq_mul]
  rw [he]
  exact ContDiff.sum fun i _ => (contDiff_fst.pow _).mul
    ((show ContDiff ℝ (⊤ : ℕ∞) (b i).val from (b i).property).comp contDiff_snd)

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem smoothTimePoly_deriv {k : ℕ} (b : Fin k → realSmoothTests (ι := ι) (n := n))
    (t : ℝ) (v : ι → Amb n) :
    deriv (fun u => (smoothTimePoly b u).val v) t = (smoothTimePolyDeriv b t).val v := by
  have he : (fun u => (smoothTimePoly b u).val v) =
      fun u => ∑ i, u ^ i.val * (b i).val v := by
    ext u
    simp [smoothTimePoly, Finset.sum_apply, smul_eq_mul]
  rw [he, (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i.val t).mul_const ((b i).val v))).deriv]
  simp [smoothTimePolyDeriv, Finset.sum_apply, smul_eq_mul]

/-- Approximate a graph-valued resolvent path and its value derivative by
one time polynomial of smooth tests. -/
theorem approximate_generator_time (hn : 2 ≤ n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (hG : Spectrum.IsClosedGraph (gradGraph (expLaw U)))
    (T η : ℝ) (hT : 0 < T) (hη : 0 < η)
    (f a v : ℝ → FunL2 (expLaw U))
    (hf : ContinuousOn f (Set.Icc 0 T)) (ha : ContinuousOn a (Set.Icc 0 T))
    (hv : ContinuousOn v (Set.Icc 0 T))
    (hgen : ∀ t ∈ Set.Icc 0 T, Spectrum.IsGenerator (gradGraph (expLaw U)) (f t) (a t))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (v t) (Set.Icc 0 T) t) :
    ∃ (k : ℕ) (b : Fin k → realSmoothTests (ι := ι) (n := n)),
      ∀ t ∈ Set.Icc 0 T,
        ‖realSmoothValue (expLaw U) (smoothTimePoly b t) - realClass (expLaw U) (f t)‖ ≤ η ∧
        ‖realSmoothGenerator V hV (expLaw U) (smoothTimePoly b t) -
          realClass (expLaw U) (a t)‖ ≤ η ∧
        ‖realSmoothValue (expLaw U) (smoothTimePolyDeriv b t) -
          realClass (expLaw U) (v t)‖ ≤ η := by
  let μ := expLaw U
  let R := realClass μ
  let S := realSmoothGraph V hV μ
  let p := fun t => (R (f t), R (a t))
  have hp : ContinuousOn p (Set.Icc 0 T) :=
    (R.continuous.comp_continuousOn hf).prodMk (R.continuous.comp_continuousOn ha)
  obtain ⟨k, b, hb, happrox⟩ := FieldGraphTimeApprox.proof (Lp ℝ 2 μ) S T η hT hη
    p (fun t => R (v t)) hp (R.continuous.comp_continuousOn hv)
    (fun t ht => real_graph_closure hn U V hU hV hμ hG _ _ (hgen t ht))
    (fun t ht => R.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht))
  choose c hc using hb
  refine ⟨k, c, fun t ht => ?_⟩
  have he (u : ℝ) : realSmoothPair V hV μ (smoothTimePoly c u) =
      ∑ i, u ^ i.val • b i := by
    simp [smoothTimePoly, map_sum, map_smul, hc]
  have hed (u : ℝ) : realSmoothPair V hV μ (smoothTimePolyDeriv c u) =
      ∑ i, ((i.val : ℝ) * u ^ (i.val - 1)) • b i := by
    simp [smoothTimePolyDeriv, map_sum, map_smul, hc]
  obtain ⟨h, hd⟩ := happrox t ht
  change ‖(∑ i, t ^ i.val • b i) - p t‖ ≤ η at h
  rw [← he] at h
  have h₁ := (norm_fst_le (realSmoothPair V hV μ (smoothTimePoly c t) - p t)).trans h
  have h₂ := (norm_snd_le (realSmoothPair V hV μ (smoothTimePoly c t) - p t)).trans h
  have h₃ : deriv (fun u => (∑ i, u ^ i.val • b i).1) t =
      (realSmoothPair V hV μ (smoothTimePolyDeriv c t)).1 := by
    rw [hed]
    simp only [Prod.fst_sum, Prod.smul_fst]
    exact (HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i.val t).smul_const (b i).1).deriv
  refine ⟨h₁, h₂, ?_⟩
  change ‖deriv (fun u => (∑ i, u ^ i.val • b i).1) t - R (v t)‖ ≤ η at hd
  rw [h₃] at hd
  exact hd

end

end SigmaModel.FieldCouplingProof

