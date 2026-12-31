module

public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Field.Dual.Tests
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Oper.Heat.FormBounds
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # PointGlobal

Disintegration, the conditional dual bound and closure of local gradient tests for
the spectral estimate at L7510–L7513, used at L7706 and L8082.
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace NNReal Topology

namespace SigmaModel.PointGlobal

open PointDual

variable {n t w : ℕ} {I : Type} [Fintype I]
variable {μ : Measure (Config (Site t w) n)}

private abbrev GraphPair (μ : Measure (Config (Site t w) n)) :=
  WithLp 2 (FunL2 μ × FormL2 μ)

private def SmoothPair (p : GraphPair μ) : Prop :=
  ∃ F : LocalFun (Site t w) n,
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2

private theorem smoothPair_add {p q : GraphPair μ} (hp : SmoothPair p) (hq : SmoothPair q) :
    SmoothPair (p + q) := by
  obtain ⟨F, hF, hFd⟩ := hp
  obtain ⟨G, hG, hGd⟩ := hq
  obtain ⟨H, hH, hHd⟩ := exists_add_test F G
  refine ⟨H, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add p.fst q.fst, hF, hG] with x ha hf hg
    simpa only [WithLp.add_fst, Pi.add_apply, hH, hf, hg] using ha
  · filter_upwards [Lp.coeFn_add p.snd q.snd, hFd, hGd] with z ha hf hg
    simpa only [WithLp.add_snd, Pi.add_apply, hHd, hf, hg] using ha

private theorem smoothPair_smul (c : ℂ) {p : GraphPair μ} (hp : SmoothPair p) :
    SmoothPair (c • p) := by
  obtain ⟨F, hF, hFd⟩ := hp
  refine ⟨scale c F, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c p.fst, hF] with x ha hf
    simpa only [WithLp.smul_fst, Pi.smul_apply, hf, scale_val, smul_eq_mul] using ha
  · filter_upwards [Lp.coeFn_smul c p.snd, hFd] with z ha hf
    simpa only [WithLp.smul_snd, Pi.smul_apply, hf, scale_grad] using ha

private theorem smoothPair_zero : SmoothPair (0 : GraphPair μ) := by
  obtain ⟨F, hF, hFd⟩ := exists_zero_test (Site t w) n
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with q h
    simpa only [WithLp.zero_fst, hF, Pi.zero_apply] using h
  · filter_upwards
      [Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin n)) (p := 2) (μ := μ.prod Measure.count)]
      with z h
    simpa only [WithLp.zero_snd, hFd, Pi.zero_apply] using h

private theorem gradGraph_eq_closure :
    (gradGraph μ : Set (GraphPair μ)) = closure {p | SmoothPair p} := by
  let A : Submodule ℂ (GraphPair μ) :=
    { carrier := {p | SmoothPair p}
      add_mem' := smoothPair_add
      zero_mem' := smoothPair_zero
      smul_mem' := smoothPair_smul }
  have hA : Submodule.span ℂ {p : GraphPair μ | SmoothPair p} = A :=
    le_antisymm (Submodule.span_le.2 (fun _ h => h)) (fun _ h => Submodule.subset_span h)
  change closure ((Submodule.span ℂ {p : GraphPair μ | SmoothPair p}) : Set (GraphPair μ)) = _
  rw [hA]
  rfl

private theorem eLpNorm_eq_sqrt {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {m : Measure X} {u : X → E} (hu : MemLp u 2 m) :
    eLpNorm u 2 m = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2 ∂m).sqrt := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp [one_div]

private theorem restricted_gradient_energy [IsProbabilityMeasure μ]
    (Q : Finset (Site t w)) (F : LocalFun (Site t w) n) (d : FormL2 μ)
    (hd : (d : _ → _) =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2) :
    Integrable (fun q => ∑ x : Q, ‖F.grad q x‖ ^ 2) μ ∧
      (∫ q, ∑ x : Q, ‖F.grad q x‖ ^ 2 ∂μ) ≤ ‖d‖ ^ 2 := by
  classical
  let U : Config (Site t w) n × Site t w → ℝ := fun z => ‖F.grad z.1 z.2‖ ^ 2
  have hi : Integrable U (μ.prod Measure.count) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable d)).1 (Lp.memLp d)).congr
      (hd.mono fun z hz => congrArg (fun u => ‖u‖ ^ 2) hz)
  have hh (x : Site t w) : Integrable (fun q => U (q, x)) μ :=
    Measure.ae_count_iff.mp hi.prod_left_ae x
  refine ⟨integrable_finsetSum _ (fun x _ => hh x), ?_⟩
  change (∫ q, ∑ x : Q, U (q, x) ∂μ) ≤ ‖d‖ ^ 2
  rw [lp_norm_sq_eq_integral d hd, integral_prod_symm _ hi,
    integral_countable hi.integral_prod_right,
    integral_finsetSum (Finset.univ : Finset Q) (fun x _ => hh (x : Site t w))]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hnon (x : Site t w) : 0 ≤ ∫ q, U (q, x) ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hs : Summable fun x => ∫ q, U (q, x) ∂μ := by
    convert integrable_count_iff.mp hi.integral_prod_right using 1
    exact funext fun x => (Real.norm_of_nonneg (hnon x)).symm
  rw [← Finset.attach_eq_univ, Finset.sum_attach Q (fun x => ∫ q, U (q, x) ∂μ)]
  exact hs.sum_le_tsum _ (fun x _ => hnon x)

private noncomputable def pairDensity
    (V : Config (Site t w) n → EuclideanSpace ℂ I)
    (F : I → LocalFun (Site t w) n) (q : Config (Site t w) n) : ℂ :=
  ∑ i, star (V q i) * (F i).val q

private noncomputable def valueDensity
    (F : I → LocalFun (Site t w) n) (q : Config (Site t w) n) : ℝ :=
  ∑ i, ‖(F i).val q‖ ^ 2

private noncomputable def gradientDensity (Q : Finset (Site t w))
    (F : I → LocalFun (Site t w) n) (q : Config (Site t w) n) : ℝ :=
  ∑ i, ∑ x : Q, ‖(F i).grad q x‖ ^ 2

private noncomputable def tensorEnergy (a : ℝ) (p : I → GraphPair μ) : ℝ :=
  ∑ i, (‖(p i).fst‖ ^ 2 + a * ‖(p i).snd‖ ^ 2)

private noncomputable def tensorPairing (v : I → FunL2 μ) (p : I → GraphPair μ) : ℝ :=
  ‖∑ i, ⟪v i, (p i).fst⟫_ℂ‖

private theorem integrable_pairDensity (V : Config (Site t w) n → EuclideanSpace ℂ I)
    (v : I → FunL2 μ) (p : I → GraphPair μ) (F : I → LocalFun (Site t w) n)
    (hv : ∀ i, (v i : _ → ℂ) =ᵐ[μ] fun q => V q i)
    (hF : ∀ i, ((p i).fst : _ → ℂ) =ᵐ[μ] (F i).val) :
    Integrable (pairDensity V F) μ ∧ (∫ q, pairDensity V F q ∂μ) =
      ∑ i, ⟪v i, (p i).fst⟫_ℂ := by
  have heq (i : I) : (fun q => ⟪v i q, (p i).fst q⟫_ℂ) =ᵐ[μ]
      fun q => star (V q i) * (F i).val q := by
    filter_upwards [hv i, hF i] with q hvq hfq
    simp only [hvq, hfq, RCLike.inner_apply]
    exact mul_comm _ _
  have hi (i : I) := (L2.integrable_inner (𝕜 := ℂ) (v i) (p i).fst).congr (heq i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  unfold pairDensity
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (integral_congr_ae (heq i)).symm

private theorem integrate_test_energy [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 ≤ a)
    (Q : Finset (Site t w)) (F : I → LocalFun (Site t w) n) (p : I → GraphPair μ)
    (hF : ∀ i, ((p i).fst : _ → ℂ) =ᵐ[μ] (F i).val)
    (hG : ∀ i, ((p i).snd : _ → _) =ᵐ[μ.prod Measure.count] fun z => (F i).grad z.1 z.2) :
    Integrable (valueDensity F) μ ∧ Integrable (gradientDensity Q F) μ ∧
      (∫ q, valueDensity F q ∂μ) + a * (∫ q, gradientDensity Q F q ∂μ) ≤ tensorEnergy a p := by
  have hv (i : I) : Integrable (fun q => ‖(F i).val q‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (p i).fst)).1
      (Lp.memLp (p i).fst)).congr ((hF i).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
  have hg (i : I) := restricted_gradient_energy Q (F i) (p i).snd (hG i)
  refine ⟨integrable_finsetSum _ (fun i _ => hv i),
    integrable_finsetSum _ (fun i _ => (hg i).1), ?_⟩
  unfold valueDensity gradientDensity tensorEnergy
  rw [integral_finsetSum _ (fun i _ => hv i),
    integral_finsetSum _ (fun i _ => (hg i).1), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => add_le_add
    (lp_norm_sq_eq_integral (p i).fst (hF i)).ge (mul_le_mul_of_nonneg_left (hg i).2 ha)

section Gibbs

variable [IsProbabilityMeasure μ] (hn : 0 < n) (β s : ℝ) (hβ : 0 < β) (hs : 0 < s)
variable (hμ : Bg.IsGibbsLaw β μ) (Q : Finset (Site t w))
variable (V : Config (Site t w) n → EuclideanSpace ℂ I) (hV : Measurable V) (hVL : MemLp V 2 μ)

include hn hβ hs hμ hV hVL in
private theorem fibre_norm_control :
    (∀ᵐ η ∂μ, MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) ∧
    (∀ᵐ η ∂μ, pointDual β s Q V η ≠ ∞) ∧
    MemLp (fun η => (pointDual β s Q V η).toReal) 2 μ ∧
    eLpNorm (fun η => (pointDual β s Q V η).toReal) 2 μ = eLpNorm (pointDual β s Q V) 2 μ ∧
    eLpNorm (pointDual β s Q V) 2 μ ≤ eLpNorm V 2 μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm hVL.aestronglyMeasurable).1 hVL
  obtain ⟨hsec, hsecInt, hsecEq⟩ :=
    Bg.CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℝ (fun q => ‖V q‖ ^ 2) hsq
  obtain ⟨A, _, hA⟩ := PointDual.proof n t w hn I β s hβ hs Q
  obtain ⟨hDm, hDb⟩ := hA V hV
  let D := fun η => (pointDual β s Q V η).toReal
  have hDMeas : Measurable D := hDm.ennreal_toReal
  have hL : ∀ᵐ η ∂μ, MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η) :=
    hsec.mono fun η hη =>
      (memLp_two_iff_integrable_sq_norm
        (hV.comp (continuous_glue Q η).measurable).aestronglyMeasurable).2 hη
  have hfin : ∀ᵐ η ∂μ, pointDual β s Q V η ≠ ∞ :=
    hL.mono fun η hη => ne_of_lt ((hDb η hη).1.trans_lt hη.eLpNorm_lt_top)
  have he : eLpNorm D 2 μ = eLpNorm (pointDual β s Q V) 2 μ := by
    apply eLpNorm_congr_enorm_ae hDMeas.aestronglyMeasurable hDm.aestronglyMeasurable
    filter_upwards [hfin] with η hη
    simp only [D, Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hη, enorm_eq_self]
  have hb : ∀ᵐ η ∂μ, ‖D η‖ ^ 2 ≤ ∫ q, ‖V (glue Q q η)‖ ^ 2 ∂condLaw β Q η := by
    filter_upwards [hL] with η hη
    have hd := ENNReal.toReal_mono hη.eLpNorm_ne_top (hDb η hη).1
    rw [eLpNorm_eq_sqrt hη, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
    have hnn : 0 ≤ ∫ q, ‖V (glue Q q η)‖ ^ 2 ∂condLaw β Q η :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hd _
  have hDi : Integrable (fun η => ‖D η‖ ^ 2) μ :=
    hsecInt.mono' (hDMeas.norm.pow_const _).aestronglyMeasurable
      (hb.mono fun _ h => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h)
  have hD : MemLp D 2 μ := (memLp_two_iff_integrable_sq_norm hDMeas.aestronglyMeasurable).2 hDi
  refine ⟨hL, hfin, hD, he, ?_⟩
  rw [← he, eLpNorm_eq_sqrt hD, eLpNorm_eq_sqrt hVL]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    ((integral_mono_ae hDi hsecInt hb).trans_eq hsecEq))

include hn hμ in
private theorem integrate_fibre_energy (F : I → LocalFun (Site t w) n) (p : I → GraphPair μ)
    (ha : 0 ≤ s ^ 2 / β) (hF : ∀ i, ((p i).fst : _ → ℂ) =ᵐ[μ] (F i).val)
    (hG : ∀ i, ((p i).snd : _ → _) =ᵐ[μ.prod Measure.count] fun z => (F i).grad z.1 z.2) :
    Integrable (fun η => pointTestEnergy (condLaw β Q η) β s (fun i => restrictTest Q η (F i)))
      μ ∧
      (∫ η, pointTestEnergy (condLaw β Q η) β s (fun i => restrictTest Q η (F i)) ∂μ) ≤
        tensorEnergy (s ^ 2 / β) p := by
  obtain ⟨hv, hg, h⟩ := integrate_test_energy (s ^ 2 / β) ha Q F p hF hG
  obtain ⟨_, hv', hve⟩ := Bg.CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℝ (valueDensity F) hv
  obtain ⟨_, hg', hge⟩ :=
    Bg.CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℝ (gradientDensity Q F) hg
  simp only [pointTestEnergy, restrictTest_val, restrictTest_grad]
  change Integrable (fun η =>
    (∫ q, valueDensity F (glue Q q η) ∂condLaw β Q η) +
      s ^ 2 / β * ∫ q, gradientDensity Q F (glue Q q η) ∂condLaw β Q η) μ ∧ _
  refine ⟨hv'.add (hg'.const_mul _), ?_⟩
  change (∫ η, (∫ q, valueDensity F (glue Q q η) ∂condLaw β Q η) +
    s ^ 2 / β * ∫ q, gradientDensity Q F (glue Q q η) ∂condLaw β Q η ∂μ) ≤ _
  rw [integral_add hv' (hg'.const_mul _), integral_const_mul, hve, hge]
  exact h

omit [IsProbabilityMeasure μ] in
private theorem integral_dual_mul_sqrt
    {D E : Config (Site t w) n → ℝ} (hD : MemLp D 2 μ) (hE : Integrable E μ)
    (hDn : ∀ η, 0 ≤ D η) (hEn : ∀ η, 0 ≤ E η) :
    Integrable (fun η => D η * (E η).sqrt) μ ∧
      (∫ η, D η * (E η).sqrt ∂μ) ≤ (∫ η, ‖D η‖ ^ 2 ∂μ).sqrt * (∫ η, E η ∂μ).sqrt := by
  have hEs : MemLp (fun η => (E η).sqrt) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (hEn _)] using hE
  refine ⟨hD.integrable_mul hEs, ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hDn) (Eventually.of_forall fun η => Real.sqrt_nonneg (E η))
    (by simpa using hD) (by simpa using hEs)
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_of_nonneg (hDn _),
    Real.sq_sqrt (hEn _)] using hh

include hn hβ hμ in
private theorem smooth_tensor_bound
    (hL : ∀ᵐ η ∂μ, MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η))
    (hfin : ∀ᵐ η ∂μ, pointDual β s Q V η ≠ ∞)
    (hD : MemLp (fun η => (pointDual β s Q V η).toReal) 2 μ)
    (v : I → FunL2 μ) (hv : ∀ i, (v i : _ → ℂ) =ᵐ[μ] fun q => V q i)
    (p : I → GraphPair μ) (hp : ∀ i, SmoothPair (p i)) :
    tensorPairing v p ≤ (∫ η, ‖(pointDual β s Q V η).toReal‖ ^ 2 ∂μ).sqrt *
      (tensorEnergy (s ^ 2 / β) p).sqrt := by
  classical
  choose F hF hG using hp
  let D := fun η => (pointDual β s Q V η).toReal
  let E := fun η => pointTestEnergy (condLaw β Q η) β s (fun i => restrictTest Q η (F i))
  let B := fun η => ∫ q, pairDensity V F (glue Q q η) ∂condLaw β Q η
  obtain ⟨hE, hEb⟩ :=
    integrate_fibre_energy hn β s hμ Q F p (by positivity) hF hG
  have hEn (η : Config (Site t w) n) : 0 ≤ E η := by
    have := isProbabilityMeasure_condLaw hn β Q η
    exact energy_nonneg _ β s hβ _
  obtain ⟨hi, heq⟩ := integrable_pairDensity V v p F hv hF
  obtain ⟨_, hB, hBe⟩ :=
    Bg.CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℂ (pairDensity V F) hi
  have hb : ∀ᵐ η ∂μ, ‖B η‖ ≤ D η * (E η).sqrt := by
    filter_upwards [hL, hfin] with η hη hf
    have h := pairing_le_dual hn β s hβ Q V η hη (fun i => restrictTest Q η (F i))
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h
    simp only [B, pairDensity, D, E]
    simpa only [pointTestPairing, restrictTest_val, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hh
  obtain ⟨hDE, hCS⟩ := integral_dual_mul_sqrt hD hE (fun _ => ENNReal.toReal_nonneg) hEn
  calc
    tensorPairing v p = ‖∫ η, B η ∂μ‖ := by
      dsimp only [B]
      rw [tensorPairing, hBe, heq]
    _ ≤ ∫ η, ‖B η‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ η, D η * (E η).sqrt ∂μ := integral_mono_ae hB.norm hDE hb
    _ ≤ (∫ η, ‖D η‖ ^ 2 ∂μ).sqrt * (∫ η, E η ∂μ).sqrt := hCS
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEb) (Real.sqrt_nonneg _)

include hn hβ hμ in
private theorem closed_tensor_bound
    (hL : ∀ᵐ η ∂μ, MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η))
    (hfin : ∀ᵐ η ∂μ, pointDual β s Q V η ≠ ∞)
    (hD : MemLp (fun η => (pointDual β s Q V η).toReal) 2 μ)
    (v : I → FunL2 μ) (hv : ∀ i, (v i : _ → ℂ) =ᵐ[μ] fun q => V q i)
    (p : I → GraphPair μ) (hp : ∀ i, p i ∈ gradGraph μ) :
    tensorPairing v p ≤ (∫ η, ‖(pointDual β s Q V η).toReal‖ ^ 2 ∂μ).sqrt *
      (tensorEnergy (s ^ 2 / β) p).sqrt := by
  let T := Set.pi (Set.univ : Set I) fun _ => {g : GraphPair μ | SmoothPair g}
  have hcl : p ∈ closure T := by
    dsimp only [T]
    rw [closure_pi_set]
    intro i _
    rw [← gradGraph_eq_closure]
    exact hp i
  have hP : Continuous (tensorPairing v) := by
    unfold tensorPairing
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.inner
        ((WithLp.continuous_fst 2 (FunL2 μ) (FormL2 μ)).comp (continuous_apply i))).norm
  have hE : Continuous (tensorEnergy (μ := μ) (I := I) (s ^ 2 / β)) := by
    unfold tensorEnergy
    refine continuous_finsetSum _ fun i _ => ?_
    have hf := (WithLp.continuous_fst 2 (FunL2 μ) (FormL2 μ)).comp
      (continuous_apply i : Continuous fun p : I → GraphPair μ => p i)
    have hd := (WithLp.continuous_snd 2 (FunL2 μ) (FormL2 μ)).comp
      (continuous_apply i : Continuous fun p : I → GraphPair μ => p i)
    exact (hf.norm.pow 2).add (continuous_const.mul (hd.norm.pow 2))
  exact ContinuousWithinAt.closure_le hcl hP.continuousWithinAt
    (continuous_const.mul hE.sqrt).continuousWithinAt fun g hg =>
      smooth_tensor_bound hn β s hβ hμ Q V hL hfin hD v hv g (fun i => hg i (Set.mem_univ i))

end Gibbs

private theorem spectral_tensor_bound (a : ℝ) (ha : 0 < a)
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ) (hP : Bg.Spectrum.IsFormCalculus (gradGraph μ) P)
    (v : I → FunL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : I → GraphPair μ, (∀ i, p i ∈ gradGraph μ) →
      tensorPairing v p ≤ C * (tensorEnergy a p).sqrt) :
    (∑ i, ‖P (fun r => ((1 + a * (r : ℝ)).sqrt⁻¹ : ℝ)) (v i)‖ ^ 2).sqrt ≤ C := by
  classical
  let A (i : I) := ‖P (fun r => ((1 + a * (r : ℝ)).sqrt⁻¹ : ℝ)) (v i)‖
  have hopt (i : I) : ∃ u : GraphPair μ, u ∈ gradGraph μ ∧
      ‖u.fst‖ ^ 2 + a * ‖u.snd‖ ^ 2 ≤ 1 ∧ A i = ‖⟪v i, u.fst⟫_ℂ‖ :=
    (Bg.SpectrumDualNorm.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP a (v i) ha).1
  choose u hu huE huA using hopt
  let z (i : I) : ℂ := ⟪v i, (u i).fst⟫_ℂ
  let p (i : I) : GraphPair μ := star (z i) • u i
  have hp (i : I) : p i ∈ gradGraph μ := (gradGraph μ).smul_mem _ (hu i)
  have hz (i : I) : ‖z i‖ = A i := (huA i).symm
  have hpE : tensorEnergy a p ≤ ∑ i, A i ^ 2 := by
    unfold tensorEnergy
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      ‖(p i).fst‖ ^ 2 + a * ‖(p i).snd‖ ^ 2 =
          A i ^ 2 * (‖(u i).fst‖ ^ 2 + a * ‖(u i).snd‖ ^ 2) := by
        simp only [p, WithLp.smul_fst, WithLp.smul_snd, norm_smul, norm_star, hz]
        ring
      _ ≤ A i ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (huE i)
  have hpP : tensorPairing v p = ∑ i, A i ^ 2 := by
    unfold tensorPairing
    have h (i : I) : ⟪v i, (p i).fst⟫_ℂ = ((A i ^ 2 : ℝ) : ℂ) := by
      change ⟪v i, (star (z i) • u i).fst⟫_ℂ = _
      rw [WithLp.smul_fst, inner_smul_right]
      change star (z i) * z i = _
      rw [Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_pow]
    simp_rw [h]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let N : ℝ := (∑ i, A i ^ 2).sqrt
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ i, A i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := (hbound p hp).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpE) hC)
  rw [hpP, ← hN2, Real.sqrt_sq hN] at h
  change N ≤ C
  by_cases hzero : N = 0
  · simpa only [hzero] using hC
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h)
      (lt_of_le_of_ne hN (Ne.symm hzero))

end SigmaModel.PointGlobal

namespace SigmaModel

theorem PointGlobal.proof : PointGlobal.Stmt := by
  intro n t w hn I _ β s hβ hs μ _ hμ Q V hV hVL
  obtain ⟨hL, hfin, hD, he, hcon⟩ := PointGlobal.fibre_norm_control hn β s hβ hs hμ Q V hV hVL
  refine ⟨hL, hcon, fun P hP v hv => ?_⟩
  rw [← he, PointGlobal.eLpNorm_eq_sqrt hD]
  exact ENNReal.ofReal_le_ofReal (PointGlobal.spectral_tensor_bound (s ^ 2 / β)
    (by positivity) P hP v _ (Real.sqrt_nonneg _)
    (PointGlobal.closed_tensor_bound hn β s hβ hμ Q V hL hfin hD v hv))

end SigmaModel
