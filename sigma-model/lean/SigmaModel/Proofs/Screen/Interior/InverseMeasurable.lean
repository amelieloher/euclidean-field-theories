module

public import SigmaModel.Statements.Screen.Inverse
import SigmaModel.Proofs.Bg.Forms.Core.Proof
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Laws.Kernel.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FunProp

/-!
# ScreenInverseMeasurable

The conditional joint-graph inverse norm (L5895–L5901, L5928–L5933, L6034–L6068).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open Bg FormCalc

noncomputable section

private theorem continuous_condIntegral {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) {F : Config (Site t w) n × Config X n → ℝ}
    (hF : Continuous F) :
    Continuous fun η => ∫ q, F (η, q) ∂condLaw β X η := by
  let W (z : Config (Site t w) n × Config X n) :=
    Real.exp (-energyOn β X (glue X z.2 z.1))
  have hW : Continuous W := LawKernel.continuous_weight β X
  let := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  have hint {G : Config (Site t w) n × Config X n → ℝ} (hG : Continuous G) :
      Continuous fun η => ∫ q, G (η, q) ∂productUnif X n := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := productUnif X n)
        (f := fun η q => G (η, q)) hG isCompact_univ
  have hslice (η : Config (Site t w) n) : Continuous fun q => W (η, q) :=
    hW.comp (continuous_const.prodMk continuous_id)
  have hpos (η : Config (Site t w) n) : 0 < ∫ q, W (η, q) ∂productUnif X n :=
    integral_exp_pos ((hslice η).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have heq (η : Config (Site t w) n) :
      (∫ q, F (η, q) ∂condLaw β X η) =
        (∫ q, W (η, q) * F (η, q) ∂productUnif X n) /
          (∫ q, W (η, q) ∂productUnif X n) := by
    have hw0 (q : Config X n) : 0 ≤ W (η, q) := (Real.exp_pos _).le
    have hρ := (hslice η).measurable.ennreal_ofReal
    unfold condLaw normalize
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hρ
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_inv,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall hw0) (hslice η).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  exact ((hint (hW.mul hF)).div (hint hW) fun η => (hpos η).ne').congr (fun η => (heq η).symm)

private theorem continuous_arr {S ι : Type*} [TopologicalSpace S] [Fintype ι] {n p : ℕ}
    {V : S → Idx ι n p → ℂ} (hV : ∀ I, Continuous fun q => V q I) :
    Continuous fun q => arr (V q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_const.mul (hV I))

private theorem inner_cls_smooth {ι : Type} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} {V W : Config ι n → Idx ι n p → ℂ}
    (hV : MemLp (fun q => arr (V q)) 2 ν) (hW : IsClass (cls ν W) W) :
    ⟪cls ν V, cls ν W⟫_ℂ = ∫ q, ⟪arr (V q), arr (W q)⟫_ℂ ∂ν := by
  classical
  let f := hV.toLp (fun q => arr (V q))
  let g := cls ν W
  have hproj := (formSpace ℂ ν p).starProjection_inner_eq_zero f g.val g.property
  rw [inner_sub_left, sub_eq_zero] at hproj
  change ⟪(cls ν V).val, g.val⟫_ℂ = _
  rw [show (cls ν V).val = (formSpace ℂ ν p).starProjection f by
    simp only [cls, dite_eq_left hV, f, Submodule.starProjection_apply]]
  rw [← hproj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV.coeFn_toLp, hW] with q hq hg
  change ⟪f q, g.val q⟫_ℂ = _
  rw [hq, show g.val q = arr (W q) from hg]

private theorem norm_cls_eq_integral {ι : Type} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} {W : Config ι n → Idx ι n p → ℂ}
    (hW : IsClass (cls ν W) W) :
    ‖cls ν W‖ ^ 2 = ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change RCLike.re ⟪(cls ν W).val, (cls ν W).val⟫_ℂ = _
  rw [L2.inner_def]
  have he : (∫ q, ⟪(cls ν W).val q, (cls ν W).val q⟫_ℂ ∂ν) =
      ∫ q, ((‖arr (W q)‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hW] with q hq
    rw [show (cls ν W).val q = arr (W q) from hq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [he, integral_complex_ofReal]
  simp

private theorem inverse_trial {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (G : Submodule ℂ (WithLp 2 (E × D))) [G.HasOrthogonalProjection]
    (F : E) (P : WithLp 2 (E × D)) (hP : P ∈ G) :
    2 * (⟪F, P.fst⟫_ℂ).re - ‖P‖ ^ 2 =
      ‖minPair G F‖ ^ 2 - ‖minPair G F - P‖ ^ 2 := by
  have ho := G.starProjection_inner_eq_zero (WithLp.toLp 2 (F, 0)) P hP
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply, inner_zero_left, add_zero] at ho
  change ⟪F, P.fst⟫_ℂ = ⟪minPair G F, P⟫_ℂ at ho
  rw [norm_sub_sq (𝕜 := ℂ), ← ho]
  change 2 * (⟪F, P.fst⟫_ℂ).re - ‖P‖ ^ 2 =
    ‖minPair G F‖ ^ 2 - (‖minPair G F‖ ^ 2 - 2 * (⟪F, P.fst⟫_ℂ).re + ‖P‖ ^ 2)
  ring

private def smoothTrial {ι : Type} [Fintype ι] {n p : ℕ}
    (ν : Measure (Config ι n)) (U : (ι → Amb n) → ℝ)
    (w : ι → ℝ) (a : Smooth ℂ ι n (p + 1)) :
    WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p) :=
  WithLp.toLp 2 (cls ν a.val, WithLp.toLp 2 (cls ν (a.codiff U w), cls ν (a.ext w)))

private theorem smoothTrial_mem {ι : Type} [Fintype ι] {n p : ℕ}
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (a : Smooth ℂ ι n (p + 1)) :
    smoothTrial (expLaw U) U w a ∈ hodgeGraph ℂ (expLaw U) w p := by
  let := Bg.Codifferential.finite_expLaw hU.continuous
  exact ⟨(SmoothFormCodiff.proof ℂ ι n p U hU w a).2,
    ((SmoothFormClass.proof ℂ ι n (p + 1) a w).2.2 (expLaw U)).2.2⟩

private theorem projection_lub {E D I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (G : Submodule ℂ (WithLp 2 (E × D))) [G.HasOrthogonalProjection]
    (F : E) (trial : I → WithLp 2 (E × D)) (hmem : ∀ a, trial a ∈ G)
    (happ : ∀ ε > 0, ∃ a, ‖minPair G F - trial a‖ < ε) :
    IsLUB (Set.range fun a => 2 * (⟪F, (trial a).fst⟫_ℂ).re - ‖trial a‖ ^ 2)
      (‖minPair G F‖ ^ 2) := by
  let m := minPair G F
  have htrial (a : I) := inverse_trial G F (trial a) (hmem a)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    change 2 * (⟪F, (trial a).fst⟫_ℂ).re - ‖trial a‖ ^ 2 ≤ ‖m‖ ^ 2
    rw [htrial]
    exact sub_le_self _ (sq_nonneg _)
  · intro b hb
    change ‖m‖ ^ 2 ≤ b
    by_contra! hlt
    obtain ⟨a, ha⟩ := happ (√(‖m‖ ^ 2 - b)) (Real.sqrt_pos.2 (sub_pos.2 hlt))
    have hsq : ‖m - trial a‖ ^ 2 < ‖m‖ ^ 2 - b := by
      rw [← Real.sq_sqrt (sub_nonneg.2 hlt.le)]
      gcongr
    have hbound := hb (Set.mem_range_self a)
    change 2 * (⟪F, (trial a).fst⟫_ℂ).re - ‖trial a‖ ^ 2 ≤ b at hbound
    rw [htrial] at hbound
    linarith

private theorem triple_approx {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (P Q : WithLp 2 (E × WithLp 2 (F × G))) {ε : ℝ} (hε : 0 < ε)
    (h₁ : ‖P.fst - Q.fst‖ < ε / 2)
    (h₂ : ‖P.snd.fst - Q.snd.fst‖ < ε / 2)
    (h₃ : ‖P.snd.snd - Q.snd.snd‖ < ε / 2) : ‖P - Q‖ < ε := by
  have hbnd (x : ℝ) (hx : 0 ≤ x) (hlt : x < ε / 2) : x ^ 2 ≤ (ε / 2) ^ 2 := by
    gcongr
  have hsq : ‖P - Q‖ ^ 2 < ε ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (P - Q).snd]
    simp only [WithLp.sub_fst, WithLp.sub_snd]
    linarith only [hbnd _ (norm_nonneg _) h₁, hbnd _ (norm_nonneg _) h₂,
      hbnd _ (norm_nonneg _) h₃, sq_pos_of_pos hε]
  nlinarith [norm_nonneg (P - Q)]

private theorem smoothTrial_approx (hcore : Bg.FormCore.Stmt)
    {ι : Type} [Fintype ι] {n p : ℕ} (hn : 2 ≤ n)
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (P : WithLp 2 (FormSp ℂ (expLaw U) (p + 1) × PairSp ℂ (expLaw U) p))
    (hP : P ∈ hodgeGraph ℂ (expLaw U) w p) (ε : ℝ) (hε : 0 < ε) :
    ∃ a, ‖P - smoothTrial (expLaw U) U w a‖ < ε := by
  obtain ⟨a, ha, hb, hc⟩ := hcore ℂ ι n p hn U hU w P.fst P.snd.fst P.snd.snd
    hP.1 hP.2 (ε / 2) (by positivity)
  exact ⟨a, triple_approx P (smoothTrial (expLaw U) U w a) hε ha hb hc⟩

private theorem smoothTrial_lub (hcore : Bg.FormCore.Stmt)
    {ι : Type} [Fintype ι] {n p : ℕ} (hn : 2 ≤ n)
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (F : FormSp ℂ (expLaw U) (p + 1)) :
    IsLUB (Set.range fun a : Smooth ℂ ι n (p + 1) =>
      2 * (⟪F, (smoothTrial (expLaw U) U w a).fst⟫_ℂ).re -
        ‖smoothTrial (expLaw U) U w a‖ ^ 2) (screenInverseSq w F) := by
  let ν := expLaw U
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  let G := hodgeGraph ℂ ν w p
  let m := minPair G F
  have hm : m ∈ G := by
    change G.starProjection (WithLp.toLp 2 (F, 0)) ∈ G
    exact Submodule.starProjection_apply_mem G _
  have happ := smoothTrial_approx hcore hn hU w m hm
  exact projection_lub G F (smoothTrial ν U w) (smoothTrial_mem hU w) happ

private theorem joint_pairPotential_smooth {ι : Type} [Fintype ι] {n : ℕ}
    (β : ℝ) (c : ι → ι → ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => pairPotential β c z.1 z.2) := by
  have h₁ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => z.1 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_fst
  have h₂ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => z.2 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  have hb (x y : ι) := (h₂ x).inner ℝ (h₂ y)
  have hg (x : ι) := (h₁ x).inner ℝ (h₂ x)
  unfold pairPotential
  fun_prop

private def boxPotential {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) : (X → Amb n) → ℝ :=
  pairPotential β (bondCount Subtype.val) (exteriorField X η)

private theorem boxPotential_smooth {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (boxPotential β X η) := by
  have hb (x y : X) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : X → Amb n => ⟪u x, u y⟫_ℝ) :=
    (contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y)
  have hg (x : X) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : X → Amb n => ⟪exteriorField X η x, u x⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  unfold boxPotential pairPotential
  fun_prop

private theorem continuous_exteriorField {n t w : ℕ} (X : Finset (Site t w)) :
    Continuous (exteriorField X : Config (Site t w) n → X → Amb n) := by
  apply continuous_pi
  intro x
  unfold exteriorField
  refine continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_
  all_goals
    split
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)

private theorem continuous_boxCodiff {n t w p : ℕ} (β : ℝ) (X : Finset (Site t w))
    (s : X → ℝ) (a : Smooth ℂ X n (p + 1)) (I : Idx X n p) :
    Continuous fun z : Config (Site t w) n × Config X n =>
      a.codiff (boxPotential β X z.1) s z.2 I := by
  let J (z : (X → Amb n) × (X → Amb n)) := pairPotential β (bondCount Subtype.val) z.1 z.2
  have hj : ContDiff ℝ (↑(⊤ : ℕ∞)) J := joint_pairPotential_smooth β _
  have hf (b : X × Fin n) : Continuous fun q : Config X n => frame q b :=
    (Bg.Codifferential.smooth_ambFrame b).continuous.comp
      Bg.Codifferential.continuous_ambient
  have hd (b : X × Fin n) : Continuous fun z : Config (Site t w) n × Config X n =>
      fderiv ℝ (boxPotential β X z.1) (ambient z.2) (frame z.2 b) := by
    have he (z : Config (Site t w) n × Config X n) :
        fderiv ℝ (boxPotential β X z.1) (ambient z.2) (frame z.2 b) =
          fderiv ℝ J (exteriorField X z.1, ambient z.2) (0, frame z.2 b) := by
      let L := ContinuousLinearMap.inr ℝ (X → Amb n) (X → Amb n)
      have hL : HasFDerivAt (fun u : X → Amb n => (exteriorField X z.1, u)) L
          (ambient z.2) := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      exact congrArg (fun d : (X → Amb n) →L[ℝ] ℝ => d (frame z.2 b))
        (((hj.differentiable (by simp) _).hasFDerivAt.comp _ hL).fderiv)
    have hc : Continuous fun z : Config (Site t w) n × Config X n =>
        (exteriorField X z.1, ambient z.2) :=
      ((continuous_exteriorField X).comp continuous_fst).prodMk
        (Bg.Codifferential.continuous_ambient.comp continuous_snd)
    have hdj : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ J) := hj.fderiv_right (by simp)
    exact ((hdj.continuous.comp hc).clm_apply
      (continuous_const.prodMk ((hf b).comp continuous_snd))).congr fun z => (he z).symm
  have hv := (SmoothFormClass.proof ℂ X n (p + 1) a s).2.1
  unfold Smooth.codiff
  refine continuous_finsetSum _ fun b _ => continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (Complex.continuous_ofReal.comp (hd b)).mul
      ((continuous_apply (Fin.cons b I)).comp (hv.comp continuous_snd))
  · exact (Bg.Codifferential.continuous_frameDeriv
      (Bg.Codifferential.smooth_coeff a (Fin.cons b I)) b).comp continuous_snd

private theorem condLaw_boxPotential {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) (η : Config (Site t w) n) :
    ∃ c : ℝ, condLaw β X η = expLaw fun u => boxPotential β X η u + c := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 X η
  refine ⟨c, ?_⟩
  simpa [boxPotential] using hc (fun _ => 0) continuous_const

private theorem codiff_add_const {ι : Type} [Fintype ι] {n p : ℕ}
    (U : (ι → Amb n) → ℝ) (c : ℝ) (s : ι → ℝ) (a : Smooth ℂ ι n (p + 1)) :
    a.codiff (fun u => U u + c) s = a.codiff U s := by
  funext q I
  simp only [Smooth.codiff, fderiv_add_const]

private def boxScore {n t w p : ℕ} (β h : ℝ) (X : Finset (Site t w))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (a : Smooth ℂ X n (p + 1)) (η : Config (Site t w) n) : ℝ :=
  let ν := condLaw β X η
  let P := smoothTrial ν (boxPotential β X η) (fun _ => h / √β) a
  2 * (⟪boxCls β X V η, P.fst⟫_ℂ).re - ‖P‖ ^ 2

private theorem continuous_boxScore {n t w p : ℕ} (hn : 0 < n) (β h : ℝ)
    (X : Finset (Site t w)) (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I) (a : Smooth ℂ X n (p + 1)) :
    Continuous (boxScore β h X V a) := by
  let s : X → ℝ := fun _ => h / √β
  let F (z : Config (Site t w) n × Config X n) := arr (boxArr X V z.1 z.2)
  let A (z : Config (Site t w) n × Config X n) := arr (a.val z.2)
  let B (z : Config (Site t w) n × Config X n) := arr (a.codiff (boxPotential β X z.1) s z.2)
  let D (z : Config (Site t w) n × Config X n) := arr (a.ext s z.2)
  have hf : Continuous F := continuous_arr fun I =>
    (hV _).comp (LawKernel.continuous_glue_joint X)
  have ha : Continuous A := continuous_arr fun I =>
    (continuous_apply I).comp
      ((SmoothFormClass.proof ℂ X n (p + 1) a s).2.1.comp continuous_snd)
  have hb : Continuous B := continuous_arr (continuous_boxCodiff β X s a)
  have hd : Continuous D := continuous_arr fun I => by
    rw [← Smooth.val_d]
    exact (continuous_apply I).comp
      ((SmoothFormClass.proof ℂ X n (p + 1 + 1) (a.d s) s).2.1.comp continuous_snd)
  let C (z : Config (Site t w) n × Config X n) := ⟪F z, A z⟫_ℂ
  have hc : Continuous C := hf.inner ha
  have hv := continuous_condIntegral hn β X (Complex.continuous_re.comp hc)
  have ha₂ := continuous_condIntegral hn β X (ha.norm.pow 2)
  have hb₂ := continuous_condIntegral hn β X (hb.norm.pow 2)
  have hd₂ := continuous_condIntegral hn β X (hd.norm.pow 2)
  refine ((((continuous_const (y := (2 : ℝ))).mul hv).sub ha₂).sub hb₂).sub hd₂ |>.congr ?_
  intro η
  let ν := condLaw β X η
  let U := boxPotential β X η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  have hv' : MemLp (fun q => arr (boxArr X V η q)) 2 ν :=
    (hf.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨ha', hd', _⟩ := (SmoothFormClass.proof ℂ X n (p + 1) a s).2.2 ν
  obtain ⟨b, hbEq⟩ := (SmoothFormCodiff.proof ℂ X n p U (boxPotential_smooth β X η) s a).1
  have hb' : IsClass (cls ν (a.codiff U s)) (a.codiff U s) := by
    rw [← hbEq]
    exact ((SmoothFormClass.proof ℂ X n p b s).2.2 ν).1
  have hc' : Integrable (fun q => C (η, q)) ν :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P := smoothTrial ν U s a
  change _ = 2 * (⟪boxCls β X V η, P.fst⟫_ℂ).re - ‖P‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2 P, WithLp.prod_norm_sq_eq_of_L2 P.snd]
  change _ = 2 * (⟪cls ν (boxArr X V η), cls ν a.val⟫_ℂ).re -
    (‖cls ν a.val‖ ^ 2 + (‖cls ν (a.codiff U s)‖ ^ 2 + ‖cls ν (a.ext s)‖ ^ 2))
  rw [inner_cls_smooth hv' ha', norm_cls_eq_integral ha', norm_cls_eq_integral hb',
    norm_cls_eq_integral hd']
  have he := integral_re hc'
  change (∫ q, (C (η, q)).re ∂ν) = (∫ q, C (η, q) ∂ν).re at he
  change 2 * (∫ q, (C (η, q)).re ∂ν) - _ - _ - _ = _
  rw [he]
  change _ = 2 * (∫ q, C (η, q) ∂ν).re -
    ((∫ q, ‖A (η, q)‖ ^ 2 ∂ν) + ((∫ q, ‖B (η, q)‖ ^ 2 ∂ν) +
      (∫ q, ‖D (η, q)‖ ^ 2 ∂ν)))
  change 2 * (∫ q, C (η, q) ∂ν).re - (∫ q, ‖A (η, q)‖ ^ 2 ∂ν) -
    (∫ q, ‖B (η, q)‖ ^ 2 ∂ν) - (∫ q, ‖D (η, q)‖ ^ 2 ∂ν) = _
  ring

private theorem boxScore_lub (hcore : Bg.FormCore.Stmt)
    {n t w p : ℕ} (hn : 2 ≤ n) (β h : ℝ) (X : Finset (Site t w))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (η : Config (Site t w) n) :
    IsLUB (Set.range fun a => boxScore β h X V a η) (screenBoxInverse β h X V η) := by
  let U := boxPotential β X η
  obtain ⟨c, hc⟩ := condLaw_boxPotential (by omega : 0 < n) β X η
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => U u + c) :=
    (boxPotential_smooth β X η).add contDiff_const
  unfold boxScore screenBoxInverse boxCls
  rw [hc]
  have hs := smoothTrial_lub hcore hn hU (fun _ => h / √β)
    (cls (expLaw (fun u => U u + c)) (boxArr X V η))
  simp only [smoothTrial, codiff_add_const] at hs
  exact hs

private theorem inverse_bound {n t w p : ℕ} (hn : 0 < n) (β h : ℝ)
    (X : Finset (Site t w)) (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I) :
    ∃ C, ∀ η, screenBoxInverse β h X V η ≤ C := by
  let F (q : Config (Site t w) n) : Arr ℂ X n (p + 1) :=
    arr (fun I => V q fun k => ((I k).1, (I k).2))
  have hf : Continuous F := continuous_arr fun I => hV _
  have hsub : BddAbove (Set.range fun q => ‖F q‖) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hf.norm).bddAbove
  obtain ⟨C, hC⟩ := hsub
  let D := max 0 C
  refine ⟨D ^ 2, fun η => ?_⟩
  let ν := condLaw β X η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  let W := boxArr X V η
  have hW : MemLp (fun q => arr (W q)) 2 ν :=
    (hf.comp (continuous_glue X η)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (q : Config X n) : ‖arr (W q)‖ ≤ D :=
    (hC (Set.mem_range_self (glue X q η))).trans (le_max_right _ _)
  have hLp : ‖hW.toLp (fun q => arr (W q))‖ ≤ D := by
    have hp := Lp.norm_le_of_ae_bound (le_max_left 0 C)
      (f := hW.toLp (fun q => arr (W q))) (by
        filter_upwards [hW.coeFn_toLp] with q hq
        rw [hq]
        exact hpoint q)
    simpa [D, measureUnivNNReal] using hp
  have hc : ‖boxCls β X V η‖ ≤ D := by
    unfold boxCls cls
    rw [dite_eq_left hW]
    exact ((formSpace ℂ ν (p + 1)).norm_orthogonalProjectionOnto_apply_le _).trans hLp
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  have hmin := (hodgeGraph ℂ ν (fun _ => h / √β) p).norm_starProjection_apply_le
    (WithLp.toLp 2 (boxCls β X V η, (0 : PairSp ℂ ν p)))
  have hm : ‖minPair (hodgeGraph ℂ ν (fun _ => h / √β) p) (boxCls β X V η)‖ ≤ D :=
    (by simpa only [minPair, WithLp.norm_toLp_fst] using hmin : _ ≤ ‖boxCls β X V η‖).trans hc
  unfold screenBoxInverse screenInverseSq
  gcongr

private theorem inverse_locality {n t w p : ℕ} (β h : ℝ)
    (X : Finset (Site t w)) (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (η η' : Config (Site t w) n) (he : ∀ x ∉ X, η x = η' x) :
    screenBoxInverse β h X V η = screenBoxInverse β h X V η' := by
  have hg (q : Config X n) : glue X q η = glue X q η' := by
    funext x
    by_cases hx : x ∈ X
    · simp [glue, hx]
    · simpa only [glue_of_notMem q η hx, glue_of_notMem q η' hx] using he x hx
  have hν : condLaw β X η = condLaw β X η' := by simp only [condLaw, hg]
  have hV : boxArr X V η = boxArr X V η' := by
    funext q I
    simp only [boxArr, hg]
  let K (ν : Measure (Config X n)) (W : Config X n → Idx X n (p + 1) → ℂ) :=
    screenInverseSq (fun _ => h / √β) (cls ν W)
  change K (condLaw β X η) (boxArr X V η) = K (condLaw β X η') (boxArr X V η')
  rw [hν, hV]

theorem ScreenInverseMeasurable.proof : ScreenInverseMeasurable.Stmt := by
  intro n t w p hn β h _ _ X V hV
  have hn' : 0 < n := by omega
  have H (η : Config (Site t w) n) := boxScore_lub FormCore.proof hn β h X V η
  have : Nonempty (Smooth ℂ X n (p + 1)) := ⟨⟨0, contDiff_const⟩⟩
  have hlow : LowerSemicontinuous (screenBoxInverse β h X V) := by
    have hf := lowerSemicontinuous_ciSup (fun η => (H η).bddAbove)
      (fun a => (continuous_boxScore hn' β h X V hV a).lowerSemicontinuous)
    convert hf using 1
    funext η
    exact (H η).ciSup_eq.symm
  exact ⟨hlow.measurable, inverse_bound hn' β h X V hV, inverse_locality β h X V⟩

end

end SigmaModel
