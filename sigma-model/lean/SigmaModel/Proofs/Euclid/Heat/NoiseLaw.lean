module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Noise restart laws, P2:L2570, L2581, L2616.

The finite increment parametrization is adapted from Mathlib,
`Probability/Independence/Process/HasIndepIncrements/IsGaussianProcess.lean`,
copyright Etienne Marion (2025), Apache 2.0.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace SigmaModel.EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {b : ℝ} {N : EuclidNoise ι d}

theorem noise_eval_measurable (hN : N.IsBrownian b) (t : ℝ) :
    letI := N.space
    Measurable (fun ξ => N.path ξ t) :=
  hN.2.1.comp (measurable_id.prodMk measurable_const)

theorem noise_increment (hN : N.IsBrownian b) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    letI := N.space
    N.law.map (fun ξ => N.path ξ t - N.path ξ s) =
      Bg.gaussianCoords 0
        ((2 * (t-s) / b) • (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)) := by
  let _ := N.space
  have h := hN.2.2.2 1 (fun _ => s) (fun _ => t) (fun _ => ⟨hs, hst⟩)
    (fun i j hij => by omega)
  have hm : Measurable (fun ξ (i : Fin 1) => N.path ξ t - N.path ξ s) :=
    Measurable.of_eval fun _ => (noise_eval_measurable hN t).sub
      (noise_eval_measurable hN s)
  have he := congrArg (Measure.map (Function.eval (0 : Fin 1))) h
  rw [Measure.map_map (measurable_pi_apply _) hm, Measure.pi_map_eval] at he
  simpa [Function.comp_def] using he

private theorem independent_increments (hN : N.IsBrownian b) :
    letI := N.space
    HasIndepIncrements (fun t : ℝ≥0 => fun ξ => N.path ξ t) N.law := by
  let _ := N.space
  have _ := hN.1
  intro n t ht
  let F (i : Fin n) := fun ξ => N.path ξ (t i.succ) - N.path ξ (t i.castSucc)
  have hm i : Measurable (F i) :=
    (noise_eval_measurable hN _).sub (noise_eval_measurable hN _)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  have h := hN.2.2.2 n (fun i => (t i.castSucc : ℝ)) (fun i => (t i.succ : ℝ))
    (fun i => ⟨(t i.castSucc).coe_nonneg, by exact_mod_cast ht (Fin.castSucc_le_succ i)⟩)
    (fun i j hij => by
      have hij' : i.val < j.val := hij
      exact_mod_cast ht (show i.succ ≤ j.castSucc from by
        change i.val + 1 ≤ j.val
        omega))
  rw [h]
  congr 1
  funext i
  symm
  exact noise_increment hN (t i.castSucc).coe_nonneg
    (by exact_mod_cast ht (Fin.castSucc_le_succ i))

private theorem noise_gaussian (hN : N.IsBrownian b) :
    letI := N.space
    IsGaussianProcess (fun t : ℝ≥0 => fun ξ => N.path ξ t) N.law := by
  let _ := N.space
  apply (independent_increments hN).isGaussianProcess
  · intro t
    refine ⟨(noise_eval_measurable hN t).aemeasurable, ?_⟩
    have h := noise_increment hN (s := 0) le_rfl t.coe_nonneg
    simp only [(hN.2.2.1 _).2, sub_zero] at h
    rw [h]
    infer_instance
  · exact ae_of_all _ fun ξ => (hN.2.2.1 ξ).2

private noncomputable def orderedTimes (I : Finset ℝ≥0) (i : Fin (I.card+1)) : ℝ≥0 :=
  if h : i = 0 then 0 else I.orderEmbOfFin rfl (i.pred h)

private theorem orderedTimes_mono (I : Finset ℝ≥0) : Monotone (orderedTimes I) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [orderedTimes, hi]
  have hj : j ≠ 0 := by
    intro h
    subst j
    exact hi (Fin.le_zero_iff.mp hij)
  simp only [orderedTimes, dite_eq_right hi, dite_eq_right hj]
  exact OrderEmbedding.monotone _ (by simpa)

private noncomputable def sumIncrements (I : Finset ℝ≥0) :
    (Fin I.card → EuclidCoords ι d) →L[ℝ] (I → EuclidCoords ι d) where
  toFun x i := ∑ j ≤ (I.orderIsoOfFin rfl).symm i, x j
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_increments {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℝ≥0 → Ω → EuclidCoords ι d}
    (h : ∀ᵐ ξ ∂μ, Z 0 ξ = 0) (I : Finset ℝ≥0) :
    (fun ξ => I.restrict (Z · ξ)) =ᵐ[μ]
      sumIncrements I ∘ (fun ξ i => Z (orderedTimes I i.succ) ξ -
        Z (orderedTimes I i.castSucc) ξ) := by
  filter_upwards [h] with ξ hξ
  ext t
  simp only [Finset.restrict, sumIncrements, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  rw [Fin.sum_Iic_sub _ (fun j => Z (orderedTimes I j) ξ)]
  simp [orderedTimes, hξ, Finset.orderEmbOfFin]

theorem noise_shift_law (hN : N.IsBrownian b) (s : ℝ≥0) :
    letI := N.space
    N.law.map (fun ξ (t : ℝ≥0) => N.path ξ (s+t : ℝ≥0) - N.path ξ s) =
      N.law.map (fun ξ (t : ℝ≥0) => N.path ξ t) := by
  let _ := N.space
  have _ := hN.1
  let A (t : ℝ≥0) ξ := N.path ξ (s+t : ℝ≥0) - N.path ξ s
  let Z (t : ℝ≥0) ξ := N.path ξ t
  have hmA t : Measurable (A t) := (noise_eval_measurable hN _).sub
    (noise_eval_measurable hN _)
  have hmZ t : Measurable (Z t) := noise_eval_measurable hN _
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval hmA).aemeasurable
    (Measurable.of_eval hmZ).aemeasurable).mpr
  intro I
  let u := orderedTimes I
  have hu : Monotone u := orderedTimes_mono I
  have ha := sum_increments (μ := N.law) (Z := A) (ae_of_all _ fun ξ => by simp [A]) I
  have hz := sum_increments (μ := N.law) (Z := Z)
    (ae_of_all _ fun ξ => (hN.2.2.1 ξ).2) I
  change N.law.map (fun ξ => I.restrict (A · ξ)) =
    N.law.map (fun ξ => I.restrict (Z · ξ))
  have hmA' : Measurable (fun ξ (i : Fin I.card) => A (u i.succ) ξ - A (u i.castSucc) ξ) :=
    Measurable.of_eval fun i => (hmA _).sub (hmA _)
  have hmZ' : Measurable (fun ξ (i : Fin I.card) => Z (u i.succ) ξ - Z (u i.castSucc) ξ) :=
    Measurable.of_eval fun i => (hmZ _).sub (hmZ _)
  rw [Measure.map_congr ha, Measure.map_congr hz,
    ← Measure.map_map (sumIncrements I).continuous.measurable hmA',
    ← Measure.map_map (sumIncrements I).continuous.measurable hmZ']
  congr 1
  have hA := hN.2.2.2 I.card (fun i => (s + u i.castSucc : ℝ≥0))
    (fun i => (s + u i.succ : ℝ≥0))
    (fun i => ⟨by positivity, by exact_mod_cast add_le_add_right (hu (Fin.castSucc_le_succ i)) s⟩)
    (fun i j hij => by
      have h : i.succ ≤ j.castSucc := by
        have : i.val < j.val := hij
        change i.val + 1 ≤ j.val
        omega
      exact_mod_cast add_le_add_right (hu h) s)
  have hZ := hN.2.2.2 I.card (fun i => (u i.castSucc : ℝ))
    (fun i => (u i.succ : ℝ))
    (fun i => ⟨by positivity, by exact_mod_cast hu (Fin.castSucc_le_succ i)⟩)
    (fun i j hij => by
      have h : i.succ ≤ j.castSucc := by
        have : i.val < j.val := hij
        change i.val + 1 ≤ j.val
        omega
      exact_mod_cast hu h)
  have hcancel (ξ : N.Ω) (i : Fin I.card) :
      A (u i.succ) ξ - A (u i.castSucc) ξ =
        N.path ξ (s + u i.succ : ℝ≥0) - N.path ξ (s + u i.castSucc : ℝ≥0) := by
    dsimp [A]
    abel
  change N.law.map (fun ξ (i : Fin I.card) => A (u i.succ) ξ - A (u i.castSucc) ξ) =
    N.law.map (fun ξ (i : Fin I.card) => Z (u i.succ) ξ - Z (u i.castSucc) ξ)
  simp_rw [hcancel, Z]
  rw [hA, hZ]
  congr 1
  funext i
  congr 2
  push_cast
  ring

private theorem indep_past_eval_increment (hN : N.IsBrownian b) (r s t : ℝ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) :
    letI := N.space
    IndepFun (fun ξ => N.path ξ r) (fun ξ => N.path ξ t - N.path ξ s) N.law := by
  let _ := N.space
  have _ := hN.1
  let a : Fin 2 → ℝ := ![0,s]
  let c : Fin 2 → ℝ := ![r,t]
  let F (i : Fin 2) := fun ξ => N.path ξ (c i) - N.path ξ (a i)
  have hm i : Measurable (F i) := (noise_eval_measurable hN _).sub
    (noise_eval_measurable hN _)
  have hh := hN.2.2.2 2 a c (fun i => by
    fin_cases i <;> simp [a,c,hr,hr.trans hrs,hst])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [a,c])
  have hI : iIndepFun F N.law := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    rw [hh]
    congr 1
    funext i
    fin_cases i
    · exact (noise_increment hN le_rfl hr).symm
    · exact (noise_increment hN (hr.trans hrs) hst).symm
  have h := hI.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  simpa [F,a,c, (hN.2.2.1 _).2] using h

theorem noise_past_future_indep (hN : N.IsBrownian b) (s : ℝ≥0) :
    letI := N.space
    IndepFun (fun ξ (r : ℝ≥0) => N.path ξ (min r s))
      (fun ξ (t : ℝ≥0) => N.path ξ (s+t : ℝ≥0) - N.path ξ s) N.law := by
  let _ := N.space
  let A (r : ℝ≥0) ξ := N.path ξ (min r s)
  let Z (t : ℝ≥0) ξ := N.path ξ (s+t : ℝ≥0) - N.path ξ s
  have hmA r : Measurable (A r) := noise_eval_measurable hN _
  have hmZ t : Measurable (Z t) := (noise_eval_measurable hN _).sub
    (noise_eval_measurable hN _)
  have hgauss : IsGaussianProcess (Sum.elim A Z) N.law := by
    apply (noise_gaussian hN).of_isGaussianProcess
    intro i
    cases i with
    | inl r =>
      refine ⟨{min r s}, ContinuousLinearMap.proj ⟨min r s, by simp⟩, ?_⟩
      intro ξ
      rfl
    | inr t =>
      refine ⟨{s+t,s}, ContinuousLinearMap.proj ⟨s+t, by simp⟩ -
        ContinuousLinearMap.proj ⟨s, by simp⟩, ?_⟩
      intro ξ
      rfl
  change IndepFun (fun ξ r => A r ξ) (fun ξ t => Z t ξ) N.law
  apply hgauss.indepFun_of_covariance_strongDual
    (fun r => (hmA r).aemeasurable) (fun t => (hmZ t).aemeasurable)
  intro r t L₁ L₂
  have h := indep_past_eval_increment hN (min r s) s (s+t)
    (by positivity) (by exact_mod_cast min_le_right r s) (by linarith [t.coe_nonneg])
  have h' : IndepFun (L₁ ∘ A r) (L₂ ∘ Z t) N.law := by
    simpa [A, Z, NNReal.coe_add] using h.comp L₁.continuous.measurable L₂.continuous.measurable
  apply h'.covariance_eq_zero
  · exact ((hgauss.hasGaussianLaw_eval (.inl r)).map L₁).memLp_two
  · exact ((hgauss.hasGaussianLaw_eval (.inr t)).map L₂).memLp_two

end SigmaModel.EuclidHeatTools
