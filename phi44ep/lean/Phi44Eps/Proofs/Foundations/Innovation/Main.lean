module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.Innovation.Path
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Linarith

/-!
# The innovation is a noise with the same law

Proof of `GaussianInnovation.Stmt` (paper Lemma 11.4, line 3936), without Lévy's characterisation: `charFun_increment` gives `E[1_G e^{i⟨ξ,N_t - N_s⟩}]` for every event `G` of
the past. With `G` the whole space this is the characteristic function; since finite measures are determined by their characteristic functions, it also gives the independence.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs

namespace InnovationStep

variable {X Ω : Type*} [Fintype X] {m₀ : MeasurableSpace Ω} {P : Measure Ω}

private theorem map_restrict [IsProbabilityMeasure P] {D : Ω → X → ℝ} (mD : Measurable D) {F : (X → ℝ) → ℂ} {G : Set Ω}
    (hu : ∀ ξ : X → ℝ, ∫ ω, Complex.exp (((∑ x, ξ x * D ω x : ℝ) : ℂ) * Complex.I) ∂P = F ξ)
    (h : ∀ ξ : X → ℝ, ∫ ω in G, Complex.exp (((∑ x, ξ x * D ω x : ℝ) : ℂ) * Complex.I) ∂P = (P.real G : ℂ) * F ξ) :
    (P.restrict G).map D = P G • P.map D := by
  classical
  have : IsFiniteMeasure (P G • P.map D) := (P.map D).smul_finite (measure_ne_top P G)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL (v : X → ℝ) : L v = ∑ x, L (Pi.single x 1) * v x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have me : Measurable fun v : X → ℝ => Complex.exp ((L v : ℂ) * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_smul_measure, integral_map mD.aemeasurable me.aestronglyMeasurable,
    integral_map mD.aemeasurable me.aestronglyMeasurable]
  have hLD (ω : Ω) : L (D ω) = ∑ x, L (Pi.single x 1) * D ω x := hL (D ω)
  simp only [hLD]
  rw [h, hu, Complex.real_smul]
  rfl

/-- If the characteristic function of `D` on every event `G ∈ 𝓖` is `P(G)` times a fixed function, then `D` is independent of `𝓖`. -/
private theorem indep_of_charFun [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} {D : Ω → X → ℝ} (mD : Measurable[m₀] D) {F : (X → ℝ) → ℂ}
    (h : ∀ ξ : X → ℝ, ∀ G, MeasurableSet[𝓖] G → ∫ ω in G, Complex.exp (((∑ x, ξ x * D ω x : ℝ) : ℂ) * Complex.I) ∂P = (P.real G : ℂ) * F ξ) :
    Indep (MeasurableSpace.comap D inferInstance) 𝓖 P := by
  have hu (ξ : X → ℝ) : ∫ ω, Complex.exp (((∑ x, ξ x * D ω x : ℝ) : ℂ) * Complex.I) ∂P = F ξ := by
    have := h ξ univ (@MeasurableSet.univ Ω 𝓖)
    rwa [Measure.restrict_univ, probReal_univ, Complex.ofReal_one, one_mul] at this
  rw [Indep_iff]
  rintro _ G ⟨B, hB, rfl⟩ hG
  have h1 := congrArg (fun μ : Measure (X → ℝ) => μ B) (map_restrict mD hu fun ξ => h ξ G hG)
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply mD hB, Measure.map_apply mD hB, Measure.restrict_apply (mD hB)] at h1
  rw [h1, mul_comm]

/-- The second moments of a component of the drift. -/
private theorem component_sq {γ : Ω → X → ℝ} {K : ℝ} (hγ : ∀ x, MemLp (fun ω => γ ω x) 2 P ∧ ∫ ω, γ ω x ^ 2 ∂P ≤ K) (ξ : X → ℝ) :
    Integrable (fun ω => (∑ x, ξ x * γ ω x) ^ 2) P ∧ ∫ ω, (∑ x, ξ x * γ ω x) ^ 2 ∂P ≤ (∑ x, ξ x ^ 2) * ∑ _x : X, K := by
  have h1 : MemLp (fun ω => ∑ x, ξ x * γ ω x) 2 P := memLp_finsetSum _ fun x _ => (hγ x).1.const_mul (ξ x)
  have h2 : Integrable (fun ω => ∑ x, γ ω x ^ 2) P := integrable_finsetSum _ fun x _ => (hγ x).1.integrable_sq
  refine ⟨h1.integrable_sq, (integral_mono h1.integrable_sq (h2.const_mul (∑ x, ξ x ^ 2)) fun ω => Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (hγ x).1.integrable_sq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hγ x).2) (Finset.sum_nonneg fun x _ => sq_nonneg _)

private theorem component_condExp [IsFiniteMeasure P] {𝓖 : MeasurableSpace Ω} {γ : Ω → X → ℝ} (hγ : ∀ x, MemLp (fun ω => γ ω x) 2 P)
    (h0 : ∀ x, P[fun ω => γ ω x | 𝓖] =ᵐ[P] 0) (ξ : X → ℝ) : P[fun ω => ∑ x, ξ x * γ ω x | 𝓖] =ᵐ[P] 0 := by
  have e : (fun ω => ∑ x, ξ x * γ ω x) = ∑ x, ξ x • fun ω => γ ω x := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun x _ => ((hγ x).integrable one_le_two).smul (ξ x)) 𝓖).trans ?_
  have h1 : ∀ᵐ ω ∂P, ∀ x, (P[ξ x • fun ω => γ ω x | 𝓖]) ω = 0 := by
    refine ae_all_iff.2 fun x => ?_
    filter_upwards [condExp_smul (μ := P) (ξ x) (fun ω => γ ω x) 𝓖, h0 x] with ω h2 h3
    rw [h2, Pi.smul_apply, h3, Pi.zero_apply, smul_zero]
  filter_upwards [h1] with ω hω
  rw [Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun x _ => hω x

end InnovationStep

open InnovationStep

/-- **The innovation is a noise with the same law** (the step of the proof of Lemma 11.4, line 3936, for which the paper cites Lévy's characterisation). -/
public theorem gaussianInnovation : GaussianInnovation.Stmt := by
  intro X _ Ω m P _ 𝓕 𝓖 T S M γ hT hS hM h𝓖𝓕 mγ hK hγi hγ0 mN
  obtain ⟨K, hK⟩ := hK
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hsub (ω : Ω) (x : X) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable (fun s => γ s ω x) volume a b :=
    (hγi ω x).mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc ha hb)
  have cN (ω : Ω) : ContinuousOn (fun t => M t ω + fun x => ∫ s in (0 : ℝ)..t, γ s ω x) (Icc 0 T) := by
    refine (hM.continuous ω).add (continuousOn_pi.2 fun x => ?_)
    have h := intervalIntegral.continuousOn_primitive_interval' (hγi ω x) (left_mem_uIcc)
    rwa [uIcc_of_le hT] at h
  have key (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (ξ : X → ℝ) (G : Set Ω) (hG : MeasurableSet[𝓖 s] G) :
      ∫ ω in G, Complex.exp (((∑ x, ξ x * ((M t ω + fun x => ∫ r in (0 : ℝ)..t, γ r ω x) x - (M s ω + fun x => ∫ r in (0 : ℝ)..s, γ r ω x) x) : ℝ) : ℂ) * Complex.I) ∂P =
        (P.real G : ℂ) * Complex.exp (((-(1 / 2) * ∫ u in s..t, ∑ x, ∑ y, ξ x * S u x y * ξ y : ℝ)) : ℂ) := by
    have hI {r : ℝ} (hr : r ∈ Icc s t) : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
    have mc : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => ∑ x, ξ x * γ r ω x) :=
      Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp mγ).const_mul (ξ x)
    have mM (u : ℝ) (hu : u ∈ Icc s t) : Measurable (M u) := (hM.measurable u (hI hu)).mono (𝓕.le u) le_rfl
    have mlin : Measurable fun v : X → ℝ => ∑ x, ξ x * v x := by fun_prop
    have clin : Continuous fun v : X → ℝ => ∑ x, ξ x * v x := by fun_prop
    have h := charFun_increment (P := P) (𝓖 := 𝓖) (K := (∑ x, ξ x ^ 2) * ∑ _x : X, K) 𝓖.le (fun _ _ h => 𝓖.mono h) hst hG
      (Y := fun u ω => ∑ x, ξ x * (M u ω + fun x => ∫ r in (0 : ℝ)..u, γ r ω x) x) (a := fun u ω => ∑ x, ξ x * M u ω x) (c := fun r ω => ∑ x, ξ x * γ r ω x)
      (q := fun u => 1 / 2 * ∑ x, ∑ y, ξ x * S u x y * ξ y) ?_ (fun u hu => mlin.comp (mN u (hI hu))) (fun ω => clin.comp_continuousOn ((cN ω).mono fun u hu => hI hu))
      ?_ (fun u hu => mlin.comp (mM u hu)) ?_ ?_ mc (fun r hr => component_sq (fun x => hK r (hI hr) x) ξ)
      (fun r hr => component_condExp (fun x => (hK r (hI hr) x).1) (fun x => hγ0 r (hI hr) x) ξ)
    · rw [intervalIntegral.integral_const_mul, ← neg_mul] at h
      rw [← h]
      simp only [mul_sub, Finset.sum_sub_distrib]
    · refine continuousOn_const.mul (continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ => ?_)
      exact (continuousOn_const.mul ((hS x y).mono fun u hu => hI hu)).mul continuousOn_const
    · intro u v hu huv hv ω
      have hu' : u ∈ Icc 0 T := hI ⟨hu, huv.le.trans hv⟩
      have hv' : v ∈ Icc 0 T := hI ⟨hu.trans huv.le, hv⟩
      have e : ∫ r in Ioc u v, ∑ x, ξ x * γ r ω x = ∑ x, ξ x * ((∫ r in (0 : ℝ)..v, γ r ω x) - ∫ r in (0 : ℝ)..u, γ r ω x) := by
        rw [← intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_finsetSum fun x _ => (hsub ω x hu' hv').const_mul (ξ x)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_interval_sub_left (hsub ω x h0T hv') (hsub ω x h0T hu')]
      rw [e]
      simp only [Pi.add_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    · intro u v hu huv hv
      refine indep_of_indep_of_le (hM.indep u v (hs.trans hu) huv.le (hv.trans ht)) ?_ (h𝓖𝓕 u)
      have e : (fun ω => (∑ x, ξ x * M v ω x) - ∑ x, ξ x * M u ω x) = (fun w : X → ℝ => ∑ x, ξ x * w x) ∘ fun ω => M v ω - M u ω := by
        funext ω
        simp only [Function.comp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono mlin.comap_le
    · intro u v hu huv hv
      have h := hM.charFun u v (hs.trans hu) huv.le (hv.trans ht) ξ
      rw [intervalIntegral.integral_const_mul, ← neg_mul, ← h]
      simp only [mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun ω => ?_, mN, cN, fun s t hs hst ht => ?_, fun s t hs hst ht ξ => ?_⟩
  · funext x
    simp [hM.zero ω]
  · have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
    exact indep_of_charFun (((mN t ht').mono (𝓖.le t) le_rfl).sub ((mN s hs').mono (𝓖.le s) le_rfl)) fun ξ G hG => key s t hs hst ht ξ G hG
  · have h := key s t hs hst ht ξ univ MeasurableSet.univ
    rwa [Measure.restrict_univ, probReal_univ, Complex.ofReal_one, one_mul] at h

end Phi44Eps.Proofs
