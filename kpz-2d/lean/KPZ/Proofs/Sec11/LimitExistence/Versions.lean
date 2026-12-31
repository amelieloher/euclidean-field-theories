module

public import KPZ.Statements.Sec11.Limit
public import KPZ.Statements.Foundations.LimitExtraction
public import KPZ.Proofs.Sec11.LimitExistence.Metric
import KPZ.Proofs.Sec11.LimitExistence.Moments
import KPZ.Proofs.Foundations.ContinuousModification
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Homeomorph.Lemmas

/-! Local Kolmogorov–Chentsov for the limiting time slices in
Step 2 of the proof of Theorem 11.1. The two time domains carry the max metrics of
their open Euclidean charts. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

private theorem finite_two_dist (x y : Fin 2 → ℝ) :
    dist (x 0, x 1) (y 0, y 1) = dist x y := by
  rw [Prod.dist_eq]
  refine le_antisymm (max_le ((dist_pi_le_iff dist_nonneg).1 le_rfl 0)
    ((dist_pi_le_iff dist_nonneg).1 le_rfl 1)) ((dist_pi_le_iff (le_trans dist_nonneg
      (le_max_left _ _))).2 ?_)
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private def orderedDomain : Set (Fin 2 → ℝ) := {x | x 0 < x 1}

private theorem orderedDomain_open : IsOpen orderedDomain :=
  isOpen_lt (continuous_apply 0) (continuous_apply 1)

private def orderedChart : OrderedTimes ≃ₜ orderedDomain where
  toFun s := ⟨(finTwoArrowEquiv ℝ).symm s.1, by simpa [orderedDomain] using s.2⟩
  invFun x := ⟨(x.1 0, x.1 1), x.2⟩
  left_inv s := Subtype.ext ((finTwoArrowEquiv ℝ).apply_symm_apply s.1)
  right_inv x := Subtype.ext ((finTwoArrowEquiv ℝ).symm_apply_apply x.1)
  continuous_toFun := by
    refine ((Homeomorph.finTwoArrow (X := ℝ)).symm.continuous.comp
      continuous_subtype_val).subtype_mk ?_
  continuous_invFun := ((continuous_apply 0).prodMk (continuous_apply 1) |>.comp
    continuous_subtype_val).subtype_mk fun x => x.2

private theorem orderedChart_dist (s t : OrderedTimes) :
    dist ((orderedChart s).1) ((orderedChart t).1) = dist s t := by
  rw [← finite_two_dist]
  change dist ((finTwoArrowEquiv ℝ) ((finTwoArrowEquiv ℝ).symm s.1))
    ((finTwoArrowEquiv ℝ) ((finTwoArrowEquiv ℝ).symm t.1)) = dist s.1 t.1
  simp only [Equiv.apply_symm_apply]

private def heightChart : ℝ ≃ₜ (univ : Set (Fin 1 → ℝ)) where
  toFun s := ⟨fun _ => s, mem_univ _⟩
  invFun x := x.1 0
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun j => congrArg x.1 (Subsingleton.elim 0 j))
  continuous_toFun := (continuous_pi fun _ => continuous_id).subtype_mk _
  continuous_invFun := (continuous_apply 0).comp continuous_subtype_val

private theorem heightChart_dist (s t : ℝ) :
    dist ((heightChart s).1) ((heightChart t).1) = dist s t := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun _ => le_rfl) ?_
  exact (dist_pi_le_iff (f := (heightChart s).1) (g := (heightChart t).1)
    dist_nonneg).1 le_rfl (0 : Fin 1)

variable {I E A : Type} [MetricSpace I] [NormedAddCommGroup E] [ProperSpace E]
    [SecondCountableTopology E] [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]

private theorem limit_spatial_moment {a b : ∀ n, Ω n → C(E, ℝ)} {x y : A → C(E, ℝ)}
    (h : TendstoInDistribution (fun n ω => (a n ω, b n ω)) atTop
      (fun ω => (x ω, y ω)) P ν) (j : ℕ) {p : ℝ} (hp : 0 ≤ p) {B : ℝ}
    (hb : ∀ᶠ n in atTop,
      (∫⁻ ω, ENNReal.ofReal (spatialDistance j (a n ω) (b n ω)) ^ p ∂P n) ≤ ENNReal.ofReal B ^ p) :
    (∫⁻ ω, ENNReal.ofReal (spatialDistance j (x ω) (y ω)) ^ p ∂ν) ≤ ENNReal.ofReal B ^ p := by
  let : MetricSpace C(E, ℝ) := spatialMetric E
  let g (z : C(E, ℝ) × C(E, ℝ)) := spatialDistance j z.1 z.2 ^ p
  have hc : Continuous g := (Real.continuous_rpow_const hp).comp (continuous_spatialDistance j)
  have he (f g : C(E, ℝ)) : ENNReal.ofReal (spatialDistance j f g ^ p) =
      ENNReal.ofReal (spatialDistance j f g) ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg (spatialDistance_nonneg j f g) hp).symm
  have hh := limit_moment_le h hc
    (fun z => Real.rpow_nonneg (spatialDistance_nonneg j z.1 z.2) _) (by
      simpa only [g, he] using hb)
  simpa only [g, he] using hh

private theorem slice_version {k : ℕ} {D : Set (Fin k → ℝ)} (hD : IsOpen D)
    (e : I ≃ₜ D) (he : ∀ s t : I, dist (e s).1 (e t).1 = dist s t)
    {F : ∀ n, I → Ω n → C(E, ℝ)} {X : I → A → C(E, ℝ)}
    (hm : ∀ s, Measurable (X s))
    (hLaw : ∀ s t, TendstoInDistribution (fun n ω => (F n s ω, F n t ω)) atTop
      (fun ω => (X s ω, X t ω)) P ν)
    {p β : ℝ} (hp : 1 ≤ p) (hβ : (k : ℝ) < β*p)
    (h : ∀ a : I, ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ s t : I, dist s a < ρ → dist t a < ρ → ∀ j : ℕ,
        ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (F n s ω) (F n t ω)) ^ p ∂P n)
          ≤ ENNReal.ofReal (C * dist s t ^ β * ((j : ℝ)+2)^2) ^ p) :
    ∃ Y : A → C(I, C(E, ℝ)), Measurable Y ∧ ∀ s, (fun ω => Y ω s) =ᵐ[ν] X s := by
  let : MetricSpace C(E, ℝ) := spatialMetric E
  have htime (a : D) : ∃ (ρ p q M : ℝ), 0 < ρ ∧ 0 < p ∧ 0 < q ∧ 0 ≤ M ∧
      ∀ s t : D, dist s.1 a.1 < ρ → dist t.1 a.1 < ρ →
        (∫⁻ ω, edist (X (e.symm s) ω) (X (e.symm t) ω) ^ p ∂ν) ≤
          ENNReal.ofReal (M * dist s.1 t.1 ^ ((k : ℝ) + q)) := by
    obtain ⟨ρ, hρ, C, hC, hbound⟩ := h (e.symm a)
    refine ⟨ρ, p, β*p - k, (C * radiusSum)^p, hρ, zero_lt_one.trans_le hp,
      sub_pos.2 hβ, by positivity [radiusSum_nonneg], ?_⟩
    intro s t hs ht
    have hs' : dist (e.symm s) (e.symm a) < ρ := by rw [← he]; simpa only [e.apply_symm_apply]
    have ht' : dist (e.symm t) (e.symm a) < ρ := by rw [← he]; simpa only [e.apply_symm_apply]
    have hb (j : ℕ) := limit_spatial_moment (hLaw (e.symm s) (e.symm t)) j (zero_le_one.trans hp)
      (hbound _ _ hs' ht' j)
    have hC' : 0 ≤ C * dist (e.symm s) (e.symm t) ^ β := by positivity
    have hh := spatial_dist_moment ν (hm (e.symm s)) (hm (e.symm t)) hp hC' hb
    convert hh using 1
    have hst : dist (e.symm s) (e.symm t) = dist s.1 t.1 := by rw [← he]; simp
    rw [hst, ENNReal.ofReal_rpow_of_nonneg (by positivity [radiusSum_nonneg]) (zero_le_one.trans hp)]
    congr 1
    rw [show (k : ℝ) + (β * p - k) = β*p by ring,
      show C * dist s.1 t.1 ^ β * radiusSum = (C * radiusSum) * dist s.1 t.1 ^ β by ring,
      Real.mul_rpow (mul_nonneg hC.le radiusSum_nonneg) (Real.rpow_nonneg dist_nonneg _),
      Real.rpow_mul dist_nonneg]
  obtain ⟨Y, hY, hYe⟩ := Foundations.continuousModificationOnOpen k D hD C(E, ℝ)
    A ν (fun s => X (e.symm s)) (fun s => hm (e.symm s)) htime
  let c : C(I, D) := ⟨e, e.continuous⟩
  refine ⟨fun ω => (Y ω).comp c, (ContinuousMap.continuous_precomp c).measurable.comp hY, ?_⟩
  intro s
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.symm_apply_apply, c] using hYe (e s)

public theorem kernel_version {F : ∀ n, OrderedTimes → Ω n → KernelSlice}
    {X : OrderedTimes → A → KernelSlice} (hm : ∀ s, Measurable (X s))
    (hLaw : ∀ s t, TendstoInDistribution (fun n ω => (F n s ω, F n t ω)) atTop
      (fun ω => (X s ω, X t ω)) P ν)
    {p β : ℝ} (hp : 1 ≤ p) (hβ : 2 < β*p)
    (h : ∀ a : OrderedTimes, ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ s t : OrderedTimes, dist s a < ρ → dist t a < ρ → ∀ j : ℕ,
        ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (F n s ω) (F n t ω)) ^ p ∂P n)
          ≤ ENNReal.ofReal (C * dist s t ^ β * ((j : ℝ)+2)^2) ^ p) :
    ∃ Y : A → C(OrderedTimes, KernelSlice), Measurable Y ∧ ∀ s, (fun ω => Y ω s) =ᵐ[ν] X s :=
  slice_version orderedDomain_open orderedChart orderedChart_dist hm hLaw hp (by simpa using hβ) h

public theorem height_version {F : ∀ n, ℝ → Ω n → Height} {X : ℝ → A → Height}
    (hm : ∀ s, Measurable (X s))
    (hLaw : ∀ s t, TendstoInDistribution (fun n ω => (F n s ω, F n t ω)) atTop
      (fun ω => (X s ω, X t ω)) P ν)
    {p β : ℝ} (hp : 1 ≤ p) (hβ : 1 < β*p)
    (h : ∀ a : ℝ, ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ s t : ℝ, dist s a < ρ → dist t a < ρ → ∀ j : ℕ,
        ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (spatialDistance j (F n s ω) (F n t ω)) ^ p ∂P n)
          ≤ ENNReal.ofReal (C * dist s t ^ β * ((j : ℝ)+2)^2) ^ p) :
    ∃ Y : A → C(ℝ, Height), Measurable Y ∧ ∀ s, (fun ω => Y ω s) =ᵐ[ν] X s :=
  slice_version isOpen_univ heightChart heightChart_dist hm hLaw hp (by simpa using hβ) h

end KPZ.LimitExistenceProof
