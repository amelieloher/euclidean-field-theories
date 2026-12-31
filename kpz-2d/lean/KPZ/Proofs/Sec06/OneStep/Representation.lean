module

public import KPZ.Defs.TrialOperators
public import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Trial.Transfer
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.WithDensity

/-!
Finite kernel representation of the strength-free trial recursion in Lemma 6.6.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace KPZ.Trial
namespace OneStep

public theorem represented_congr {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {F G : (E → ℝ) → A → ℝ} (hF : Represented F)
    (h : ∀ f, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ a, G f a = F f a) :
    Represented G := by
  obtain ⟨κ,ν,hκ,hν,he⟩ := hF
  exact ⟨κ,ν,hκ,hν,fun f hf hC a => (h f hf hC a).trans (he f hf hC a)⟩

public theorem represented_integrate_param {A B E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    {F : (E → ℝ) → A × B → ℝ} (hF : Represented F) (κ : Kernel A B) [IsFiniteKernel κ] :
    Represented (fun f a => ∫ b, F f (a,b) ∂κ a) := by
  have H := hF.integrate (Kernel.id ×ₖ κ)
  refine represented_congr H fun f hf hC a => ?_
  obtain ⟨ν, μ, _, _, h⟩ := hF
  have hmeas : Measurable (F f) := by
    have he := h f hf hC
    rw [funext he]
    exact (hf.stronglyMeasurable.integral_kernel).measurable.sub
      (hf.stronglyMeasurable.integral_kernel).measurable
  change _ = ∫ p, F f p ∂(Kernel.id ×ₖ κ) a
  have hg : Measurable (Prod.mk a : B → A × B) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map hg.aemeasurable hmeas.aestronglyMeasurable]

public theorem represented_insertion {E : Type*} [MeasurableSpace E] {n : ℕ}
    (W : Plane → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ x, |W x| ≤ B)
    (F : ℕ → (E → ℝ) → ℝ × (Fin n → Plane) → ℝ) (hF : ∀ c, Represented (F c)) (c : ℕ) :
    Represented (fun f (p : ℝ × (Fin (n + 2) → Plane)) =>
      insertion W (fun b X => F b f (p.1,X)) c p.2) := by
  classical
  unfold insertion insertionJet
  let A := ℝ × (Fin (n + 2) → Plane)
  have hc (σ : Equiv.Perm (Fin (n + 2))) (b : ℕ) :
      Represented (fun f (p : A) => F b f (p.1,firstPositions (p.2 ∘ σ))) :=
    (hF b).comap (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (σ (Fin.castAdd 2 i))).comp measurable_snd))
  have hshift (σ : Equiv.Perm (Fin (n + 2))) (k : ℕ) :
      Represented (fun f (p : A) => if k ≤ c then
        F (c - k) f (p.1,firstPositions (p.2 ∘ σ)) else 0) := by
    by_cases h : k ≤ c
    · simpa only [ite_eq_left h] using hc σ (c-k)
    · simpa only [ite_eq_right h] using (Represented.zero (E := E) (A := A))
  have hmul {G : (E → ℝ) → A → ℝ} (hG : Represented G) (a b : Fin (n + 2)) :
      Represented (fun f (p : A) => G f p * W (p.2 a - p.2 b)) := by
    have hm : Measurable (fun p : A => W (p.2 a - p.2 b)) :=
      hW.comp (((measurable_pi_apply a).comp measurable_snd).sub
        ((measurable_pi_apply b).comp measurable_snd))
    simpa only [mul_comm] using hG.mul hm (fun p => hB (p.2 a - p.2 b))
  have hconst {G : (E → ℝ) → A → ℝ} (hG : Represented G) (a : ℝ) :
      Represented (fun f p => a * G f p) := hG.mul measurable_const fun _ => le_rfl
  apply hconst
  apply Represented.sum
  intro σ _
  apply Represented.add
  · apply Represented.add
    · simp only [Finset.mul_sum]
      exact Represented.sum _ fun i _ => Represented.sum _ fun j _ =>
        hmul (hc σ c) (σ (Fin.castAdd 2 i)) (σ (Fin.castAdd 2 j))
    · have hG := (hshift σ 1).sub (hconst (hc σ c) n)
      simp only [Finset.mul_sum, ite_apply, Pi.zero_apply]
      exact Represented.sum _ fun i _ => hmul hG (σ (Fin.castAdd 2 i)) (σ (Fin.natAdd n 0))
  · have hG := ((hshift σ 2).sub (hconst (hshift σ 1) (2 * n + 1))).add
        (hconst (hc σ c) (n * (n + 1)))
    simp only [ite_apply, Pi.zero_apply, div_eq_inv_mul]
    exact hmul (hconst hG 2⁻¹) (σ (Fin.natAdd n 0)) (σ (Fin.natAdd n 1))

private noncomputable def truncTime (T t : ℝ) : ℝ := min T (max 0 t)

private theorem measurable_truncTime (T : ℝ) : Measurable (truncTime T) :=
  measurable_const.min (measurable_const.max measurable_id)

private theorem truncTime_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : truncTime T t = t := by
  rw [truncTime, max_eq_right ht.1, min_eq_right ht.2]

private theorem truncTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    truncTime T t ∈ Icc 0 T :=
  ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩

private noncomputable def timeKernel {A : Type*} [MeasurableSpace A]
    (T : ℝ) (a : A → ℝ) : Kernel A ℝ :=
  (Kernel.const A (volume.restrict (Ioc 0 T))).withDensity
    (fun p r => (Iic (a p)).indicator 1 r)

private theorem timeKernel_finite {A : Type*} [MeasurableSpace A]
    (T : ℝ) (a : A → ℝ) : IsFiniteKernel (timeKernel T a) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _

private theorem timeKernel_apply {A : Type*} [MeasurableSpace A]
    {T : ℝ} {a : A → ℝ} (ha : Measurable a) (p : A) (hp : a p ≤ T) :
    timeKernel T a p = volume.restrict (Ioc 0 (a p)) := by
  have hm : Measurable (Function.uncurry (fun p r => (Iic (a p)).indicator (1 : ℝ → ℝ≥0∞) r)) :=
    measurable_one.indicator (measurableSet_le measurable_snd (ha.comp measurable_fst))
  rw [timeKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply,
    withDensity_indicator measurableSet_Iic, withDensity_one,
    Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext r
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hp⟩⟩

public theorem represented_transfer {E : Type*} [MeasurableSpace E] {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (n : ℕ) (s : ℝ)
    {F : (E → ℝ) → ℝ × (Fin n → Plane) → ℝ} (hF : Represented F) :
    Represented (fun f (p : TransferState n) =>
      ∫ X, F f (p.1.1,X) ∂transferKernel l n ((s + p.1.1,s + p.1.2),p.2)) := by
  let g (p : TransferState n) := ((s + p.1.1,s + p.1.2),p.2)
  have hg : Measurable g := ((measurable_fst.fst.const_add s).prodMk
    (measurable_fst.snd.const_add s)).prodMk measurable_snd
  have hm : IsMarkovKernel (transferKernel l n) := transferKernel_markov hl hlt n
  let κ := (transferKernel l n).comap g hg
  have hκ : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ((transferKernel l n).comap g hg))
  let p : TransferState n × (Fin n → Plane) → ℝ × (Fin n → Plane) :=
    fun a => (a.1.1.1,a.2)
  have hp : Measurable p := measurable_fst.fst.fst.prodMk measurable_snd
  exact represented_integrate_param (hF.comap hp) κ

/-- The profile recursion is represented by two finite kernels, for times clamped to [0,T]. -/
public theorem profileTrialTest_represented (η : Mollifier) (d : ℝ) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (D : ℕ → ℝ)
    (hW : ∀ j, Measurable (periodize l (trialProfile η d (D j))))
    (hB : ∀ j, ∃ B, ∀ x, |periodize l (trialProfile η d (D j)) x| ≤ B)
    (n j c : ℕ) :
    Represented (fun f (p : ℝ × (Fin (n + 2 * j) → Plane)) =>
      profileTrialTest η d l s D f j (min T (max 0 p.1)) c p.2) := by
  change Represented (fun f (p : ℝ × (Fin (n + 2 * j) → Plane)) =>
    profileTrialTest η d l s D f j (truncTime T p.1) c p.2)
  induction j generalizing c with
  | zero =>
    by_cases hc : c = 0
    · let g (p : ℝ × (Fin n → Plane)) := ((s,s + truncTime T p.1),p.2)
      have hg : Measurable g := (measurable_const.prodMk
        (((measurable_truncTime T).comp measurable_fst).const_add s)).prodMk measurable_snd
      have hm : IsMarkovKernel (transferKernel l n) := transferKernel_markov hl hlt n
      refine represented_congr ((Represented.ofKernel (transferKernel l n)).comap hg) ?_
      intro f hf _ p
      simp only [profileTrialTest, ite_eq_left hc, g, ← transferKernel_integral hs f hf]
    · simp only [profileTrialTest, ite_eq_right hc, Pi.zero_apply]
      exact
        (Represented.zero (E := (Fin n → Plane)) (A := ℝ × (Fin n → Plane)))
  | succ j ih =>
    let W := periodize l (trialProfile η d (D j))
    obtain ⟨B,hBj⟩ := hB j
    have hI := represented_insertion W (hW j) hBj
      (fun b f (p : ℝ × (Fin (n + 2*j) → Plane)) =>
        profileTrialTest η d l s D f j (truncTime T p.1) b p.2) ih c
    have hP := represented_transfer hl hlt (n + 2*j + 2) s hI
    let A := ℝ × (Fin (n + 2*j + 2) → Plane)
    let g (p : A × ℝ) := ((p.2,truncTime T p.1.1),p.1.2)
    have hg : Measurable g := (measurable_snd.prodMk
      ((measurable_truncTime T).comp measurable_fst.fst)).prodMk measurable_fst.snd
    let κ := timeKernel T (fun p : A => truncTime T p.1)
    have hκ : IsFiniteKernel κ := timeKernel_finite _ _
    refine represented_congr (represented_integrate_param (hP.comap hg) κ) ?_
    intro f hf hC p
    have ht := truncTime_mem hT p.1
    rw [show κ p = volume.restrict (Ioc 0 (truncTime T p.1)) from
      timeKernel_apply ((measurable_truncTime T).comp measurable_fst) p ht.2]
    simp only [profileTrialTest, intervalIntegral.integral_of_le ht.1, g]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have htr := truncTime_eq ⟨hr.1.le, hr.2.trans ht.2⟩
    simp only [htr]
    have hsr : 0 < s+r := by linarith [hr.1]
    have hIm : Measurable (insertion W (profileTrialTest η d l s D f j r) c) := by
      obtain ⟨ν,μ,_,_,he⟩ := hI
      have hEq (X : Fin (n + 2*j + 2) → Plane) := he f hf hC (r,X)
      simp only [htr] at hEq
      rw [funext hEq]
      exact ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id)).sub
        ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id))
    exact (transferKernel_integral hsr _ hIm p.2).symm

end OneStep
end KPZ.Trial
