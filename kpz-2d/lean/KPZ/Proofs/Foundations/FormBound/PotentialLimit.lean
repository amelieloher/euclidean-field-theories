module

public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FormBound.BridgeEval
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Bounded almost-everywhere convergence of potentials

Absolute continuity at each interior bridge time lifts Lebesgue almost-everywhere
convergence to almost every time along almost every bridge. Two applications of
dominated convergence give pointwise convergence of the kernels. Fatou's lemma
then preserves the squared operator bound.
-/

open Filter MeasureTheory KPZ KPZ.Foundations KPZ.Foundations.FeynmanKac
open scoped ENNReal Topology

namespace KPZ.Foundations.FormBound

private theorem measurable_kernel {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) (α : Fin n → Plane) (t : ℝ) :
    Measurable (Function.uncurry (feynmanKacKernel V α t)) := by
  let E := Fin n → Plane
  have hm : Measurable (fun p : (ℝ × E) × (E × E) =>
      feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2) := feynmanKacMeasurability n V hV
  have hmap : Measurable (fun p : E × E => ((t, α), p)) := measurable_prodMk_left
  change Measurable (fun p : E × E => feynmanKacKernel V α t p.1 p.2)
  have he := hm.comp hmap
  simpa only [Function.comp_def] using he

private theorem kernel_tendsto_of_ae {n : ℕ} {W : ℕ → (Fin n → Plane) → ℝ}
    {V : (Fin n → Plane) → ℝ} (hW : ∀ j, Measurable (W j)) (hV : Measurable V)
    {K : ℝ} (hK : ∀ j z, |W j z| ≤ K)
    (hlim : ∀ᵐ z ∂volume, Tendsto (fun j => W j z) atTop (𝓝 (V z)))
    (α : Fin n → Plane) {t : ℝ} (ht : 0 < t) (x y : Fin n → Plane) :
    Tendsto (fun j => feynmanKacKernel (W j) α t x y) atTop
      (𝓝 (feynmanKacKernel V α t x y)) := by
  let μ : Measure (Fin n → Path) := Measure.pi fun i => bridge 0 t (x i) (y i)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let E (p : ℝ × (Fin n → Path)) : Fin n → Plane := fun i => p.2 i p.1
  let P (z : Fin n → Plane) := Tendsto (fun j => W j z) atTop (𝓝 (V z))
  have hP : MeasurableSet {z | P z} := measurableSet_tendsto_fun hW hV
  have hE : Measurable E := by
    refine Measurable.of_eval fun i => ?_
    have he : Measurable (fun p : Path × ℝ => p.1 p.2) :=
      (continuous_eval : Continuous fun p : Path × ℝ => p.1 p.2).measurable
    have hp : Measurable (fun p : ℝ × (Fin n → Path) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact he.comp (hp.prodMk measurable_fst)
  have hν : ∀ᵐ r ∂ν, r ∈ Set.Ioo 0 t := by
    rw [show ν = volume.restrict (Set.Ioo 0 t) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hpath : ∀ᵐ X ∂μ, ∀ᵐ r ∂ν, P (fun i => X i r) := by
    have hp : MeasurableSet {q : ℝ × (Fin n → Path) | P (fun i => q.2 i q.1)} :=
      hP.preimage hE
    apply (Measure.ae_ae_comm (μ := ν) (ν := μ) hp).mp
    filter_upwards [hν] with r hr
    exact ae_bridge_eval hr.1 hr.2 x y hP hlim
  have hh (X : Fin n → Path) (hX : ∀ᵐ r ∂ν, P (fun i => X i r)) :
      Tendsto (fun j => ∫ r in (0 : ℝ)..t, W j (fun i => X i r)) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, V (fun i => X i r))) := by
    simp_rw [intervalIntegral.integral_of_le ht.le]
    have hm (j : ℕ) : Measurable (fun r : ℝ => W j (fun i => X i r)) :=
      (hW j).comp (Measurable.of_eval fun i => (X i).continuous.measurable)
    exact tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun j => (hm j).aestronglyMeasurable)
      (integrable_const K) (fun j => ae_of_all _ fun r => hK j _) hX
  have hcont : Tendsto (fun j => ∫⁻ X, ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, W j (fun i => X i r))) ∂μ) atTop
      (𝓝 (∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V (fun i => X i r))) ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (Real.exp (K * t)))
    · exact fun j => measurable_expIntegral (hW j) 0 t
    · intro j
      refine ae_of_all _ fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hz := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (f := fun r => W j (fun i => X i r)) (C := K)
        (fun r _ => hK j _)
      rw [sub_zero, abs_of_nonneg ht.le] at hz
      exact (le_abs_self _).trans hz
    · have : IsProbabilityMeasure μ := inferInstanceAs
        (IsProbabilityMeasure (Measure.pi fun i => bridge 0 t (x i) (y i)))
      simp
    · filter_upwards [hpath] with X hX
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh X hX).rexp
  unfold feynmanKacKernel
  exact ENNReal.Tendsto.const_mul hcont (Or.inr (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))

/-- The (L²) bound is closed under uniformly bounded almost-everywhere limits of potentials. -/
public theorem bound_of_ae_potential_limit {n : ℕ} {W : ℕ → (Fin n → Plane) → ℝ}
    {V : (Fin n → Plane) → ℝ} (hW : ∀ j, Measurable (W j)) (hV : Measurable V)
    {K : ℝ} (hK : ∀ j z, |W j z| ≤ K)
    (hlim : ∀ᵐ z ∂volume, Tendsto (fun j => W j z) atTop (𝓝 (V z)))
    (α : Fin n → Plane) {t : ℝ} (ht : 0 < t) {g : (Fin n → Plane) → ℝ≥0∞}
    (hg : Measurable g) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hb : ∀ j, ∫⁻ x, (∫⁻ y, feynmanKacKernel (W j) α t x y * g y) ^ 2 ≤
      c * ∫⁻ y, g y ^ 2) :
    ∫⁻ x, (∫⁻ y, feynmanKacKernel V α t x y * g y) ^ 2 ≤ c * ∫⁻ y, g y ^ 2 := by
  by_cases hgfin : (∫⁻ y, g y ^ 2) = ⊤
  · rw [hgfin, ENNReal.mul_top hc]
    exact le_top
  let a (j : ℕ) (x : Fin n → Plane) := ∫⁻ y, feynmanKacKernel (W j) α t x y * g y
  have hva (j : ℕ) : Measurable (a j) :=
    ((measurable_kernel (hW j) α t).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hab (x : Fin n → Plane) :
      ∫⁻ y, feynmanKacKernel V α t x y * g y ≤ liminf (fun j => a j x) atTop := by
    calc
      _ = ∫⁻ y, liminf (fun j => feynmanKacKernel (W j) α t x y * g y) atTop := by
        apply lintegral_congr_ae
        filter_upwards [ae_lt_top (hg.pow_const 2) hgfin] with y hy
        have hyt : g y ≠ ⊤ := by intro he; simp [he] at hy
        exact (ENNReal.Tendsto.mul_const (kernel_tendsto_of_ae hW hV hK hlim α ht x y) (Or.inr hyt)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun j =>
        ((measurable_kernel (hW j) α t).comp measurable_prodMk_left).mul hg
  have hpow : Monotone (fun z : ℝ≥0∞ => z ^ (2 : ℕ)) :=
    fun _ _ hle => pow_le_pow_left' hle 2
  calc
    _ ≤ ∫⁻ x, liminf (fun j => (a j x) ^ 2) atTop := by
      apply lintegral_mono
      intro x
      exact (hpow (hab x)).trans_eq (hpow.map_liminf_of_continuousAt _
        ((ENNReal.continuous_pow 2).continuousAt))
    _ ≤ liminf (fun j => ∫⁻ x, a j x ^ 2) atTop :=
      lintegral_liminf_le fun j => (hva j).pow_const 2
    _ ≤ _ := (Filter.liminf_le_liminf (Eventually.of_forall hb)).trans_eq (liminf_const _)

end KPZ.Foundations.FormBound
