module

import Phi44.Proofs.S7b.HsInv.SobolevSmooth
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Local regularity of the weak tensor system

Localize a very weak solution by smooth compact cutoffs. The localized
Laplacian loses at most one Sobolev derivative relative to the field, so
the Bessel potential estimate improves interior regularity by one at each
iteration. Adapted from
`archive/v1/Phi44/Frontier/W15D/EllipticRegularity.lean`.
-/

public section

open MeasureTheory FourierTransform TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap ENNReal ContDiff RealInnerProductSpace

namespace Phi44.Proofs.HsRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The very weak form of the system `-Δ u_i + b ⋅ ∇^* u_i + Σ_j c_ij u_j = S_i`,
in which all derivatives fall on the test function:
`∫ u_i Δψ = (Σ_k ∫ u_i b_k ∂_k ψ) + (Σ_j ∫ c_ij u_j ψ) - ∫ S_i ψ`. -/
@[expose] def IsVeryWeakSolution (e : OrthonormalBasis ι ℝ E) (b : ι → E → ℂ)
    (c : κ → κ → E → ℂ) (S u : κ → E → ℂ) : Prop :=
  ∀ i (ψ : E → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, u i x * ∑ k, fderiv ℝ (fun y => fderiv ℝ ψ y (e k)) x (e k) =
      (∑ k, ∫ x, u i x * (b k x * fderiv ℝ ψ x (e k))) +
        (∑ j, ∫ x, c i j x * u j x * ψ x) - ∫ x, S i x * ψ x

/-- Multiplication by a compactly supported smooth function takes a locally
square integrable function to a square integrable one. -/
private theorem memLp_cutoff {u : E → ℂ}
    (hu : ∀ K : Set E, IsCompact K → MemLp u 2 (volume.restrict K))
    {θ : E → ℂ} (hθ : Continuous θ) (hc : HasCompactSupport θ) :
    MemLp (fun x => θ x * u x) 2 (volume : Measure E) := by
  let K := tsupport θ
  have hK : IsCompact K := hc
  obtain ⟨B, hB⟩ := hθ.bounded_above_of_compact_support hc
  have h : MemLp (fun x => θ x * u x) 2 (volume.restrict K) :=
    MemLp.fun_mul (p := ∞) (memLp_top_of_bound hθ.aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)) (hu K hK)
  have he : K.indicator (fun x => θ x * u x) = fun x => θ x * u x :=
    Set.indicator_eq_self.mpr fun x hx => subset_tsupport θ (left_ne_zero_of_mul hx)
  rw [← he, memLp_indicator_iff_restrict hK.measurableSet]
  exact h

private noncomputable def cutL2 {u : E → ℂ}
    (hu : ∀ K : Set E, IsCompact K → MemLp u 2 (volume.restrict K))
    {θ : E → ℂ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) : Lp ℂ 2 (volume : Measure E) :=
  (memLp_cutoff hu hθ.continuous hc).toLp _

private theorem cutL2_apply {u : E → ℂ}
    (hu : ∀ K : Set E, IsCompact K → MemLp u 2 (volume.restrict K))
    {θ : E → ℂ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (φ : 𝓢(E, ℂ)) :
    (cutL2 hu hθ hc : 𝓢'(E, ℂ)) φ = ∫ x, u x * (θ x * φ x) := by
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cutoff hu hθ.continuous hc).coeFn_toLp] with x hx
  change φ x * cutL2 hu hθ hc x = _
  rw [show cutL2 hu hθ hc x = θ x * u x from hx]
  ring

private theorem cut_integrable {u : E → ℂ}
    (hu : ∀ K : Set E, IsCompact K → MemLp u 2 (volume.restrict K))
    {θ : E → ℂ} (hθ : Continuous θ) (hc : HasCompactSupport θ) :
    Integrable (fun x => u x * θ x) := by
  have hK : IsCompact (tsupport θ) := hc
  have h₁ : IntegrableOn (fun x => θ x * u x) (tsupport θ) := by
    have : IsFiniteMeasure (volume.restrict (tsupport θ)) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hθ.bounded_above_of_compact_support hc
    exact ((hu _ hK).integrable (by norm_num)).bdd_mul hθ.aestronglyMeasurable
      (Filter.Eventually.of_forall hB)
  have h₂ := (integrableOn_iff_integrable_of_support_subset (s := tsupport θ)
    (fun x hx => subset_tsupport θ (left_ne_zero_of_mul hx))).mp h₁
  simpa only [mul_comm] using h₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_mul_apply' {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x v : E) : fderiv ℝ (fun y => f y * g y) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_partial {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_two_mul {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x v : E) : fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y v) x v =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x + 2 * (fderiv ℝ f x v * fderiv ℝ g x v) +
        f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v := by
  have h : (fun y => fderiv ℝ (fun z => f z * g z) y v) =
      fun y => fderiv ℝ f y v * g y + f y * fderiv ℝ g y v :=
    funext fun y => fderiv_mul_apply' hf hg y v
  have h₁ := (contDiff_partial hf v).mul hg
  have h₂ := hf.mul (contDiff_partial hg v)
  rw [h, fderiv_fun_add (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x), add_apply,
    fderiv_mul_apply' (contDiff_partial hf v) hg, fderiv_mul_apply' hf (contDiff_partial hg v)]
  ring

/-- The localized equation: the Laplacian of `η u_i` is a first derivative of
compactly cut off unknowns plus cut off unknowns plus a smooth source. -/
private theorem localized_laplacian {e : OrthonormalBasis ι ℝ E} {b : ι → E → ℂ}
    {c : κ → κ → E → ℂ} {S u : κ → E → ℂ}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hu : ∀ i (K : Set E), IsCompact K → MemLp (u i) 2 (volume.restrict K))
    (hw : IsVeryWeakSolution e b c S u) (i : κ)
    {η : E → ℂ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) :
    ∃ (θ₁ : ι → E → ℂ) (h₁ : ∀ k, ContDiff ℝ ∞ (θ₁ k)) (c₁ : ∀ k, HasCompactSupport (θ₁ k))
      (θ₂ : E → ℂ) (h₂ : ContDiff ℝ ∞ θ₂) (c₂ : HasCompactSupport θ₂)
      (θ₃ : κ → E → ℂ) (h₃ : ∀ j, ContDiff ℝ ∞ (θ₃ j)) (c₃ : ∀ j, HasCompactSupport (θ₃ j))
      (G : 𝓢(E, ℂ)),
      Δ (cutL2 (hu i) hη hcη : 𝓢'(E, ℂ)) =
        ∑ k, ∂_{e k} (cutL2 (hu i) (h₁ k) (c₁ k) : 𝓢'(E, ℂ)) + (cutL2 (hu i) h₂ c₂ : 𝓢'(E, ℂ)) +
          ∑ j, (cutL2 (hu j) (h₃ j) (c₃ j) : 𝓢'(E, ℂ)) + (G : 𝓢'(E, ℂ)) := by
  have hd (k : ι) := contDiff_partial hη (e k)
  have hdd (k : ι) := contDiff_partial (hd k) (e k)
  have cd (k : ι) : HasCompactSupport fun y => fderiv ℝ η y (e k) := hcη.fderiv_apply ℝ _
  have cdd (k : ι) : HasCompactSupport fun y => fderiv ℝ (fun z => fderiv ℝ η z (e k)) y (e k) :=
    (cd k).fderiv_apply ℝ _
  let θ₁ (k : ι) (x : E) := 2 * fderiv ℝ η x (e k) - b k x * η x
  let θ₂ (x : E) := ∑ k, (b k x * fderiv ℝ η x (e k) -
    fderiv ℝ (fun z => fderiv ℝ η z (e k)) x (e k))
  let θ₃ (j : κ) (x : E) := c i j x * η x
  have h₁ (k : ι) : ContDiff ℝ ∞ (θ₁ k) := (contDiff_const.mul (hd k)).sub ((hb k).mul hη)
  have h₂ : ContDiff ℝ ∞ θ₂ := ContDiff.sum fun k _ => ((hb k).mul (hd k)).sub (hdd k)
  have h₃ (j : κ) : ContDiff ℝ ∞ (θ₃ j) := (hc i j).mul hη
  have c₁ (k : ι) : HasCompactSupport (θ₁ k) := (cd k).mul_left.sub hcη.mul_left
  have c₃ (j : κ) : HasCompactSupport (θ₃ j) := hcη.mul_left
  have c₂ : HasCompactSupport θ₂ := by
    refine HasCompactSupport.of_support_subset_isCompact hcη fun x hx => ?_
    by_contra hn
    refine hx (Finset.sum_eq_zero fun k _ => ?_)
    have hz : η =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have hz' : (fun y => fderiv ℝ η y (e k)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hz.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy]
      simp
    rw [hz'.eq_of_nhds, hz'.fderiv_eq]
    simp
  have hG : ContDiff ℝ ∞ (fun x => -(S i x * η x)) := ((hS i).mul hη).neg
  have cG : HasCompactSupport (fun x => -(S i x * η x)) := hcη.mul_left.neg
  refine ⟨θ₁, h₁, c₁, θ₂, h₂, c₂, θ₃, h₃, c₃, cG.toSchwartzMap hG, ?_⟩
  ext φ
  have hφ : ContDiff ℝ ∞ φ := φ.smooth ⊤
  have hφd (k : ι) : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (e k) := contDiff_partial hφ (e k)
  have hφdd (k : ι) := contDiff_partial (hφd k) (e k)
  have hI {v : E → ℂ} (hv : ∀ K : Set E, IsCompact K → MemLp v 2 (volume.restrict K))
      {θ g : E → ℂ} (hθ : ContDiff ℝ ∞ θ) (cθ : HasCompactSupport θ) (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x => v x * (θ x * g x)) :=
    cut_integrable hv (hθ.continuous.mul hg.continuous) cθ.mul_right
  have H := hw i (fun x => η x * φ x) (hη.mul hφ) hcη.mul_right
  have hL : (Δ (cutL2 (hu i) hη hcη : 𝓢'(E, ℂ))) φ =
      ∑ k, ∫ x, u i x * (η x * fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x (e k)) := by
    rw [laplacian_eq_sum e, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lineDerivOp_apply_apply, lineDerivOp_apply_apply, cutL2_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change u i x * (η x * (-∂_{e k} (-∂_{e k} φ)) x) = _
    rw [lineDerivOp_neg, neg_neg]
    rfl
  have hR₁ (k : ι) : (∂_{e k} (cutL2 (hu i) (h₁ k) (c₁ k) : 𝓢'(E, ℂ))) φ =
      -∫ x, u i x * (θ₁ k x * fderiv ℝ φ x (e k)) := by
    rw [lineDerivOp_apply_apply, cutL2_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change u i x * (θ₁ k x * -(fderiv ℝ φ x (e k))) = _
    ring
  have hR₃ : ((cG.toSchwartzMap hG : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) φ = -∫ x, S i x * (η x * φ x) := by
    rw [SchwartzMap.coe_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change φ x * -(S i x * η x) = _
    ring
  simp only [add_apply, sum_apply, hR₁, hR₃, hL, cutL2_apply]
  have hE₁ : ∫ x, u i x * ∑ k, fderiv ℝ (fun y => fderiv ℝ (fun z => η z * φ z) y (e k)) x (e k) =
      ∑ k, ((∫ x, u i x * (fderiv ℝ (fun y => fderiv ℝ η y (e k)) x (e k) * φ x)) +
        (∫ x, u i x * (2 * fderiv ℝ η x (e k) * fderiv ℝ φ x (e k))) +
          ∫ x, u i x * (η x * fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x (e k))) := by
    have hi₁ (k : ι) := hI (hu i) (hdd k) (cdd k) hφ
    have hi₂ (k : ι) : Integrable fun x => u i x * (2 * fderiv ℝ η x (e k) * fderiv ℝ φ x (e k)) :=
      hI (hu i) (contDiff_const.mul (hd k)) (cd k).mul_left (hφd k)
    have hi₃ (k : ι) := hI (hu i) hη hcη (hφdd k)
    have hk (k : ι) := integral_add (hi₁ k) (hi₂ k)
    have hk' (k : ι) := integral_add ((hi₁ k).add (hi₂ k)) (hi₃ k)
    simp only [Pi.add_apply] at hk'
    simp only [← hk, ← hk']
    refine Eq.trans ?_ (integral_finsetSum _ fun k _ => ((hi₁ k).add (hi₂ k)).add (hi₃ k))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [fderiv_two_mul hη hφ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hE₂ (k : ι) : ∫ x, u i x * (b k x * fderiv ℝ (fun z => η z * φ z) x (e k)) =
      (∫ x, u i x * (b k x * fderiv ℝ η x (e k) * φ x)) +
        ∫ x, u i x * (b k x * η x * fderiv ℝ φ x (e k)) := by
    rw [← integral_add (hI (hu i) ((hb k).mul (hd k)) (cd k).mul_left hφ)
      (hI (hu i) ((hb k).mul hη) hcη.mul_left (hφd k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [fderiv_mul_apply' hη hφ]
    ring
  have hE₃ (j : κ) : ∫ x, c i j x * u j x * (η x * φ x) = ∫ x, u j x * (θ₃ j x * φ x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [θ₃]; ring)
  have hE₄ (k : ι) : ∫ x, u i x * (θ₁ k x * fderiv ℝ φ x (e k)) =
      (∫ x, u i x * (2 * fderiv ℝ η x (e k) * fderiv ℝ φ x (e k))) -
        ∫ x, u i x * (b k x * η x * fderiv ℝ φ x (e k)) := by
    rw [← integral_sub (hI (hu i) (contDiff_const.mul (hd k)) (cd k).mul_left (hφd k))
      (hI (hu i) ((hb k).mul hη) hcη.mul_left (hφd k))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [θ₁]; ring)
  have hE₅ : ∫ x, u i x * (θ₂ x * φ x) =
      ∑ k, ((∫ x, u i x * (b k x * fderiv ℝ η x (e k) * φ x)) -
        ∫ x, u i x * (fderiv ℝ (fun y => fderiv ℝ η y (e k)) x (e k) * φ x)) := by
    have hi₁ (k : ι) := hI (hu i) ((hb k).mul (hd k)) (cd k).mul_left hφ
    have hi₂ (k : ι) := hI (hu i) (hdd k) (cdd k) hφ
    have hk (k : ι) := integral_sub (hi₁ k) (hi₂ k)
    simp only [← hk]
    refine Eq.trans ?_ (integral_finsetSum _ fun k _ => (hi₁ k).sub (hi₂ k))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [θ₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hE₁] at H
  simp only [hE₂, hE₃] at H
  simp only [hE₄, hE₅]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at H ⊢
  linear_combination H

private theorem memSobolev_sum {α : Type*} (A : Finset α) (s : ℝ) (f : α → 𝓢'(E, ℂ))
    (hf : ∀ a ∈ A, MemSobolev s 2 (f a)) : MemSobolev s 2 (∑ a ∈ A, f a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact memSobolev_fun_zero E ℂ s 2
  | insert a A ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a A)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem cutoff_memSobolev {e : OrthonormalBasis ι ℝ E} {b : ι → E → ℂ}
    {c : κ → κ → E → ℂ} {S u : κ → E → ℂ}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hu : ∀ i (K : Set E), IsCompact K → MemLp (u i) 2 (volume.restrict K))
    (hw : IsVeryWeakSolution e b c S u) (n : ℕ) :
    ∀ (i : κ) (η : E → ℂ) (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η),
      MemSobolev (n : ℝ) 2 (cutL2 (hu i) hη hcη : 𝓢'(E, ℂ)) := by
  induction n with
  | zero =>
    intro i η hη hcη
    rw [Nat.cast_zero]
    exact memSobolev_zero_iff.mpr ⟨_, rfl⟩
  | succ n ih =>
    intro i η hη hcη
    rw [Nat.cast_succ]
    refine sobolev_gain (ih i η hη hcη) ?_
    obtain ⟨θ₁, h₁, c₁, θ₂, h₂, c₂, θ₃, h₃, c₃, G, hG⟩ :=
      localized_laplacian hb hc hS hu hw i hη hcη
    rw [hG]
    have hle : (n : ℝ) - 1 ≤ n := by linarith
    have p₁ : MemSobolev ((n : ℝ) - 1) 2
        (∑ k, ∂_{e k} (cutL2 (hu i) (h₁ k) (c₁ k) : 𝓢'(E, ℂ))) :=
      memSobolev_sum _ _ _ fun k _ => (ih i _ (h₁ k) (c₁ k)).lineDerivOp
    have p₂ : MemSobolev ((n : ℝ) - 1) 2 (cutL2 (hu i) h₂ c₂ : 𝓢'(E, ℂ)) :=
      (ih i _ h₂ c₂).mono hle
    have p₃ : MemSobolev ((n : ℝ) - 1) 2 (∑ j, (cutL2 (hu j) (h₃ j) (c₃ j) : 𝓢'(E, ℂ))) :=
      memSobolev_sum _ _ _ fun j _ => (ih j _ (h₃ j) (c₃ j)).mono hle
    exact ((p₁.add p₂).add p₃).add G.memSobolev

/-- A function that agrees almost everywhere with a smooth function after
every smooth compact cutoff has a smooth representative. -/
private theorem exists_smooth_of_cutoffs {u : E → ℂ}
    (h : ∀ η : E → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ (fun x => η x * u x) =ᵐ[volume] g) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ u =ᵐ[volume] g := by
  have hloc (n : ℕ) : ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧
      ∀ᵐ x, x ∈ Metric.ball (0 : E) (n + 1) → u x = g x := by
    let χ : ContDiffBump (0 : E) := ⟨n + 1, n + 2, by positivity, by linarith⟩
    obtain ⟨g, hg, he⟩ := h (fun x => (χ x : ℂ)) (Complex.ofRealCLM.contDiff.comp χ.contDiff)
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
    refine ⟨g, hg, he.mono fun x hx hb => ?_⟩
    have h₁ : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hb)
    simpa only [h₁, Complex.ofReal_one, one_mul] using hx
  choose g hg he using hloc
  have hag (m n : ℕ) (hmn : m ≤ n) : Set.EqOn (g m) (g n) (Metric.ball (0 : E) (m + 1)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ Metric.isOpen_ball
      (hg m).continuous.continuousOn (hg n).continuous.continuousOn
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr ?_
    filter_upwards [he m, he n] with x h₁ h₂ hx
    rw [← h₁ hx, ← h₂ (Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hmn) hx)]
  let G (x : E) := g ⌈‖x‖⌉₊ x
  have hmem (x : E) : x ∈ Metric.ball (0 : E) (⌈‖x‖⌉₊ + 1) := by
    rw [mem_ball_zero_iff]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hG (n : ℕ) (x : E) (hx : x ∈ Metric.ball (0 : E) (n + 1)) : G x = g n x := by
    rcases le_total ⌈‖x‖⌉₊ n with hn | hn
    · exact hag _ _ hn (hmem x)
    · exact (hag _ _ hn hx).symm
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · refine (hg ⌈‖x‖⌉₊).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (hmem x)] with y hy
    exact hG _ y hy
  · filter_upwards [ae_all_iff.mpr he] with x hx
    exact hx _ (hmem x)

/-- A locally square-integrable solution of the very weak system has smooth representatives. -/
theorem exists_smooth_of_isVeryWeakSolution {e : OrthonormalBasis ι ℝ E} {b : ι → E → ℂ}
    {c : κ → κ → E → ℂ} {S u : κ → E → ℂ}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hu : ∀ i (K : Set E), IsCompact K → MemLp (u i) 2 (volume.restrict K))
    (hw : IsVeryWeakSolution e b c S u) (i : κ) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ u i =ᵐ[volume] g := by
  refine exists_smooth_of_cutoffs fun η hη hcη => ?_
  obtain ⟨g, hg, he⟩ := sobolev_smooth (cutL2 (hu i) hη hcη)
    fun n => cutoff_memSobolev hb hc hS hu hw n i η hη hcη
  exact ⟨g, hg, ((memLp_cutoff (hu i) hη.continuous hcη).coeFn_toLp).symm.trans he⟩

end Phi44.Proofs.HsRegularity
