module

public import Phi44.Proofs.P1.Couple.SpectralSpace
import Mathlib.MeasureTheory.Function.L2Space

/-! The real spectral subspace in the Fourier-multiplier construction
at paper line 3356. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal ComplexConjugate

private theorem fixed_mem_real_span {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (a : ι → E) (hd : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤)
    (J : E →L[ℝ] E) (hc : ∀ (c : ℂ) (z : E), J (c • z) = conj c • J z)
    (ha : ∀ i, J (a i) = a i) {z : E} (hz : J z = z) :
    z ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure := by
  let R := Submodule.span ℝ (Set.range a)
  let S := Submodule.span ℂ (Set.range a)
  let P (x : E) := (1 / 2 : ℝ) • (x + J x)
  have hP : Continuous P := (continuous_id.add J.continuous).const_smul _
  have hgen (i : ι) (c : ℂ) : P (c • a i) = c.re • a i := by
    dsimp only [P]
    rw [hc, ha, ← add_smul, ← smul_assoc, Complex.real_smul]
    have hcoeff : (↑(1 / 2 : ℝ) : ℂ) * (c + conj c) = (c.re : ℂ) := by
      apply Complex.ext
      · norm_num [Complex.mul_re]
        ring
      · norm_num [Complex.mul_im]
    rw [hcoeff]
    exact algebraMap_smul ℂ c.re (a i)
  have hmaps : Set.MapsTo P (S : Set E) (R : Set E) := by
    intro x hx
    have hh : ∀ c : ℂ, P (c • x) ∈ R := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact fun c => hgen i c ▸ Submodule.smul_mem R _ (Submodule.subset_span (Set.mem_range_self i))
      | zero => intro c; simpa only [smul_zero, P, map_zero, add_zero] using R.zero_mem
      | add u v _ _ hu hv =>
        intro c
        have hAdd : P (c • (u + v)) = P (c • u) + P (c • v) := by
          simp only [P, smul_add, map_add]
          abel
        rw [hAdd]
        exact R.add_mem (hu c) (hv c)
      | smul c u _ hu =>
        intro d
        rw [smul_smul]
        exact hu _
    change P x ∈ R
    simpa only [one_smul] using hh (1 : ℂ)
  have hz' : z ∈ closure (S : Set E) := by
    change z ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from hd]
    exact Submodule.mem_top
  have hfixed : P z = z := by
    simp only [P, hz, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  exact hfixed ▸ hmaps.closure hP hz'

private theorem fourier_neg_argument {d : Type*} [Fintype d] (n : d → ℤ) (p : UnitAddTorus d) :
    mFourier n (-p) = conj (mFourier n p) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← fourier_neg]
  simp only [fourier_apply, smul_neg, neg_smul]

/-- A square-integrable function with Hermitian symmetry lies in the
closed real span of the characters for any even finite spectral measure. -/
public theorem coupling_mem_real_fourier_span {d : Type*} [Fintype d]
    (μ : Measure (UnitAddTorus d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (hμ : MeasurePreserving (Neg.neg : UnitAddTorus d → UnitAddTorus d) μ μ)
    (u : Lp ℂ 2 μ) (hu : ∀ᵐ p ∂μ, conj (u (-p)) = u p) :
    u ∈ (Submodule.span ℝ (Set.range fun n : d → ℤ =>
      ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier n))).topologicalClosure := by
  let N := (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg hμ :
    Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ)
  let J := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 μ).comp N.toContinuousLinearMap
  have hJ (z : Lp ℂ 2 μ) : ∀ᵐ p ∂μ, J z p = conj (z (-p)) := by
    filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (N z),
      Lp.coeFn_compMeasurePreserving z hμ] with p hp hnp
    change ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 μ (N z)) p = _
    rw [hp]
    exact congrArg conj hnp
  refine fixed_mem_real_span _ (coupling_weighted_fourier_dense μ) J ?_ ?_ ?_
  · intro c z
    apply Lp.ext
    have hsm := hμ.quasiMeasurePreserving.tendsto_ae.eventually (Lp.coeFn_smul c z)
    filter_upwards [hJ (c • z), hJ z, hsm, Lp.coeFn_smul (conj c) (J z)] with p h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.smul_apply, h₂]
    change (↑(c • z) : UnitAddTorus d → ℂ) (-p) = (c • (z : UnitAddTorus d → ℂ)) (-p) at h₃
    rw [h₃, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
  · intro i
    let a := ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier i)
    apply Lp.ext
    have ha : a =ᵐ[μ] mFourier i := ContinuousMap.coeFn_toLp (𝕜 := ℂ) μ (mFourier i)
    filter_upwards [hJ a, ha, hμ.quasiMeasurePreserving.tendsto_ae.eventually ha] with p h₁ h₂ h₃
    change J a p = a p
    rw [h₁, h₂]
    change a (-p) = mFourier i (-p) at h₃
    rw [h₃, fourier_neg_argument, conj_conj]
  · apply Lp.ext
    filter_upwards [hJ u, hu] with p h₁ h₂
    exact h₁.trans h₂

/-- Multiplying a character by a bounded, real, even function yields
an element of the real spectral subspace. -/
public theorem coupling_even_multiplier_mem_real_fourier_span {d : Type*} [Fintype d]
    (μ : Measure (UnitAddTorus d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (hμ : MeasurePreserving (Neg.neg : UnitAddTorus d → UnitAddTorus d) μ μ)
    (w : UnitAddTorus d → ℝ) (hw : Measurable w) {K : ℝ} (hK : ∀ᵐ p ∂μ, |w p| ≤ K)
    (he : ∀ᵐ p ∂μ, w (-p) = w p) (x : d → ℤ) :
    ∃ u : Lp ℂ 2 μ, (u =ᵐ[μ] fun p => (w p : ℂ) * mFourier x p) ∧
      u ∈ (Submodule.span ℝ (Set.range fun n : d → ℤ =>
        ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier n))).topologicalClosure := by
  let f (p : UnitAddTorus d) := (w p : ℂ) * mFourier x p
  have hf : Measurable f := (Complex.continuous_ofReal.measurable.comp hw).mul
    (mFourier x).continuous.measurable
  have hb : ∀ᵐ p ∂μ, ‖f p‖ ≤ K := by
    filter_upwards [hK] with p hp
    have hc : ‖mFourier x p‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm (mFourier x) p).trans_eq mFourier_norm
    change ‖(w p : ℂ) * mFourier x p‖ ≤ K
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hp
  have hm : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable K hb
  let u := hm.toLp f
  have hu : u =ᵐ[μ] f := hm.coeFn_toLp
  refine ⟨u, hu, coupling_mem_real_fourier_span μ hμ u ?_⟩
  have huneg := hμ.quasiMeasurePreserving.tendsto_ae.eventually hu
  filter_upwards [hu, huneg, he] with p hp hnp hwp
  rw [hp, hnp]
  simp only [f, hwp, fourier_neg_argument, map_mul, conj_ofReal, conj_conj]


end Phi44.Proofs
