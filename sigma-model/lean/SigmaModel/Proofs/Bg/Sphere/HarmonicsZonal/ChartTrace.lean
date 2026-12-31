module

public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.TensorForm
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.DiagonalDeriv
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# HarmonicChartTrace

The graph-chart trace at L3496–L3498, using ambient harmonicity from L3381.
-/

public section

namespace SigmaModel.Bg

open scoped RealInnerProductSpace
open Function Finset HarmonicsZonal

private theorem smooth_spinHarmonic {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l)
    (c : ℝ) : ContDiff ℝ 2 (spinHarmonic P c) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin n => ℝ)).symm
  have hs : ContDiff ℝ 2 (spinPower l : Amb n → SpinTensor n l) := by
    apply L.contDiff.comp
    apply contDiff_pi.2
    intro j
    refine contDiff_prod (fun a _ => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (j a)).contDiff
  exact (P.contDiff.comp hs).const_smul c

private theorem chart_hessian_slot_sum {n l : ℕ} (T : SpinTensor n l)
    (e : Sph n) (u : SpinTangent e) (hu : ‖u‖ = 1) :
    let A := tensorForm T
    let F := fun z => A (fun _ => spinGraphChart e z)
    iteratedFDeriv ℝ 2 F 0 ![u, u] =
      ∑ i : Fin l, ∑ j : Fin l, if j = i then -A (fun _ => (e : Amb n))
        else A (update (update (fun _ => (e : Amb n)) i (u : Amb n)) j (u : Amb n)) := by
  dsimp only
  let A := tensorForm T
  let L := ContinuousLinearMap.pi (fun _ : Fin l => ContinuousLinearMap.id ℝ (Amb n))
  have hf : ContDiffAt ℝ 2 (fun z => A (fun _ => spinGraphChart e z)) 0 :=
    A.contDiff.contDiffAt.comp 0 (L.contDiff.contDiffAt.comp 0 (chart_contDiffAt e))
  rw [diagonal_hessian_at_zero hf]
  obtain ⟨h₁, h₂⟩ := chartRay_derivatives e u hu
  rw [deriv_deriv_diagonal A h₁ h₂]
  simp only [zero_smul, spinGraphChart, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Real.sqrt_one, one_smul, Submodule.coe_zero, add_zero, neg_zero, zero_div, zero_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp only [↓reduceIte, update_idem]
    rw [show -(e : Amb n) = (-1 : ℝ) • (e : Amb n) by simp]
    rw [A.map_update_smul, update_eq_self]
    simp [A]
  · simp [h, A]

private theorem scalar_chart_trace {n l : ℕ} (hn : 0 < n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (e : Sph n) {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℝ (SpinTangent e)) :
    let A := tensorForm T
    (∑ b, iteratedFDeriv ℝ 2 (fun z => A (fun _ => spinGraphChart e z)) 0 ![B b, B b]) =
      (-(l : ℝ) * ((l : ℝ) + n - 2)) * A (fun _ => (e : Amb n)) := by
  classical
  dsimp only
  let A := tensorForm T
  let q := A (fun _ => (e : Amb n))
  have hdim : Fintype.card ι + 1 = n := by
    rw [← Module.finrank_eq_card_basis B.toBasis]
    exact tangent_finrank e
  have hdimR : (Fintype.card ι : ℝ) + 1 = n := by exact_mod_cast hdim
  have hsplit (i j : Fin l) :
      (∑ b, if j = i then -q else
        A (update (update (fun _ => (e : Amb n)) i (B b : Amb n)) j (B b : Amb n))) =
        if j = i then -(Fintype.card ι : ℝ) * q else -q := by
    by_cases h : j = i
    · simp [h, nsmul_eq_mul]
    · simp only [h, ↓reduceIte]
      have ht := tensorForm_trace hn hT (poleBasis e B) (fun _ => (e : Amb n)) (Ne.symm h)
      rw [Fintype.sum_option] at ht
      simp only [poleBasis_none, poleBasis_some, update_eq_self] at ht
      linarith
  simp_rw [chart_hessian_slot_sum T e _ (B.orthonormal.norm_eq_one _)]
  rw [sum_comm]
  trans ∑ i : Fin l, ∑ j : Fin l, if j = i then -(Fintype.card ι : ℝ) * q else -q
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => hsplit i j
  have hi (i : Fin l) : (∑ j : Fin l, if j = i then -(Fintype.card ι : ℝ) * q else -q) =
      -((l : ℝ) + n - 2) * q := by
    have hpos : 1 ≤ l := by have := i.isLt; omega
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [↓reduceIte]
    have hsum : (∑ j ∈ univ.erase i, if j = i then -(Fintype.card ι : ℝ) * q else -q) =
        ∑ _j ∈ univ.erase i, -q :=
      sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
    rw [hsum, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
    linear_combination -q * hdimR
  simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, q, A]
  ring

private theorem chart_trace {n l : ℕ} (hn : 2 ≤ n)
    {P : SpinTensor n l →L[ℝ] SpinTensor n l} {c : ℝ} (h : IsSpinHarmonic P c)
    (e : Sph n) {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (SpinTangent e)) :
    (∑ i, iteratedFDeriv ℝ 2 (spinHarmonic P c ∘ spinGraphChart e) 0 ![B i, B i]) =
      (-(l : ℝ) * ((l : ℝ) + n - 2)) • spinHarmonic P c e := by
  apply ext_inner_left ℝ
  intro S
  let F := spinHarmonic P c ∘ spinGraphChart e
  let J := innerSL ℝ S
  have hf : ContDiffAt ℝ 2 F 0 :=
    (smooth_spinHarmonic P c).contDiffAt.comp 0 (chart_contDiffAt e)
  have hJ : J ∘ F = c • (fun z => tensorForm (P S) (fun _ => spinGraphChart e z)) :=
    funext fun z => harmonic_pairing h (spinGraphChart e z) S
  have hs : ContDiffAt ℝ 2 (fun z => tensorForm (P S) (fun _ => spinGraphChart e z)) 0 := by
    let L := ContinuousLinearMap.pi (fun _ : Fin l => ContinuousLinearMap.id ℝ (Amb n))
    exact (tensorForm (P S)).contDiff.contDiffAt.comp 0
      (L.contDiff.contDiffAt.comp 0 (chart_contDiffAt e))
  change J (∑ i, iteratedFDeriv ℝ 2 F 0 ![B i, B i]) =
    J ((-(l : ℝ) * ((l : ℝ) + n - 2)) • spinHarmonic P c e)
  rw [map_sum, map_smul]
  have hj (i : ι) : J (iteratedFDeriv ℝ 2 F 0 ![B i, B i]) =
      iteratedFDeriv ℝ 2 (J ∘ F) 0 ![B i, B i] := by
    rw [J.iteratedFDeriv_comp_left hf (le_refl _)]
    rfl
  simp_rw [hj, hJ, iteratedFDeriv_const_smul_apply hs, smul_apply]
  rw [← smul_sum, scalar_chart_trace (by omega) (h.2.1 S).1 e B]
  change c * (_ * _) = _ * inner ℝ S (spinHarmonic P c e)
  rw [harmonic_pairing h]
  ring

theorem HarmonicChartTrace.proof : HarmonicChartTrace.Stmt := by
  intro n l hn P c h e ι _ B
  exact chart_trace hn h e B

end SigmaModel.Bg
