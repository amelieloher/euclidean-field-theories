module

public import SigmaModel.Statements.Bg.Sphere.Harmonics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Graph-chart derivatives for HarmonicChartTrace

The pole and tangent frame in the calculation at L3496–L3498.
-/

public section

namespace SigmaModel.Bg.HarmonicsZonal

noncomputable section

open Filter Finset
open scoped RealInnerProductSpace Topology

theorem tangent_finrank {n : ℕ} (e : Sph n) :
    Module.finrank ℝ (SpinTangent e) + 1 = n := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : Amb n))
  have he : (e : Amb n) ≠ 0 := by
    intro h0
    have he := norm_eq_of_mem_sphere e
    simp [h0] at he
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin, add_comm] at h
  exact h

private def poleFamily {n : ℕ} {ι : Type*} (e : Sph n)
    (B : ι → SpinTangent e) : Option ι → Amb n :=
  fun i => i.elim e (fun j => B j)

private theorem poleFamily_orthonormal {n : ℕ} {ι : Type*} [Fintype ι]
    (e : Sph n) (B : OrthonormalBasis ι ℝ (SpinTangent e)) :
    Orthonormal ℝ (poleFamily e B) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp [poleFamily, norm_eq_of_mem_sphere]
    | some j =>
      simpa [poleFamily] using Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B j).2
  | some i =>
    cases j with
    | none =>
      simpa [poleFamily] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp (B i).2
    | some j =>
      simpa [poleFamily] using B.inner_eq_ite i j

private theorem poleFamily_spans {n : ℕ} {ι : Type*} [Fintype ι]
    (e : Sph n) (B : OrthonormalBasis ι ℝ (SpinTangent e)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (poleFamily e B)) := by
  intro v _
  let K := Submodule.span ℝ (Set.range (poleFamily e B))
  have he : (e : Amb n) ∈ K := Submodule.subset_span ⟨none, rfl⟩
  have hz : v - ⟪(e : Amb n), v⟫ • (e : Amb n) ∈ SpinTangent e := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    simp
  let z : SpinTangent e := ⟨_, hz⟩
  have hb (i : ι) : (B i : Amb n) ∈ K := Submodule.subset_span ⟨some i, rfl⟩
  have hsum : (z : Amb n) ∈ K := by
    rw [← B.sum_repr z]
    rw [Submodule.coe_sum]
    exact K.sum_mem fun i _ => K.smul_mem _ (hb i)
  simpa [z] using K.add_mem hsum (K.smul_mem ⟪(e : Amb n), v⟫ he)

def poleBasis {n : ℕ} {ι : Type*} [Fintype ι] (e : Sph n)
    (B : OrthonormalBasis ι ℝ (SpinTangent e)) : OrthonormalBasis (Option ι) ℝ (Amb n) :=
  OrthonormalBasis.mk (poleFamily_orthonormal e B) (poleFamily_spans e B)

@[simp] theorem poleBasis_none {n : ℕ} {ι : Type*} [Fintype ι] (e : Sph n)
    (B : OrthonormalBasis ι ℝ (SpinTangent e)) : poleBasis e B none = e := by
  simp [poleBasis, poleFamily]

@[simp] theorem poleBasis_some {n : ℕ} {ι : Type*} [Fintype ι] (e : Sph n)
    (B : OrthonormalBasis ι ℝ (SpinTangent e)) (i : ι) : poleBasis e B (some i) = B i := by
  simp [poleBasis, poleFamily]

theorem chart_contDiffAt {n : ℕ} (e : Sph n) : ContDiffAt ℝ 2 (spinGraphChart e) 0 := by
  have h : ContDiffAt ℝ 2 (fun z : SpinTangent e => 1 - ‖z‖ ^ 2) 0 :=
    contDiffAt_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := SpinTangent e) (n := 2)).contDiffAt
  exact (h.sqrt (by simp)).smul contDiffAt_const |>.add
    (SpinTangent e).subtypeL.contDiff.contDiffAt

/-- The velocity and acceleration along a unit input ray in the graph chart. -/
theorem chartRay_derivatives {n : ℕ} (e : Sph n) (u : SpinTangent e) (hu : ‖u‖ = 1) :
    let f : ℝ → Amb n := fun t => spinGraphChart e (t • u)
    let f' : ℝ → Amb n := fun t => (-t / Real.sqrt (1 - t ^ 2)) • (e : Amb n) + (u : Amb n)
    (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ HasDerivAt f' (-(e : Amb n)) 0 := by
  have hsq (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_sub 1
  have hroot (t : ℝ) (ht : 0 < 1 - t ^ 2) :
      HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    convert (hsq t).sqrt (ne_of_gt ht) using 1
    ring
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => s • (u : Amb n)) (u : Amb n) t := by
    simpa using (hasDerivAt_id t).smul_const (u : Amb n)
  have heq (t : ℝ) : spinGraphChart e (t • u) =
      Real.sqrt (1 - t ^ 2) • (e : Amb n) + t • (u : Amb n) := by
    simp [spinGraphChart, norm_smul, hu, sq_abs]
  constructor
  · have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - t ^ 2 :=
      (continuous_const.sub (continuous_id.pow 2)).continuousAt
        (Ioi_mem_nhds (show (0 : ℝ) < 1 - 0 ^ 2 by norm_num))
    filter_upwards [hp] with t ht
    change HasDerivAt (fun t => spinGraphChart e (t • u)) _ t
    rw [funext heq]
    exact ((hroot t ht).smul_const (e : Amb n)).add (hline t)
  · have hd := ((hasDerivAt_id (0 : ℝ)).neg.div (hroot 0 (by norm_num))
      (by norm_num : Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ 0)).smul_const (e : Amb n)
    simpa using hd.add_const (u : Amb n)

theorem diagonal_hessian_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiffAt ℝ 2 F 0) (u : E) :
    iteratedFDeriv ℝ 2 F 0 ![u, u] = deriv (deriv (fun t : ℝ => F (t • u))) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL : Tendsto L (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
    rw [← L.map_zero]
    exact L.continuous.continuousAt
  have heq : deriv (fun t : ℝ => F (t • u)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F (L t) u := by
    filter_upwards [hL.eventually (hF.eventually (by norm_num))] with t ht
    have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt
    have hl (s : ℝ) : L s = s • u := rfl
    change deriv (F ∘ L) t = _
    simpa only [hl, one_smul] using
      (hd.comp_hasDerivAt t L.hasDerivAt).deriv
  rw [heq.deriv_eq, iteratedFDeriv_two_apply]
  let J := ContinuousLinearMap.apply ℝ ℝ u
  have hD := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hh := (J.hasFDerivAt.comp (L 0) (by simpa only [map_zero] using hD)).comp_hasDerivAt
    0 L.hasDerivAt
  have hcomp : (⇑J ∘ fderiv ℝ F) ∘ ⇑L = fun t => fderiv ℝ F (L t) u := rfl
  rw [hcomp] at hh
  simpa [L, J] using hh.deriv.symm

end

end SigmaModel.Bg.HarmonicsZonal
