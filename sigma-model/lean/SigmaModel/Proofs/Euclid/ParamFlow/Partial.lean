module

public import SigmaModel.Statements.Euclid.Response
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Coordinate calculus with values in a Banach space of paths.
For the differentiated drift of P2:L2627–2633. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter
open scoped Topology

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (κ → ℝ)}

/-- Repeated coordinate derivatives with values in a normed space. -/
def pathPartial (f : (κ → ℝ) → E) : List κ → (κ → ℝ) → E
  | [] => f
  | k :: J => fun q => fderiv ℝ (pathPartial f J) q (Pi.single k 1)

theorem pathPartial_real (f : (κ → ℝ) → ℝ) (J : List κ) :
    pathPartial f J = euclidParamPartial f J := by
  induction J with
  | nil => rfl
  | cons k J ih =>
      simp only [pathPartial,euclidParamPartial,ih]
      rfl

theorem pathPartial_smooth (hU : IsOpen U) {f : (κ → ℝ) → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (J : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pathPartial f J) U := by
  induction J with
  | nil => exact hf
  | cons _ _ ih =>
      exact (ih.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

omit [Fintype κ] in
theorem pathPartial_congr {f g : (κ → ℝ) → E} {p : κ → ℝ}
    (h : f =ᶠ[𝓝 p] g) (J : List κ) :
    pathPartial f J =ᶠ[𝓝 p] pathPartial g J := by
  induction J with
  | nil => exact h
  | cons _ _ ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with q hq
      simp only [pathPartial,hq]

theorem pathPartial_clm (hU : IsOpen U) {f : (κ → ℝ) → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (A : E →L[ℝ] F) (J : List κ) {p : κ → ℝ}
    (hp : p ∈ U) :
    pathPartial (A ∘ f) J p = A (pathPartial f J p) := by
  induction J generalizing p with
  | nil => rfl
  | cons k J ih =>
      have heq : pathPartial (A ∘ f) J =ᶠ[𝓝 p] A ∘ pathPartial f J := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih hq
      have hd := ((pathPartial_smooth hU hf J).contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by simp)
      simp only [pathPartial]
      rw [heq.fderiv_eq, (A.hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
      rfl

theorem pathPartial_sub (hU : IsOpen U) {f g : (κ → ℝ) → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (J : List κ) {p : κ → ℝ} (hp : p ∈ U) :
    pathPartial (fun q => f q - g q) J p = pathPartial f J p - pathPartial g J p := by
  induction J generalizing p with
  | nil => rfl
  | cons k J ih =>
      have heq : pathPartial (fun q => f q - g q) J =ᶠ[𝓝 p]
          pathPartial f J - pathPartial g J := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih hq
      have hfd := ((pathPartial_smooth hU hf J).contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by simp)
      have hgd := ((pathPartial_smooth hU hg J).contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by simp)
      simp only [pathPartial]
      rw [heq.fderiv_eq,fderiv_sub hfd hgd]
      rfl

omit [Fintype κ] in
theorem pathPartial_const (e : E) (J : List κ) (hJ : J ≠ []) :
    pathPartial (fun _ => e) J = 0 := by
  induction J with
  | nil => contradiction
  | cons k J ih =>
      by_cases h : J = []
      · subst J
        funext p
        simp [pathPartial]
      · funext p
        simp [pathPartial,ih h]

end

end SigmaModel.EuclidParamFlowTools
