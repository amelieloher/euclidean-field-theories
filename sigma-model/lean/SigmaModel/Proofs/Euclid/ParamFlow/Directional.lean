module

public import SigmaModel.Proofs.Euclid.ParamFlow.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Iterated directional derivatives, including permutation of occurrence labels
on open smooth charts, for P2:L2627–2633. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter
open scoped Topology

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}

def dirPartial (f : E → F) : List E → E → F
  | [] => f
  | v :: J => fun q => fderiv ℝ (dirPartial f J) q v

theorem dirPartial_smooth (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (J : List E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dirPartial f J) U := by
  induction J with
  | nil => exact hf
  | cons _ _ ih =>
      exact (ih.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

theorem dirPartial_congr {f g : E → F} {p : E}
    (h : f =ᶠ[𝓝 p] g) (J : List E) :
    dirPartial f J =ᶠ[𝓝 p] dirPartial g J := by
  induction J with
  | nil => exact h
  | cons _ _ ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with q hq
      simp only [dirPartial,hq]

/-- Two directional derivatives commute at a smooth point. -/
theorem dirPartial_swap {f : E → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (v w : E) {p : E} (hp : p ∈ U) :
    dirPartial f [v,w] p = dirPartial f [w,v] p := by
  have h := hf.contDiffAt (hU.mem_nhds hp)
  have hd := (h.fderiv_right_succ (n := (⊤ : ℕ∞))).differentiableAt (by simp)
  have heq (a b : E) : dirPartial f [a,b] p = fderiv ℝ (fderiv ℝ f) p a b := by
    change fderiv ℝ (fun x => fderiv ℝ f x b) p a = _
    have hh := (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp p hd.hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] F => L a) hh.fderiv
  rw [heq,heq]
  exact (h.isSymmSndFDerivAt (by simp)).eq v w

theorem dirPartial_perm (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {J J' : List E} (hJ : J.Perm J')
    {p : E} (hp : p ∈ U) : dirPartial f J p = dirPartial f J' p := by
  induction hJ generalizing p with
  | nil => rfl
  | @cons a l₁ l₂ h ih =>
      have heq : dirPartial f l₁ =ᶠ[𝓝 p] dirPartial f l₂ := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih hq
      simp only [dirPartial]
      rw [heq.fderiv_eq]
  | swap a b J =>
      exact dirPartial_swap hU (dirPartial_smooth hU hf J) b a hp
  | trans _ _ ih ih' => exact (ih hp).trans (ih' hp)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem pathPartial_eq_dirPartial (f : (κ → ℝ) → F) (J : List κ) :
    pathPartial f J = dirPartial f (J.map (fun k => Pi.single k 1)) := by
  induction J with
  | nil => rfl
  | cons k J ih => simp only [pathPartial,dirPartial,List.map_cons,ih]

theorem pathPartial_perm {V : Set (κ → ℝ)} (hV : IsOpen V) {f : (κ → ℝ) → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) {J J' : List κ} (hJ : J.Perm J')
    {p : κ → ℝ} (hp : p ∈ V) : pathPartial f J p = pathPartial f J' p := by
  rw [pathPartial_eq_dirPartial,pathPartial_eq_dirPartial]
  exact dirPartial_perm hV hf (hJ.map _) hp

end

end SigmaModel.EuclidParamFlowTools
