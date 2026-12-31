module

public import SigmaModel.Defs.Euclid.Parameters
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Order independence of smooth partial derivatives, P2:L2610–2614. -/

public section

open Set Filter

namespace SigmaModel.EuclidCumulants

variable {κ : Type} [Fintype κ] [DecidableEq κ] {U : Set (κ → ℝ)}

private theorem coord_smooth {f : (κ → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Bg.coordDeriv k f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem partial_smooth {f : (κ → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (D : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (euclidParamPartial f D) U := by
  induction D with
  | nil => exact hf
  | cons k D ih => exact coord_smooth hU ih k

private theorem coord_comm {f : (κ → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a b : κ) {t : κ → ℝ} (ht : t ∈ U) :
    Bg.coordDeriv a (Bg.coordDeriv b f) t = Bg.coordDeriv b (Bg.coordDeriv a f) t := by
  let L (i : κ) : ((κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have hdiff := (hs.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have hd (i j : κ) : Bg.coordDeriv i (Bg.coordDeriv j f) t =
      fderiv ℝ (fderiv ℝ f) t (Pi.single i 1) (Pi.single j 1) := by
    change fderiv ℝ (L j ∘ fderiv ℝ f) t (Pi.single i 1) = _
    rw [fderiv_comp t (L j).differentiableAt hdiff, (L j).fderiv]
    rfl
  rw [hd, hd]
  exact (hf.contDiffAt (hU.mem_nhds ht)).isSymmSndFDerivAt (by simp) _ _

/-- Permuting occurrences of partial derivatives of a smooth function preserves its value. -/
theorem partial_perm {f : (κ → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {D C : List κ} (hp : D.Perm C) :
    ∀ t ∈ U, euclidParamPartial f D t = euclidParamPartial f C t := by
  induction hp with
  | nil => intros; rfl
  | cons k h ih =>
    intro t ht
    have he : euclidParamPartial f _ =ᶠ[nhds t] euclidParamPartial f _ :=
      Filter.mem_of_superset (hU.mem_nhds ht) (fun u hu => ih u hu)
    simp only [euclidParamPartial, Bg.coordDeriv]
    rw [he.fderiv_eq]
  | swap a b D =>
    intro t ht
    exact coord_comm hU (partial_smooth hU hf D) b a ht
  | trans h₁ h₂ ih₁ ih₂ =>
    intro t ht
    exact (ih₁ t ht).trans (ih₂ t ht)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Pure parameter jets agree with the list recursion on the scalar slice. -/
theorem jet_eq_partial (F : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (D : List κ) (z : EuclidCoords ι d) :
    (fun t => euclidJet F D [] t z) = euclidParamPartial (fun t => F t z) D := by
  induction D with
  | nil => rfl
  | cons k D ih =>
    change Bg.coordDeriv k (fun t => euclidJet F D [] t z) = _
    rw [ih]
    rfl

end SigmaModel.EuclidCumulants
