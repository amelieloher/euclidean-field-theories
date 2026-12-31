module

public import SigmaModel.Proofs.Euclid.Recursion.Calculus
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Mixed
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Coordinate words and symmetric Fréchet derivatives
P2:L2625–2633. This connects the scalar jets to the ordinary Faà di Bruno
formula on the product of parameter and field coordinates.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.EuclidRecursion

noncomputable section

open Bg.RotationWords

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise version of `directionWord_ofFn` on a smooth neighbourhood. -/
theorem directionWord_ofFn_at (n : ℕ) (v : Fin n → V) (F : V → E) (x : V)
    (hF : ContDiffAt ℝ (n : ℕ) F x) :
    directionWord (List.ofFn v) F x = iteratedFDeriv ℝ n F x v := by
  induction n generalizing x with
  | zero => simp [directionWord, List.ofFn_zero, iteratedFDeriv_zero_apply]
  | succ n ih =>
    have he : directionWord (List.ofFn (Fin.tail v)) F =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ n F y (Fin.tail v) := by
      filter_upwards [hF.eventually (by simp)] with y hy
      exact ih _ y (hy.of_le (by simp))
    rw [List.ofFn_succ, directionWord]
    change fderiv ℝ (directionWord (List.ofFn (Fin.tail v)) F) x (v 0) = _
    rw [he.fderiv_eq]
    exact (hF.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n :
      (n : WithTop ℕ∞) < (n+1 : ℕ))).iteratedFDeriv_succ_apply_left'.symm

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {d : ℕ}

@[expose] def jetDirection : κ ⊕ EuclidCoord ι d → (κ → ℝ) × EuclidCoords ι d
  | .inl k => (Pi.single k 1, 0)
  | .inr c => (0, Pi.single c 1)

theorem partial_word (F : (κ → ℝ) → ℝ) (J : List κ) :
    euclidParamPartial F J = directionWord (J.map fun k => Pi.single k 1) F := by
  induction J with
  | nil => rfl
  | cons k J ih =>
    simp only [euclidParamPartial, List.map_cons, directionWord, ih]
    rfl

theorem mixed_word {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hU : IsOpen U) (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ Set.univ))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    Set.EqOn (Function.uncurry (euclidMixed W J))
      (directionWord (J.map jetDirection) (Function.uncurry W)) (U ×ˢ Set.univ) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro p hp
    have hopen : IsOpen (U ×ˢ (Set.univ : Set (EuclidCoords ι d))) :=
      hU.prod isOpen_univ
    have he : Function.uncurry (euclidMixed W J) =ᶠ[𝓝 p]
        directionWord (J.map jetDirection) (Function.uncurry W) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact ih hq
    have hd := ((mixed_smooth hU hW J).contDiffAt
      (hopen.mem_nhds hp)).differentiableAt (by simp)
    cases j with
    | inl k =>
      have hd' : HasFDerivAt (Function.uncurry (euclidMixed W J))
          (fderiv ℝ (Function.uncurry (euclidMixed W J)) p) (p.1,p.2) :=
        hd.hasFDerivAt
      have h := hd'.comp p.1
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
      change fderiv ℝ (Function.uncurry (euclidMixed W J) ∘ fun x => (id x,p.2))
        p.1 (Pi.single k 1) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        List.map_cons, directionWord, jetDirection, he.fderiv_eq]
    | inr c =>
      have hd' : HasFDerivAt (Function.uncurry (euclidMixed W J))
          (fderiv ℝ (Function.uncurry (euclidMixed W J)) p) (p.1,p.2) :=
        hd.hasFDerivAt
      have h := hd'.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      change fderiv ℝ (Function.uncurry (euclidMixed W J) ∘ Prod.mk p.1)
        p.2 (Pi.single c 1) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        List.map_cons, directionWord, jetDirection, he.fderiv_eq]

theorem mixed_perm {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hW : EuclidParamTest U W) {θ : κ → ℝ} (hθ : θ ∈ U) (z : EuclidCoords ι d)
    {J J' : List (κ ⊕ EuclidCoord ι d)} (h : J.Perm J') :
    euclidMixed W J θ z = euclidMixed W J' θ z := by
  have hpt : (θ,z) ∈ U ×ˢ (Set.univ : Set (EuclidCoords ι d)) := ⟨hθ, Set.mem_univ z⟩
  have hs := hW.2.1.contDiffAt ((hW.1.prod isOpen_univ).mem_nhds hpt)
  exact (mixed_word hW.1 hW.2.1 J hpt).trans
    (((directionWord_perm _ (h.map jetDirection) _ (hs.of_le (by simp))).eq_of_nhds).trans
      (mixed_word hW.1 hW.2.1 J' hpt).symm)

theorem partial_perm {F : (κ → ℝ) → ℝ} {θ : κ → ℝ}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F θ) {J J' : List κ} (h : J.Perm J') :
    euclidParamPartial F J θ = euclidParamPartial F J' θ := by
  rw [partial_word, partial_word]
  exact (directionWord_perm _ (h.map fun k => Pi.single k 1) _
    (hF.of_le (by simp))).eq_of_nhds

end

end SigmaModel.EuclidRecursion

