module

public import SigmaModel.Proofs.Step.LowExpansion.VectorTaylor
public import SigmaModel.Proofs.Step.LowExpansion.ScalarRadicals
public import SigmaModel.Proofs.Step.LowExpansion.FiniteRows

/-! The actual parameter path and the formal Taylor coefficients of its affine fields
in LowExpansionParts (L1904–L1926, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical
open scoped Topology

/-- Apply a kernel to a vector-valued parameter path. -/
noncomputable def pathApply {A B : Type} {n : ℕ} (K : A → B → ℝ)
    (f : B → ℝ → Amb n) (a : A) (t : ℝ) : Amb n :=
  ∑' b, K a b • f b t

theorem VectorRealization.kernel_tsum {X X' A B : Type} {n r : ℕ}
    {φ : Leg X X' → Amb n} (K : A → B → ℝ) (hK : FiniteKernelRows K)
    (v : B → ℝ → Amb n) (U : B → FormalVec X X')
    (hv : ∀ b, VectorRealization φ r (v b) (U b)) (a : A) :
    VectorRealization φ r (pathApply K v a) (kerVec K U a) := by
  let S := (hK a).toFinset
  have hz (b : B) (hb : b ∉ S) : K a b = 0 := by
    by_contra h
    exact hb ((Set.Finite.mem_toFinset (hK a)).mpr h)
  have he : pathApply K v a = fun t => ∑ b ∈ S, K a b • v b t := by
    funext t
    exact tsum_eq_sum fun b hb => by simp [hz b hb]
  rw [he]
  exact VectorRealization.kernel K a S U v hz (fun b _ => hv b)

/-- A finite-stencil input, listing the rows and transpose rows used by the physical fields. -/
structure FiniteFieldStencils {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : FormalInput X X') : Prop where
  rows : FiniteKernelRows I.rows
  rows' : FiniteKernelRows I.rows'
  full : FiniteKernelRows I.full
  fullT : FiniteKernelRows (kerT I.full)
  cov : FiniteKernelRows I.ops.cov
  isoM : FiniteKernelRows I.ops.isoM
  isoMT : FiniteKernelRows (kerT I.ops.isoM)
  isoN : FiniteKernelRows I.ops.isoN
  isoNT : FiniteKernelRows (kerT I.ops.isoN)
  avg : FiniteKernelRows I.ops.avg
  prec : FiniteKernelRows I.prec
  precT : FiniteKernelRows (kerT I.prec)

variable {X X' : Type} {n : ℕ}

/-- The output graph chart at the common pole when the noise scale is varied. -/
noncomputable def pathOut (φ : Leg X X' → Amb n) (Y : X') (t : ℝ) : Amb n :=
  Real.sqrt (1 - t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y))) • φ Leg.pole +
    t • φ (Leg.out Y)

theorem pathOut_taylor (φ : Leg X X' → Amb n) (Y : X')
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) :
    VectorRealization φ 7 (pathOut φ Y) (outSpin Y) := by
  have hg := TaylorRealization.parameter (φ := φ) (r := 7)
  obtain ⟨hL, hE⟩ := hasEval_letter (φ := φ) he ht (Leg.out Y) (Leg.out Y)
  have hc := TaylorRealization.constant (r := 7) (letter (Leg.out Y) (Leg.out Y)) hL
  rw [hE] at hc
  have harg := (hg.pow 2).mul hc
  have harg' : TaylorRealization φ 7
      (fun t => t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)))
      (formalG ^ 2 * PowerSeries.C (letter (Leg.out Y) (Leg.out Y))) := harg
  have hs := harg'.sqrt (by
    intro j hj
    rw [iteratedDeriv_mul_const_field]
    interval_cases j <;> simp)
  exact ((VectorRealization.leg (φ := φ) Leg.pole).smul hs).add
    ((VectorRealization.leg (φ := φ) (Leg.out Y)).smul hg)

namespace FormalInput

variable [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')
  (φ : Leg X X' → Amb n)

noncomputable def pathRef (x : X) : ℝ → Amb n := pathOut φ (I.parent x)

noncomputable def pathDual : RowOf X' → ℝ → Amb n := pathApply I.rows' (pathOut φ)

noncomputable def pathCarry : (RowOf X ⊕ X') → ℝ → Amb n :=
  pathApply I.ops.isoM (pathDual I φ)

noncomputable def pathPhysicalAt (q : X → ℝ → Amb n) (d : X' → ℝ → Amb n)
    (h : RowOf X ⊕ X') : ℝ → Amb n :=
  h.elim (pathApply I.rows q) (fun Y => pathOut φ Y - d Y) - pathCarry I φ h

noncomputable def pathOffset : (RowOf X ⊕ X') → ℝ → Amb n :=
  pathPhysicalAt I φ (pathRef I φ) (pathOut φ)

noncomputable def pathMean (x : X) (t : ℝ) : Amb n :=
  -SigmaModel.tang (pathRef I φ x t)
    (pathApply I.ops.cov
      (fun y t => SigmaModel.tang (pathRef I φ y t)
        (pathApply (kerT I.full) (pathOffset I φ) y t)) x t)

noncomputable def pathChart (x : X) (t : ℝ) : Amb n :=
  pathMean I φ x t + t • SigmaModel.tang (pathRef I φ x t) (φ (Leg.noise x))

variable (hS : FiniteFieldStencils I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include he ht in
theorem pathRef_taylor (x : X) :
    VectorRealization φ 7 (pathRef I φ x) (I.ref x) :=
  pathOut_taylor φ (I.parent x) he ht

include hS he ht in
theorem pathDual_taylor (r : RowOf X') :
    VectorRealization φ 7 (pathDual I φ r) (I.dual r) :=
  VectorRealization.kernel_tsum I.rows' hS.rows' _ _ (fun Y => pathOut_taylor φ Y he ht) r

include hS he ht in
theorem pathCarry_taylor (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathCarry I φ h) (I.carry h) :=
  VectorRealization.kernel_tsum I.ops.isoM hS.isoM _ _ (pathDual_taylor I φ hS he ht) h

include hS he ht in
theorem pathPhysicalAt_taylor {q : X → ℝ → Amb n} {Q : X → FormalVec X X'}
    {d : X' → ℝ → Amb n} {D : X' → FormalVec X X'}
    (hq : ∀ x, VectorRealization φ 7 (q x) (Q x))
    (hd : ∀ Y, VectorRealization φ 7 (d Y) (D Y)) (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathPhysicalAt I φ q d h) (I.physicalAt Q D h) := by
  cases h with
  | inl r =>
    exact (VectorRealization.kernel_tsum I.rows hS.rows q Q hq r).sub
      (pathCarry_taylor I φ hS he ht _)
  | inr Y =>
    exact ((pathOut_taylor φ Y he ht).sub (hd Y)).sub (pathCarry_taylor I φ hS he ht _)

include hS he ht in
theorem pathOffset_taylor (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathOffset I φ h) (I.offset h) :=
  pathPhysicalAt_taylor I φ hS he ht (pathRef_taylor I φ he ht)
    (fun Y => pathOut_taylor φ Y he ht) h

include hS he ht in
theorem pathMean_taylor (x : X) :
    VectorRealization φ 7 (pathMean I φ x) (I.mean x) := by
  have h₁ (y : X) :=
    VectorRealization.kernel_tsum (kerT I.full) hS.fullT _ _
      (pathOffset_taylor I φ hS he ht) y
  have h₂ (y : X) := (pathRef_taylor I φ he ht y).tang (h₁ y) he ht
  have h₃ := VectorRealization.kernel_tsum I.ops.cov hS.cov _ _ h₂ x
  have h₄ := (pathRef_taylor I φ he ht x).tang h₃ he ht
  have h := (VectorRealization.zero (φ := φ) (r := 7)).sub h₄
  simp only [zero_sub] at h
  exact h

include hS he ht in
theorem pathChart_taylor (x : X) :
    VectorRealization φ 7 (pathChart I φ x) (I.chart x) :=
  (pathMean_taylor I φ hS he ht x).add
    (((pathRef_taylor I φ he ht x).tang (VectorRealization.leg (φ := φ) (Leg.noise x))
      he ht).smul (TaylorRealization.parameter (φ := φ)))

/-- The physical graph-chart interpolation. -/
noncomputable def pathFineSpin (x : X) (t : ℝ) : Amb n :=
  Real.sqrt (1 - inner ℝ (pathChart I φ x t) (pathChart I φ x t)) • pathRef I φ x t +
    pathChart I φ x t

noncomputable def pathBlockMean : X' → ℝ → Amb n :=
  pathApply I.ops.avg (pathFineSpin I φ)

noncomputable def pathBlockDir (Y : X') (t : ℝ) : Amb n :=
  (Real.sqrt (1 - (1 - inner ℝ (pathBlockMean I φ Y t) (pathBlockMean I φ Y t))))⁻¹ •
    pathBlockMean I φ Y t

include hS he ht in
theorem pathFineSpin_taylor (x : X)
    (hz : ∀ j < 2, iteratedDeriv j
      (fun t => inner ℝ (pathChart I φ x t) (pathChart I φ x t)) 0 = 0) :
    VectorRealization φ 7 (pathFineSpin I φ x) (I.fineSpin x) := by
  have hC := pathChart_taylor I φ hS he ht x
  have hnorm := hC.dot hC he ht
  exact ((pathRef_taylor I φ he ht x).smul (hnorm.sqrt hz)).add hC

include hS he ht in
theorem pathBlockMean_taylor
    (hz : ∀ x j, j < 2 → iteratedDeriv j
      (fun t => inner ℝ (pathChart I φ x t) (pathChart I φ x t)) 0 = 0) (Y : X') :
    VectorRealization φ 7 (pathBlockMean I φ Y) (I.blockMean Y) :=
  VectorRealization.kernel_tsum I.ops.avg hS.avg _ _
    (fun x => pathFineSpin_taylor I φ hS he ht x (hz x)) Y

include hS he ht in
theorem pathBlockDir_taylor
    (hz : ∀ x j, j < 2 → iteratedDeriv j
      (fun t => inner ℝ (pathChart I φ x t) (pathChart I φ x t)) 0 = 0)
    (Y : X') (hm : ∀ j < 2, iteratedDeriv j
      (fun t => 1 - inner ℝ (pathBlockMean I φ Y t) (pathBlockMean I φ Y t)) 0 = 0) :
    VectorRealization φ 7 (pathBlockDir I φ Y) (I.blockDir Y) := by
  have hM := pathBlockMean_taylor I φ hS he ht hz Y
  have harg := (TaylorRealization.one (r := 7) (φ := φ)).sub (hM.dot hM he ht)
  exact hM.smul (harg.invSqrt hm)

end FormalInput

end SigmaModel.LowExpansionAux


