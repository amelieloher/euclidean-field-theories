module

public import SigmaModel.Proofs.Step.LowExpansion.FieldTerms
public import SigmaModel.Proofs.Step.LowExpansion.LogTaylor

/-! The area, determinant and tangent correction through degree seven (L1916–L1920, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical

namespace TaylorRealization

variable {X X' : Type} {n r : ℕ} {φ : Leg X X' → Amb n}

theorem finiteTsum {ι : Type} (f : ι → ℝ → ℝ) (F : ι → Formal X X')
    (S : Finset ι) (hf : ∀ i ∈ S, TaylorRealization φ r (f i) (F i))
    (hz : ∀ i ∉ S, f i = 0 ∧ F i = 0) :
    TaylorRealization φ r (fun t => ∑' i, f i t) (formalSum F) := by
  have h := finiteSum S f F hf (fun i hi => (hz i hi).2)
  have he : (fun t => ∑' i, f i t) = ∑ i ∈ S, f i := by
    funext t
    rw [Finset.sum_apply]
    exact tsum_eq_sum fun i hi => by rw [(hz i hi).1]; rfl
  rwa [he]

theorem kernel_tsum {ι : Type} (a : ι → ℝ) (ha : {i | a i ≠ 0}.Finite)
    (f : ι → ℝ → ℝ) (F : ι → Formal X X') (hf : ∀ i, TaylorRealization φ r (f i) (F i)) :
    TaylorRealization φ r (fun t => ∑' i, a i • f i t) (formalSum fun i => a i • F i) := by
  apply finiteTsum _ _ ha.toFinset (fun i _ => (hf i).smul (a i))
  intro i hi
  have hh : a i = 0 := by
    by_contra h
    exact hi ((Set.Finite.mem_toFinset ha).mpr h)
  simp [hh]; rfl

theorem halfLog {f : ℝ → ℝ} {F : Formal X X'} (hf : TaylorRealization φ 7 f F)
    (hz : ∀ j < 2, iteratedDeriv j f 0 = 0) :
    TaylorRealization φ 7 (fun t => LowExpansionAux.halfLog (f t)) (formalHalfLog F) := by
  obtain ⟨R, hR, he⟩ := halfLog_cubic_remainder
  have hP : TaylorRealization φ 7 (halfLogPoly ∘ f) (formalHalfLog F) := by
    have h := ((hf.smul (1 / 2)).add ((hf.pow 2).smul (1 / 4))).add ((hf.pow 3).smul (1 / 6))
    convert h using 1
    · funext t
      simp [halfLogPoly, Pi.add_apply, Pi.pow_apply, smul_eq_mul]
      ring
    · rfl
  exact hf.compose_remainder hz halfLogPoly R _ hP hR _
    (fun t _ => he t)

end TaylorRealization

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

noncomputable def pathRadial (x y : X) (t : ℝ) : ℝ :=
  (-I.prec x y / 2) • inner ℝ (pathRef I φ x t - pathRef I φ y t)
    (pathRef I φ x t - pathRef I φ y t)

noncomputable def pathCovRadial (x y : X) (t : ℝ) : ℝ :=
  ∑' z, I.ops.cov x z • pathRadial I φ z y t

noncomputable def pathMixed (U : X → ℝ → Amb n) (w : X) (t : ℝ) : ℝ :=
  ∑' x, I.prec x w • inner ℝ (pathRef I φ w t) (U x t)

noncomputable def pathTangent (U : X → ℝ → Amb n) (x : X) (t : ℝ) : ℝ :=
  ∑' w, (I.prec x w • inner ℝ (pathRef I φ w t) (U x t)) *
    ∑' z, (I.ops.cov w z • pathMixed I φ U z t -
      ∑' w', pathCovRadial I φ w w' t * (I.ops.cov w' z • pathMixed I φ U z t))

noncomputable def pathTrace (x : X) (t : ℝ) : ℝ :=
  pathCovRadial I φ x x t -
    (1 / 2 : ℝ) • ∑' z, pathCovRadial I φ x z t * pathCovRadial I φ z x t

noncomputable def pathArea (x : X) (t : ℝ) : ℝ :=
  halfLog (inner ℝ (pathChart I φ x t) (pathChart I φ x t))

variable (hS : FiniteFieldStencils I) (hM : FieldMass I)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include he ht in
theorem radial_taylor (x y : X) :
    TaylorRealization φ 7 (pathRadial I φ x y) (I.radial x y) := by
  let h := (pathRef_taylor I φ he ht x).sub (pathRef_taylor I φ he ht y)
  exact (h.dot h he ht).smul (-I.prec x y / 2)

include hS he ht in
theorem covRadial_taylor (x y : X) :
    TaylorRealization φ 7 (pathCovRadial I φ x y) (I.covRadial x y) :=
  TaylorRealization.kernel_tsum (I.ops.cov x) (hS.cov x) _ _
    (fun z => radial_taylor I φ he ht z y)

theorem radial_zero {x y : X} (h : I.prec x y = 0) :
    pathRadial I φ x y = 0 ∧ I.radial x y = 0 := by
  constructor
  · funext t
    simp [pathRadial, h]
  · simp [SigmaModel.FormalInput.radial, h]

theorem covRadial_zero {x y : X} (hz : ∀ z, I.ops.cov x z = 0 ∨ I.prec z y = 0) :
    pathCovRadial I φ x y = 0 ∧ I.covRadial x y = 0 := by
  have hg (z : X) : I.ops.cov x z • pathRadial I φ z y = 0 := by
    rcases hz z with h | h
    · simp [h]
    · simp [(radial_zero I φ h).1]
  have hf (z : X) : I.ops.cov x z • I.radial z y = 0 := by
    rcases hz z with h | h
    · simp [h]
    · simp [(radial_zero I φ h).2]
  constructor
  · funext t
    unfold pathCovRadial
    exact (tsum_congr fun z => congrFun (hg z) t).trans tsum_zero
  · unfold SigmaModel.FormalInput.covRadial
    rw [formalSum_eq_finset _ ∅ (fun z _ => hf z), Finset.sum_empty]

include hS in
/-- All nonzero summands in a covariance-radial row lie in the union of the
precision supports of the covariance row. -/
theorem covRadial_support (x : X) :
    ∃ S : Finset X, ∀ y ∉ S, pathCovRadial I φ x y = 0 ∧ I.covRadial x y = 0 := by
  let S := (hS.cov x).toFinset.biUnion fun z => (hS.prec z).toFinset
  refine ⟨S, fun y hy => ?_⟩
  have hz (z : X) : I.ops.cov x z = 0 ∨ I.prec z y = 0 := by
    by_cases h : I.ops.cov x z = 0
    · exact Or.inl h
    · right
      by_contra he'
      exact hy (Finset.mem_biUnion.mpr
        ⟨z, (Set.Finite.mem_toFinset (hS.cov x)).mpr h,
          (Set.Finite.mem_toFinset (hS.prec z)).mpr he'⟩)
  exact covRadial_zero I φ hz

include hS he ht in
theorem trace_taylor (x : X) :
    TaylorRealization φ 7 (pathTrace I φ x)
      (I.covRadial x x - (1 / 2 : ℝ) • formalSum fun z => I.covRadial x z * I.covRadial z x) := by
  obtain ⟨S, hS'⟩ := covRadial_support I φ hS x
  have h := TaylorRealization.finiteTsum
    (fun z t => pathCovRadial I φ x z t * pathCovRadial I φ z x t)
    (fun z => I.covRadial x z * I.covRadial z x) S
    (fun z _ => (covRadial_taylor I φ hS he ht x z).mul
      (covRadial_taylor I φ hS he ht z x))
    (fun z hz => by obtain ⟨h₁, h₂⟩ := hS' z hz; simp [h₁, h₂]; rfl)
  exact (covRadial_taylor I φ hS he ht x x).sub (h.smul (1 / 2))

include hS he ht in
theorem mixed_taylor {U : X → ℝ → Amb n} {F : X → FormalVec X X'}
    (hU : ∀ x, VectorRealization φ 7 (U x) (F x)) (w : X) :
    TaylorRealization φ 7 (pathMixed I φ U w) (I.mixed F w) :=
  TaylorRealization.kernel_tsum (fun x => I.prec x w) (hS.precT w) _ _
    (fun x => (pathRef_taylor I φ he ht w).dot (hU x) he ht)

include hS hM he ht in
theorem area_taylor (x : X) :
    TaylorRealization φ 7 (pathArea I φ x)
      (formalHalfLog (formalDot (I.chart x) (I.chart x))) := by
  have h := pathChart_taylor I φ hS he ht x
  exact (h.dot h he ht).halfLog (chart_norm_orders I φ hS hM he ht x)

end FormalInput

end SigmaModel.LowExpansionAux


