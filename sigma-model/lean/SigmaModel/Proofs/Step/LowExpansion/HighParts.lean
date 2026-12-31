module

public import SigmaModel.Proofs.Step.LowExpansion.OrdersAlgebra

/-! Order-four parts of the common-pole numerator (L2038 and L2061). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux.FormalInput

open Classical

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

/-- The two radial insertions of the higher determinant term. -/
noncomputable def traceHigh (x : X) (t : ℝ) : ℝ :=
  ∑' z, pathCovRadial I φ x z t * pathCovRadial I φ z x t

/-- The correction with one radial insertion in the precision term. -/
noncomputable def tangentHigh (U : X → ℝ → Amb n) (x : X) (t : ℝ) : ℝ :=
  ∑' w, I.prec x w • (inner ℝ (pathRef I φ w t) (U x t) *
    ∑' z, pathCovRadial I φ w z t *
      ∑' y, I.ops.cov z y • pathMixed I φ U y t)

/-- The old terms of order four. -/
noncomputable def oldHigh (Y : X') (t : ℝ) : ℝ :=
  ∑ p ∈ polyOrders.filter (·.1 = 2), t ^ (2+2*p.1-2*p.2) *
    ∑' o, I.siteWeight Y o • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      I.poly p.1 p.2 r • pathPoly I φ o r t

noncomputable def highNumerator (Y : X') (t : ℝ) : ℝ :=
  -(1/4 : ℝ) * t^2 * (∑' x, I.siteWeight Y x • traceHigh I φ x t) -
    oldHigh I φ Y t + (1/2 : ℝ) *
      (∑' x, I.siteWeight Y x •
        (tangentHigh I φ (pathChart I φ) x t - tangentHigh I φ (pathMean I φ) x t))

variable (hS : FiniteFieldStencils I) (hM : FieldMass I) (hO : OriginStencils I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS he ht in
theorem covRadial_vanish (x y : X) : Vanishing 2 (pathCovRadial I φ x y) :=
  ⟨(covRadial_taylor I φ hS he ht x y).smooth,
    fun k _ hk => covRadial_deriv_zero I φ hS he ht x y k hk⟩

include hS he ht in
theorem traceHigh_vanish (x : X) : Vanishing 4 (traceHigh I φ x) := by
  obtain ⟨S,hS'⟩ := covRadial_support I φ hS x
  exact Vanishing.tsum S _ (fun z _ =>
    (covRadial_vanish I φ hS he ht x z).mul (covRadial_vanish I φ hS he ht z x))
    (fun z hz => by funext t; simp [(hS' z hz).1])

include hS he ht in
theorem tangentHigh_vanish (U : X → ℝ → Amb n) (F : X → FormalVec X X')
    (hU : ∀ x, VectorRealization φ 7 (U x) (F x)) (hz : ∀ x, U x 0 = 0)
    (hT : ∀ x, inner ℝ (φ Leg.pole) (deriv (U x) 0) = 0) (x : X) :
    Vanishing 6 (tangentHigh I φ U x) := by
  have hm (y : X) : Vanishing 2 (pathMixed I φ U y) :=
    ⟨(mixed_taylor I φ hS he ht hU y).smooth,
      fun k _ hk => mixed_deriv_zero I φ hS he ht U F hU hz hT y k hk⟩
  have hcov (z : X) := Vanishing.kernel (I.ops.cov z) (hS.cov z) _ hm
  have hr (w : X) : Vanishing 4 (fun t => ∑' z, pathCovRadial I φ w z t *
      ∑' y, I.ops.cov z y • pathMixed I φ U y t) := by
    obtain ⟨S,hS'⟩ := covRadial_support I φ hS w
    exact Vanishing.tsum S _ (fun z _ => (covRadial_vanish I φ hS he ht w z).mul (hcov z))
      (fun z hz => by funext t; simp [(hS' z hz).1])
  have hpre (w : X) : Vanishing 2 (fun t => inner ℝ (pathRef I φ w t) (U x t)) :=
    ⟨((pathRef_taylor I φ he ht w).dot (hU x) he ht).smooth,
      fun k _ hk => aligned_inner_zero I φ he ht U (fun y => (hU y).contDiffAt) hz hT x w k hk⟩
  exact Vanishing.kernel (I.prec x) (hS.prec x) _ (fun w => (hpre w).mul (hr w))

include hS hM he in
private theorem relative_zero (o : X) (r : Site 0 0) : pathRelative I φ o r 0 = 0 := by
  unfold pathRelative
  rw [pathFineSpin_zero I φ hS hM, pathFineSpin_zero I φ hS hM]
  rw [tang,he,one_smul,sub_self]

include hS hM he ht in
private theorem relative_dot_vanish (o : X) (r s : Site 0 0) :
    Vanishing 2 (fun t => inner ℝ (pathRelative I φ o r t) (pathRelative I φ o s t)) := by
  have hr := relative_taylor I φ hS hM he ht o r
  have hs := relative_taylor I φ hS hM he ht o s
  refine ⟨(hr.dot hs he ht).smooth, fun k _ hk => ?_⟩
  interval_cases k
  · simp only [iteratedDeriv_zero,relative_zero I φ hS hM he,inner_zero_left]
  · rw [iteratedDeriv_one, deriv_inner_apply ℝ
      (hr.contDiffAt.differentiableAt (by norm_num)) (hs.contDiffAt.differentiableAt (by norm_num))]
    simp [relative_zero I φ hS hM he]

include hS hM he ht in
theorem poly_vanish (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Vanishing (2*h) (pathPoly I φ o r) := by
  have hprod (γ : Bool × Bool × Bool) : Vanishing (2*h) (fun t =>
      ∏ i, inner ℝ (pathRelative I φ o (sqMap γ (r i).1) t)
        (pathRelative I φ o (sqMap γ (r i).2) t)) := by
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.mul_comm] using
      Vanishing.prod Finset.univ _ (fun i _ =>
        relative_dot_vanish I φ hS hM he ht o (sqMap γ (r i).1) (sqMap γ (r i).2))
  have hsum := (Vanishing.sum I.sym _ (fun γ _ => hprod γ)).const_mul ((I.sym.card : ℝ)⁻¹)
  unfold pathPoly
  apply hsum.sub
  by_cases hh : h = 1
  · subst h
    simp only [ite_true,smul_eq_mul]
    have hsq : Vanishing 2 (pathSquare I φ o) :=
      (Vanishing.sum Finset.univ _ (fun i _ =>
        (relative_dot_vanish I φ hS hM he ht o (step 0 0 i) (step 0 0 i)).add
          (relative_dot_vanish I φ hS hM he ht o (-step 0 0 i) (-step 0 0 i)))).const_mul (1/4)
    exact hsq.const_mul _
  · simp only [hh,ite_false]
    exact Vanishing.zero_fun _

include hS hM hO he ht in
theorem oldHigh_vanish (Y : X') : Vanishing 6 (oldHigh I φ Y) := by
  apply Vanishing.sum
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).1
  have h := Vanishing.kernel (I.siteWeight Y) (hO.sites Y) _
    (fun o => Vanishing.kernel (I.poly p.1 p.2) (hO.templates p hp') _
      (poly_vanish I φ hS hM he ht o))
  have hn : 6 ≤ (2+2*p.1-2*p.2)+2*p.2 := by
    rw [(Finset.mem_filter.mp hp).2]
    omega
  exact ((Vanishing.power _).mul h).mono hn

include hS hM hO he ht in
theorem highNumerator_vanish (Y : X') :
    Vanishing 6 (highNumerator I φ Y) := by
  have htrace := (Vanishing.power 2).mul
    (Vanishing.kernel (I.siteWeight Y) (hO.sites Y) _ (traceHigh_vanish I φ hS he ht))
  have hchart := tangentHigh_vanish I φ hS he ht _ _ (pathChart_taylor I φ hS he ht)
    (pathChart_zero I φ hS hM) (pathChart_deriv_tangent I φ hS hM he ht)
  have hmean := tangentHigh_vanish I φ hS he ht _ _ (pathMean_taylor I φ hS he ht)
    (pathMean_zero I φ hS hM) (pathMean_deriv_tangent I φ hS hM he ht)
  have htang := (Vanishing.kernel (I.siteWeight Y) (hO.sites Y) _
    (fun x => (hchart x).sub (hmean x))).const_mul (1/2)
  have h := ((htrace.const_mul (-1/4)).sub (oldHigh_vanish I φ hS hM hO he ht Y)).add htang
  convert h using 1
  funext t
  simp only [highNumerator]
  ring

end SigmaModel.LowExpansionAux.FormalInput
