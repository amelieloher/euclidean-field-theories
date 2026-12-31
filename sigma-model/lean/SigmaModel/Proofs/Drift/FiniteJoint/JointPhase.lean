module

public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
public import SigmaModel.Proofs.Drift.FiniteJoint.Area
public import SigmaModel.Proofs.Drift.FiniteJoint.Homogeneity
public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
public import SigmaModel.Proofs.Drift.MeanDirection.Coordinates
public import SigmaModel.Proofs.Drift.TorusIntegrals.ScaledLaplace
import SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import all SigmaModel.Proofs.Drift.FiniteJoint.ObservationJets
import SigmaModel.Proofs.Drift.FiniteJoint.Action

/-! # Smooth joint phase for DriftFiniteJointLaplace, L2217–2218 -/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftTorus DriftMeanCoordinates
open scoped Matrix

noncomputable section

abbrev JointField (X Y : Type) (o : Y) (d : ℕ) :=
  PinnedField (Sum.inr o : X ⊕ Y) (pole d)

@[expose] def fineTangent {X Y : Type} [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) : X → Amb d :=
  fun x => (tangentEquiv d).symm (extendTangent (Sum.inr o) (pole d) z (.inl x))

@[expose] def coarseTangent {X Y : Type} [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) : Y → Amb d :=
  fun y => (tangentEquiv d).symm (extendTangent (Sum.inr o) (pole d) z (.inr y))

theorem fineTangent_smul {X Y : Type} [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) (r : ℝ) :
    fineTangent (r • z) = r • fineTangent z := by
  funext x
  simp [fineTangent, extendTangent_smul]

theorem coarseTangent_smul {X Y : Type} [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) (r : ℝ) :
    coarseTangent (r • z) = r • coarseTangent z := by
  funext y
  simp [coarseTangent, extendTangent_smul]

@[expose] def physicalPhase {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X]
    {d : ℕ} (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (Q : Matrix Y X ℝ)
    (z : (((X → Amb d) × (Y → Amb d)) × ℝ) × ℝ) : ℝ :=
  -scaledEnergy P κ a z.1.1.1 z.1.2 z.2 - scaledObservation Q z.1.1.1 z.1.1.2 z.2 +
    z.1.2 * (scaledArea z.1.1.1 z.2 + scaledArea z.1.1.2 z.2)

@[expose] def phaseInput {X Y : Type} [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : (JointField X Y o d × ℝ) × ℝ) :
    (((X → Amb d) × (Y → Amb d)) × ℝ) × ℝ :=
  (((fineTangent z.1.1, coarseTangent z.1.1),z.1.2),z.2)

@[expose] def jointPhase {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    [AddCommGroup X] (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (Q : Matrix Y X ℝ)
    {o : Y} {d : ℕ} : (JointField X Y o d × ℝ) × ℝ → ℝ :=
  physicalPhase (d := d) P κ a Q ∘ phaseInput

private theorem fineTangent_smooth {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fineTangent (X := X) (Y := Y) (o := o) (d := d)) := by
  apply contDiff_pi.mpr
  intro x
  exact (tangentEquiv d).symm.toContinuousLinearEquiv.contDiff.comp
    (extendTangent_smooth (Sum.inr o) (pole d) (.inl x))

private theorem coarseTangent_smooth {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (coarseTangent (X := X) (Y := Y) (o := o) (d := d)) := by
  apply contDiff_pi.mpr
  intro y
  exact (tangentEquiv d).symm.toContinuousLinearEquiv.contDiff.comp
    (extendTangent_smooth (Sum.inr o) (pole d) (.inr y))

private theorem physical_phase_smooth {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] {d : ℕ} (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (Q : Matrix Y X ℝ) :
    ContDiff ℝ 3 (physicalPhase (d := d) P κ a Q) := by
  unfold physicalPhase
  let E := (((X → Amb d) × (Y → Amb d)) × ℝ) × ℝ
  let gE (z : E) : ((X → Amb d) × ℝ) × ℝ := ((z.1.1.1,z.1.2),z.2)
  let gO (z : E) : ((X → Amb d) × (Y → Amb d)) × ℝ := (z.1.1,z.2)
  let gAu (z : E) : (X → Amb d) × ℝ := (z.1.1.1,z.2)
  let gAv (z : E) : (Y → Amb d) × ℝ := (z.1.1.2,z.2)
  have hgE : ContDiff ℝ 3 gE := by unfold gE; fun_prop
  have hgO : ContDiff ℝ 3 gO := by unfold gO; fun_prop
  have hgAu : ContDiff ℝ 3 gAu := by unfold gAu; fun_prop
  have hgAv : ContDiff ℝ 3 gAv := by unfold gAv; fun_prop
  have hE := (scaledEnergy_smooth P κ a (d := d) (k := 3)).comp hgE
  have hO := (scaledObservation_smooth Q (d := d) (k := 3)).comp hgO
  have hAu := (scaledArea_smooth (X := X) (d := d) (k := 3)).comp hgAu
  have hAv := (scaledArea_smooth (X := Y) (d := d) (k := 3)).comp hgAv

  exact (hE.neg.sub hO).add (contDiff_fst.snd.mul (hAu.add hAv))

private theorem phaseInput_smooth {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ} :
    ContDiff ℝ 3 (phaseInput (X := X) (Y := Y) (o := o) (d := d)) := by
  let E := (JointField X Y o d × ℝ) × ℝ
  have hu : ContDiff ℝ 3 (fun z : E => fineTangent z.1.1) :=
    (fineTangent_smooth (X := X) (Y := Y) (o := o) (d := d)).comp contDiff_fst.fst
  have hv : ContDiff ℝ 3 (fun z : E => coarseTangent z.1.1) :=
    (coarseTangent_smooth (X := X) (Y := Y) (o := o) (d := d)).comp contDiff_fst.fst
  unfold phaseInput
  exact ((hu.prodMk hv).prodMk contDiff_fst.snd).prodMk contDiff_snd

theorem jointPhase_smooth {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    [AddCommGroup X] (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (Q : Matrix Y X ℝ)
    {o : Y} {d : ℕ} :
    ContDiff ℝ 3 (jointPhase (o := o) (d := d) P κ a Q) :=
  (physical_phase_smooth P κ a Q (d := d)).comp
    (phaseInput_smooth (X := X) (Y := Y) (o := o) (d := d))

theorem joint_scaledExponent {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    [AddCommGroup X] (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (Q : Matrix Y X ℝ)
    {o : Y} {d : ℕ} (z : JointField X Y o d) (t : ℝ) :
    scaledExponent (jointPhase P κ a Q) t z =
      -scaledEnergy P κ a (fineTangent z) 1 t -
        scaledObservation Q (fineTangent z) (coarseTangent z) t +
        scaledArea (fineTangent z) t + scaledArea (coarseTangent z) t := by
  let L := laplaceScale z
  have hL : L ≠ 0 := (laplaceScale_pos z).ne'
  have h₁ : (L ^ 2)⁻¹ * (t * L ^ 2) = t := by field_simp
  have h₂ : L⁻¹ ^ 2 * (t * L ^ 2) = t := by field_simp
  have h₃ : L ^ 2 * L⁻¹ ^ 2 = 1 := by field_simp
  have h₄ : L ^ 2 * (L ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hL)
  change L ^ 2 * (-scaledEnergy P κ a (fineTangent (L⁻¹ • z)) (L ^ 2)⁻¹ (t * L ^ 2) -
    scaledObservation Q (fineTangent (L⁻¹ • z)) (coarseTangent (L⁻¹ • z)) (t * L ^ 2) +
    (L ^ 2)⁻¹ * (scaledArea (fineTangent (L⁻¹ • z)) (t * L ^ 2) +
      scaledArea (coarseTangent (L⁻¹ • z)) (t * L ^ 2))) = _
  rw [fineTangent_smul, coarseTangent_smul, ← radialEnergy_eq_scaled, h₁, radialEnergy_smul,
    h₂, scaledObservation_smul, h₂, scaledArea_smul, scaledArea_smul, h₂]
  have hr : radialEnergy P κ a (fineTangent z) t t = scaledEnergy P κ a (fineTangent z) 1 t := by
    simpa only [one_mul] using radialEnergy_eq_scaled P κ a (fineTangent z) 1 t
  rw [hr]
  simp only [mul_add, mul_sub, mul_neg, ← mul_assoc, h₃, h₄, one_mul]
  ring

theorem jointPhase_zero {s : ℕ} [NeZero s] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (a : PolyCoef)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    {o : Y} {d : ℕ} (z : JointField (Site s s) Y o d) :
    -scaledExponent (jointPhase (Periods.square s s) κ a Q) 0 z =
      driftFiniteQuadratic (kinetic s κ) (fineTangent z) +
        (∑ y, ‖coarseTangent z y - ∑ x, Q y x • fineTangent z x‖ ^ 2) / 2 := by
  rw [joint_scaledExponent]
  rw [← radialEnergy_eq_scaled, one_mul, radialEnergy_origin hκ a, scaledObservation_origin Q hQ,
    (scaledArea_coeff (fineTangent z)).1, (scaledArea_coeff (coarseTangent z)).1]
  ring

private theorem scaledExponent_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phase : (E × ℝ) × ℝ → ℝ) (hphase : ContDiff ℝ 3 phase) (z : E) (j : Fin 3) :
    driftFiniteCoeff j.val (fun t => scaledExponent phase t z) =
      laplaceScale z ^ (2*j.val+2) *
        driftFiniteCoeff j.val (fun t => phase (laplaceBase z,t)) := by
  let L := laplaceScale z
  let f (t : ℝ) := phase (laplaceBase z,t)
  have hf : ContDiff ℝ 3 f := hphase.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun t => scaledExponent phase t z) = fun t => L ^ 2 * f (L ^ 2 * t) := by
    funext t
    change L ^ 2 * f (t * L ^ 2) = _
    rw [mul_comm t]
  unfold driftFiniteCoeff
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul
    (hf.of_le (by exact_mod_cast Nat.le_of_lt j.isLt)) (L ^ 2)]
  simp only [mul_zero, ← pow_mul, mul_div_assoc]
  ring

private theorem sum_phase_coeff (E O A B : ℝ → ℝ)
    (hE : ContDiff ℝ 2 E) (hO : ContDiff ℝ 2 O) (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) (j : Fin 3) :
    driftFiniteCoeff j.val (fun t => -E t - O t + A t + B t) =
      -driftFiniteCoeff j.val E - driftFiniteCoeff j.val O +
        driftFiniteCoeff j.val A + driftFiniteCoeff j.val B := by
  have hj : (j.val : WithTop ℕ∞) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hE' : ContDiffAt ℝ j.val E 0 := hE.contDiffAt.of_le hj
  have hO' : ContDiffAt ℝ j.val O 0 := hO.contDiffAt.of_le hj
  have hA' : ContDiffAt ℝ j.val A 0 := hA.contDiffAt.of_le hj
  have hB' : ContDiffAt ℝ j.val B 0 := hB.contDiffAt.of_le hj
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_add ((hE'.neg.sub hO').add hA') hB',
    iteratedDeriv_fun_add (hE'.neg.sub hO') hA',
    iteratedDeriv_fun_sub hE'.neg hO', iteratedDeriv_fun_neg]
  ring

private theorem energy_path_smooth {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) :
    ContDiff ℝ 2 (scaledEnergy P κ a u 1) := by
  let f (z : ((X → Amb d) × ℝ) × ℝ) := scaledEnergy P κ a z.1.1 z.1.2 z.2
  let g (t : ℝ) : ((X → Amb d) × ℝ) × ℝ := ((u,1),t)
  have hf : ContDiff ℝ 2 f := scaledEnergy_smooth P κ a (d := d) (k := 2)
  have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
  change ContDiff ℝ 2 (f ∘ g)
  exact hf.comp hg

private theorem area_path_smooth {X : Type} [Fintype X] {d : ℕ} (u : X → Amb d) :
    ContDiff ℝ 2 (scaledArea u) := by
  let f (z : (X → Amb d) × ℝ) := scaledArea z.1 z.2
  let g (t : ℝ) : (X → Amb d) × ℝ := (u,t)
  have hf : ContDiff ℝ 2 f := scaledArea_smooth (X := X) (d := d) (k := 2)
  have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
  change ContDiff ℝ 2 (f ∘ g)
  exact hf.comp hg

private theorem physical_phase_coefficients {d s : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : 3 ≤ s)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : Site s s → Amb d) (v : Y → Amb d) :
    let P := Periods.square s s
    let V := fun t => (T.eval t).fold P
    let G := fun t => -scaledEnergy P κ a u 1 t - scaledObservation Q u v t +
      scaledArea u t + scaledArea v t
    let w := fun j => driftFiniteCoeff j (fun t => driftFiniteJointAction Q (V t) t u v)
    driftFiniteCoeff 1 G = -w 1 ∧ driftFiniteCoeff 2 G = -w 2 := by
  intro P V G w
  let E := scaledEnergy P κ a u 1
  let O := scaledObservation Q u v
  let A := scaledArea u
  let B := scaledArea v
  have hE : ContDiff ℝ 2 E := energy_path_smooth P κ a u
  have hO : ContDiff ℝ 2 O := (scaledObservation_path_smooth Q u v).of_le
    (by simp)
  have hA : ContDiff ℝ 2 A := area_path_smooth u
  have hB : ContDiff ℝ 2 B := area_path_smooth v
  have hg : G = (fun t => -E t - O t + A t + B t) := rfl
  have hcoef (j : Fin 3) := (congrArg (driftFiniteCoeff j.val) hg).trans
    (sum_phase_coeff E O A B hE hO hA hB j)
  have hE1 := scaledEnergy_coeff hκ hs ha hh hT hjet u 1
  have hE2 := scaledEnergy_coeff hκ hs ha hh hT hjet u 2
  have hO1 := scaledObservation_coeff Q hQ u v 1
  have hO2 := scaledObservation_coeff Q hQ u v 2
  have hA1 := (scaledArea_coeff u).2.1
  have hA2 := (scaledArea_coeff u).2.2
  have hB1 := (scaledArea_coeff v).2.1
  have hB2 := (scaledArea_coeff v).2.2
  have hW := jointAction_coeff P Q hh hT u v
  have hEk := energyAction_coefficients P hh hT u
  have h₁ := hcoef 1
  have h₂ := hcoef 2
  norm_num at h₁ h₂ hE1 hE2 hO1 hO2
  change driftFiniteCoeff 1 E = _ at hE1
  change driftFiniteCoeff 2 E = _ at hE2
  change driftFiniteCoeff 1 O = _ at hO1
  change driftFiniteCoeff 2 O = _ at hO2
  change driftFiniteCoeff 1 A = _ at hA1
  change driftFiniteCoeff 2 A = _ at hA2
  change driftFiniteCoeff 1 B = _ at hB1
  change driftFiniteCoeff 2 B = _ at hB2
  rw [hE1, hEk.1, hO1, hA1, hB1] at h₁
  rw [hE2, hEk.2, hO2, hA2, hB2] at h₂
  change w 1 = _ ∧ w 2 = _ at hW
  constructor
  · rw [hW.1]
    linarith only [h₁]
  · rw [hW.2]
    linarith only [h₂]

theorem jointPhase_coefficients {d s : ℕ} [NeZero s] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : 3 ≤ s)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    {o : Y} (z : JointField (Site s s) Y o d) :
    let P := Periods.square s s
    let V := fun t => (T.eval t).fold P
    let w := fun j => driftFiniteCoeff j (fun t =>
      driftFiniteJointAction Q (V t) t (fineTangent z) (coarseTangent z))
    let L := laplaceScale z
    L ^ 4 * iteratedDeriv 1 (fun t => jointPhase P κ a Q (laplaceBase z,t)) 0 = -w 1 ∧
    L ^ 6 * (iteratedDeriv 2 (fun t => jointPhase P κ a Q (laplaceBase z,t)) 0 / 2) = -w 2 := by
  intro P V w L
  let f (t : ℝ) := jointPhase P κ a Q (laplaceBase z,t)
  let G (t : ℝ) := scaledExponent (jointPhase P κ a Q) t z
  have hscale (j : Fin 3) : driftFiniteCoeff j.val G =
      L ^ (2*j.val+2) * driftFiniteCoeff j.val f :=
    scaledExponent_coeff _ (jointPhase_smooth P κ a Q) z j
  have he : G = (fun t => -scaledEnergy P κ a (fineTangent z) 1 t -
      scaledObservation Q (fineTangent z) (coarseTangent z) t +
        scaledArea (fineTangent z) t + scaledArea (coarseTangent z) t) :=
    funext (joint_scaledExponent P κ a Q z)
  have h := physical_phase_coefficients hκ hs ha hh hT hjet Q hQ (fineTangent z)
    (coarseTangent z)
  change driftFiniteCoeff 1 _ = -w 1 ∧ driftFiniteCoeff 2 _ = -w 2 at h
  rw [← he] at h
  have hx := hscale 1
  have hy := hscale 2
  change driftFiniteCoeff 1 G = _ at hx
  change driftFiniteCoeff 2 G = _ at hy
  rw [h.1] at hx
  rw [h.2] at hy
  constructor
  · simpa [driftFiniteCoeff, f] using hx.symm
  · simpa [driftFiniteCoeff, f] using hy.symm

theorem fineTangent_norm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) (x : X) :
    ‖fineTangent z x‖ ≤ ‖z‖ := by
  rw [fineTangent, LinearIsometryEquiv.norm_map]
  exact extendTangent_norm (Sum.inr o) (pole d) z (.inl x)

theorem coarseTangent_norm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    {o : Y} {d : ℕ} (z : JointField X Y o d) (y : Y) :
    ‖coarseTangent z y‖ ≤ ‖z‖ := by
  rw [coarseTangent, LinearIsometryEquiv.norm_map]
  exact extendTangent_norm (Sum.inr o) (pole d) z (.inr y)

theorem fineTangent_graph {X Y : Type} [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ}
    (z : JointField X Y o d) (x : X) :
    pinnedGraph (Sum.inr o) (pole d) z (.inl x) = driftChart (fineTangent z x) := by
  rw [← chart_tangent, fineTangent, LinearIsometryEquiv.apply_symm_apply, pinnedGraph]

theorem coarseTangent_graph {X Y : Type} [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ}
    (z : JointField X Y o d) (y : Y) :
    pinnedGraph (Sum.inr o) (pole d) z (.inr y) = driftChart (coarseTangent z y) := by
  rw [← chart_tangent, coarseTangent, LinearIsometryEquiv.apply_symm_apply, pinnedGraph]

theorem coarseTangent_pin {X Y : Type} [DecidableEq (X ⊕ Y)] {o : Y} {d : ℕ}
    (z : JointField X Y o d) : coarseTangent z o = 0 := by
  simp [coarseTangent]

end

end SigmaModel.DriftFiniteJoint
