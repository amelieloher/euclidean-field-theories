module

public import SigmaModel.Proofs.Drift.TorusMatch.FormalEnergyTensor
public import SigmaModel.Proofs.Drift.TorusMatch.ActionCoefficients
import all SigmaModel.Proofs.Drift.TorusMatch.FormalEnergyTensor
import all SigmaModel.Proofs.Drift.TorusMatch.ActionCoefficients
import SigmaModel.Proofs.Step.Orders.Proof
import all SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Step.Symmetry.Bounds

/-!
# Homogeneous extraction of the finite formal coefficients, L2240 and L2302
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates DriftWard

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y] {d : ℕ}

structure FormalPolynomialData (I : FormalInput X Y) (d : ℕ) : Prop where
  energy : ∀ k : Fin 3, ∃ A : (Y → Amb d) [×(2*k.val+2)]→L[ℝ] ℝ,
    formalEnergyCoeff I (2*k.val+2) = diagonalTerm A
  second : ∀ y, (I.second y).IsOuterLe 2
  fourth : ∀ y, (I.fourth y).IsOuterLe 3

namespace FormalPolynomialData

theorem energy_smooth {I : FormalInput X Y} (h : FormalPolynomialData I d) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (formalEnergyCoeff I (2*k.val+2) : (Y → Amb d) → ℝ) := by
  obtain ⟨A,hA⟩ := h.energy k
  rw [hA]
  exact diagonalTerm_smooth A

theorem energy_curve {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (k : Fin 3) (x v : Y → Amb d) :
    ParameterCurve 6 (fun t : ℝ => formalEnergyCoeff I (2*k.val+2) (x+t • v)) := by
  obtain ⟨A,hA⟩ := h.energy k
  simp_rw [hA]
  exact curve_mono (diagonalTerm_curve A x v) (by omega)

theorem second_smooth {I : FormalInput X Y} (h : FormalPolynomialData I d) :
    ContDiff ℝ (⊤ : ℕ∞) (formalSecondCoeff I : (Y → Amb d) → ℝ) :=
  ContDiff.sum fun y _ => (outer_eval_analytic (h.second y)).of_le le_top

theorem fourth_smooth {I : FormalInput X Y} (h : FormalPolynomialData I d) :
    ContDiff ℝ (⊤ : ℕ∞) (formalFourthCoeff I : (Y → Amb d) → ℝ) :=
  ContDiff.sum fun y _ => (outer_eval_analytic (h.fourth y)).of_le le_top

theorem second_curve {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (x v : Y → Amb d) :
    ParameterCurve 6 (fun t : ℝ => formalSecondCoeff I (x+t • v)) :=
  curve_sum Finset.univ fun y _ => curve_mono (outer_eval_curve (h.second y) x v) (by decide)

theorem fourth_curve {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (x v : Y → Amb d) :
    ParameterCurve 6 (fun t : ℝ => formalFourthCoeff I (x+t • v)) :=
  curve_sum Finset.univ fun y _ => outer_eval_curve (h.fourth y) x v

theorem energy_other {I : FormalInput X Y} [DecidableEq Y] (h : FormalPolynomialData I d)
    {m : ℕ} (k : Fin 3) (hm : m ≠ 2*k.val+2) (J : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (formalEnergyCoeff I (2*k.val+2)) J w = 0 := by
  obtain ⟨A,hA⟩ := h.energy k
  rw [hA]
  exact derivative_diagonal_other hm A J w

end FormalPolynomialData

private theorem formal_action_expand (I : FormalInput X Y) (k : Fin 3) (v : Y → Amb d) :
    formalActionCoeff I k v = formalEnergyCoeff I (2*k.val+2) v +
      if k = 1 then formalSecondCoeff I v else if k = 2 then formalFourthCoeff I v else 0 := by
  unfold formalActionCoeff formalEnergyCoeff formalSecondCoeff formalFourthCoeff
  rw [Finset.sum_add_distrib]
  split_ifs <;> simp_all

theorem formal_action_polynomial {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (k : Fin 3) :
    let f := (formalActionCoeff I k : (Y → Amb d) → ℝ)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x v, ParameterCurve 6 (fun t : ℝ => f (x+t • v)) := by
  have he (v : Y → Amb d) := formal_action_expand I k v
  have hE := h.energy_smooth k
  fin_cases k
  · have heq : (formalActionCoeff I 0 : (Y → Amb d) → ℝ) = formalEnergyCoeff I 2 := by
      funext v
      simpa using he v
    change ContDiff ℝ (⊤ : ℕ∞) (formalActionCoeff I 0 : (Y → Amb d) → ℝ) ∧
      ∀ x v : Y → Amb d, ParameterCurve 6 (fun t : ℝ => formalActionCoeff I 0 (x+t • v))
    rw [heq]
    exact ⟨hE,h.energy_curve 0⟩
  · have heq : (formalActionCoeff I 1 : (Y → Amb d) → ℝ) =
        fun v => formalEnergyCoeff I 4 v+formalSecondCoeff I v := by
      funext v
      simpa using he v
    change ContDiff ℝ (⊤ : ℕ∞) (formalActionCoeff I 1 : (Y → Amb d) → ℝ) ∧
      ∀ x v : Y → Amb d, ParameterCurve 6 (fun t : ℝ => formalActionCoeff I 1 (x+t • v))
    rw [heq]
    exact ⟨hE.add h.second_smooth,fun x v => curve_add
      (h.energy_curve 1 x v) (h.second_curve x v)⟩
  · have heq : (formalActionCoeff I 2 : (Y → Amb d) → ℝ) =
        fun v => formalEnergyCoeff I 6 v+formalFourthCoeff I v := by
      funext v
      simpa using he v
    change ContDiff ℝ (⊤ : ℕ∞) (formalActionCoeff I 2 : (Y → Amb d) → ℝ) ∧
      ∀ x v : Y → Amb d, ParameterCurve 6 (fun t : ℝ => formalActionCoeff I 2 (x+t • v))
    rw [heq]
    exact ⟨hE.add h.fourth_smooth,fun x v => curve_add
      (h.energy_curve 2 x v) (h.fourth_curve x v)⟩

section
variable [DecidableEq Y]

private theorem formal_entry_two {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (J : Fin 2 → Y) (w : Fin 2 → Amb d) (t : ℝ) :
    driftFoldedFormalJets I t 2 J w =
      driftDerivative (formalEnergyCoeff I 2) J w +
        t*driftDerivative (formalSecondCoeff I) J w +
        t^2*driftDerivative (formalFourthCoeff I) J w := by
  let E : (Y → Amb d) → ℝ := formalEnergyCoeff I 2
  let S : (Y → Amb d) → ℝ := formalSecondCoeff I
  let H : (Y → Amb d) → ℝ := formalFourthCoeff I
  have hE : ContDiffAt ℝ 2 E 0 := (h.energy_smooth 0).contDiffAt.of_le (by norm_num)
  have hS : ContDiffAt ℝ 2 S 0 := h.second_smooth.contDiffAt.of_le (by norm_num)
  have hH : ContDiffAt ℝ 2 H 0 := h.fourth_smooth.contDiffAt.of_le (by norm_num)
  have he : (fun v : Y → Amb d => ∑ y, (
      driftEvalFormalOuter (PowerSeries.coeff 2 (I.energyAt y)) v +
      (if (2:ℕ) = 2 then t*driftEvalFormalOuter (I.second y) v
        else if (2:ℕ) = 4 then driftEvalFormalOuter (I.second y) v else 0) +
      t^(3-2/2)*driftEvalFormalOuter (I.fourth y) v)) =
        fun v => E v+t*S v+t^2*H v := by
    funext v
    norm_num [E,S,H,formalEnergyCoeff,formalSecondCoeff,formalFourthCoeff,
      Finset.sum_add_distrib,Finset.mul_sum]
  unfold driftFoldedFormalJets
  rw [he,derivative_add (hE.add (contDiffAt_const.mul hS)) (contDiffAt_const.mul hH),
    derivative_add hE (contDiffAt_const.mul hS),derivative_mul hS,derivative_mul hH]

private theorem formal_entry_four {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (J : Fin 4 → Y) (w : Fin 4 → Amb d) (t : ℝ) :
    driftFoldedFormalJets I t 4 J w =
      driftDerivative (formalEnergyCoeff I 4) J w +
        driftDerivative (formalSecondCoeff I) J w +
        t*driftDerivative (formalFourthCoeff I) J w := by
  let E : (Y → Amb d) → ℝ := formalEnergyCoeff I 4
  let S : (Y → Amb d) → ℝ := formalSecondCoeff I
  let H : (Y → Amb d) → ℝ := formalFourthCoeff I
  have hE : ContDiffAt ℝ 4 E 0 := (h.energy_smooth 1).contDiffAt.of_le (by norm_num)
  have hS : ContDiffAt ℝ 4 S 0 := h.second_smooth.contDiffAt.of_le (by norm_num)
  have hH : ContDiffAt ℝ 4 H 0 := h.fourth_smooth.contDiffAt.of_le (by norm_num)
  have he : (fun v : Y → Amb d => ∑ y, (
      driftEvalFormalOuter (PowerSeries.coeff 4 (I.energyAt y)) v +
      (if (4:ℕ) = 2 then t*driftEvalFormalOuter (I.second y) v
        else if (4:ℕ) = 4 then driftEvalFormalOuter (I.second y) v else 0) +
      t^(3-4/2)*driftEvalFormalOuter (I.fourth y) v)) =
        fun v => E v+S v+t*H v := by
    funext v
    norm_num [E,S,H,formalEnergyCoeff,formalSecondCoeff,formalFourthCoeff,
      Finset.sum_add_distrib,Finset.mul_sum]
  unfold driftFoldedFormalJets
  rw [he,derivative_add (hE.add hS) (contDiffAt_const.mul hH),
    derivative_add hE hS,derivative_mul hH]

private theorem formal_entry_six {I : FormalInput X Y} (h : FormalPolynomialData I d)
    (J : Fin 6 → Y) (w : Fin 6 → Amb d) (t : ℝ) :
    driftFoldedFormalJets I t 6 J w =
      driftDerivative (formalEnergyCoeff I 6) J w +
        driftDerivative (formalFourthCoeff I) J w := by
  let E : (Y → Amb d) → ℝ := formalEnergyCoeff I 6
  let H : (Y → Amb d) → ℝ := formalFourthCoeff I
  have hE : ContDiffAt ℝ 6 E 0 := (h.energy_smooth 2).contDiffAt.of_le (by norm_num)
  have hH : ContDiffAt ℝ 6 H 0 := h.fourth_smooth.contDiffAt.of_le (by norm_num)
  have he : (fun v : Y → Amb d => ∑ y, (
      driftEvalFormalOuter (PowerSeries.coeff 6 (I.energyAt y)) v +
      (if (6:ℕ) = 2 then t*driftEvalFormalOuter (I.second y) v
        else if (6:ℕ) = 4 then driftEvalFormalOuter (I.second y) v else 0) +
      t^(3-6/2)*driftEvalFormalOuter (I.fourth y) v)) =
        fun v => E v+H v := by
    funext v
    norm_num [E,H,formalEnergyCoeff,formalFourthCoeff,Finset.sum_add_distrib]
  unfold driftFoldedFormalJets
  rw [he,derivative_add hE hH]

end

theorem formal_action_derivative {I : FormalInput X Y} [DecidableEq Y]
    (h : FormalPolynomialData I d) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j k : Fin 3) (hj : j.val < 4-m/2) (hk : k.val = m/2-1+j.val)
    (J : Fin m → Y) (w : Fin m → Amb d) :
    j.val.factorial*driftDerivative (formalActionCoeff I k) J w =
      iteratedDeriv j.val (fun t => driftFoldedFormalJets I t m J w) 0 := by
  let E (l : ℕ) : (Y → Amb d) → ℝ := formalEnergyCoeff I l
  let S : (Y → Amb d) → ℝ := formalSecondCoeff I
  let H : (Y → Amb d) → ℝ := formalFourthCoeff I
  have hE₂ : ContDiffAt ℝ m (E 2) 0 := (h.energy_smooth 0).contDiffAt.of_le (by norm_num)
  have hE₄ : ContDiffAt ℝ m (E 4) 0 := (h.energy_smooth 1).contDiffAt.of_le (by norm_num)
  have hE₆ : ContDiffAt ℝ m (E 6) 0 := (h.energy_smooth 2).contDiffAt.of_le (by norm_num)
  have hS : ContDiffAt ℝ m S 0 := h.second_smooth.contDiffAt.of_le (by norm_num)
  have hH : ContDiffAt ℝ m H 0 := h.fourth_smooth.contDiffAt.of_le (by norm_num)
  have h0 : (formalActionCoeff I 0 : (Y → Amb d) → ℝ) = E 2 := by
    funext v; simpa [E] using formal_action_expand I 0 v
  have h1 : (formalActionCoeff I 1 : (Y → Amb d) → ℝ) = fun v => E 4 v+S v := by
    funext v; simpa [E,S] using formal_action_expand I 1 v
  have h2 : (formalActionCoeff I 2 : (Y → Amb d) → ℝ) = fun v => E 6 v+H v := by
    funext v; simpa [E,H] using formal_action_expand I 2 v
  rcases hm with rfl | rfl | rfl
  · have he : (fun t => driftFoldedFormalJets I t 2 J w) =
        fun t : ℝ => driftDerivative (E 2) J w+
          t^1*driftDerivative S J w+t^2*driftDerivative H J w := by
      funext t
      simpa [E,S,H] using formal_entry_two h J w t
    rw [he,DriftMapContraction.quadratic_jet]
    fin_cases j <;> fin_cases k <;> norm_num at hk <;> norm_num
    · exact congrArg (fun f => driftDerivative f J w) h0
    · change driftDerivative (formalActionCoeff I 1) J w = driftDerivative S J w
      rw [h1,derivative_add hE₄ hS]
      have hz : driftDerivative (E 4) J w = 0 := h.energy_other 1 (by decide) J w
      rw [hz,zero_add]
    · change driftDerivative (formalActionCoeff I 2) J w = driftDerivative H J w
      rw [h2,derivative_add hE₆ hH]
      have hz : driftDerivative (E 6) J w = 0 := h.energy_other 2 (by decide) J w
      rw [hz,zero_add]
  · have he : (fun t => driftFoldedFormalJets I t 4 J w) =
        fun t : ℝ => (driftDerivative (E 4) J w+driftDerivative S J w)+
          t^1*driftDerivative H J w+t^2*0 := by
      funext t
      simpa [E,S,H] using formal_entry_four h J w t
    rw [he,DriftMapContraction.quadratic_jet]
    fin_cases j <;> fin_cases k <;> norm_num at hk <;> norm_num at hj <;> norm_num
    · change driftDerivative (formalActionCoeff I 1) J w = _
      rw [h1,derivative_add hE₄ hS]
    · change driftDerivative (formalActionCoeff I 2) J w = driftDerivative H J w
      rw [h2,derivative_add hE₆ hH]
      have hz : driftDerivative (E 6) J w = 0 := h.energy_other 2 (by decide) J w
      rw [hz,zero_add]
  · have he : (fun t => driftFoldedFormalJets I t 6 J w) =
        fun _ : ℝ => driftDerivative (E 6) J w+driftDerivative H J w := by
      funext t
      exact formal_entry_six h J w t
    rw [he]
    fin_cases j <;> fin_cases k <;> norm_num at hk
    norm_num at hj
    norm_num
    change driftDerivative (formalActionCoeff I 2) J w = _
    rw [h2,derivative_add hE₆ hH]

theorem tower_polynomial_data {L s : ℕ} [NeZero L] [NeZero s]
    {φ : ℝ → ℝ} {𝒞 : StepClass} {𝒯 : FormalTower}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hn : 𝒯.n = d+1)
    (hg : 𝒯.grid = fun _ => ordinaryGrid φ L) (hs : 𝒯.sym = Finset.univ)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : ∀ i, CoefBound (𝒯.poly i) σ K) (i : ℕ) :
    FormalPolynomialData
      (𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)) d := by
  let P := Periods.square s s
  let T := Periods.square (L*s) (L*s)
  let g := ordinaryGrid φ L
  let I := 𝒯.input i (𝒯.poly i) T P
  have hO := hreg.adapted i
  rw [hg,hs] at hO
  have hOrd := FormalOrders.proof 𝒞 g (𝒯.ops i) Finset.univ (κ i)
    (C i) (ε i) (ε (i+1)) hO (d+1) (𝒯.poly i) (LowKernelEstimates.positiveRates σ)
    K (LowKernelEstimates.positiveRates_pos σ) (LowKernelEstimates.coef_inBox (ha i))
  have hJ (y : Site s s) := hOrd _ _ T P (ObsFold.square_coarse φ L s) y
  change FormalPolynomialData I d
  refine ⟨?_,?_,?_⟩
  · intro k
    exact ⟨_,kinetic_diagonal_eq hreg i k⟩
  · intro y
    simpa only [I,FormalTower.input,hn,hg,hs,hreg.c₀_eq] using
      (hJ y).2.2.2.2.2.2.2.1
  · intro y
    simpa only [I,FormalTower.input,hn,hg,hs,hreg.c₀_eq] using
      (hJ y).2.2.2.2.2.2.2.2

end SigmaModel.DriftTorusMatch


