module

public import SigmaModel.Proofs.Drift.TorusMatch.OutputCoefficients
public import SigmaModel.Proofs.Drift.TorusMatch.DiagonalPolynomial
public import SigmaModel.Proofs.Drift.TorusMatch.TensorCalculus
import all SigmaModel.Proofs.Drift.TorusMatch.OutputCoefficients
import all SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import SigmaModel.Proofs.Drift.MapContraction.MatchJets

/-!
# Homogeneous output tensor coefficients, L2243 and L2308
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical DriftFiniteJoint DriftWard FormalBoundsEstimates

variable {d s : ℕ} [NeZero s]

private noncomputable def chartCoeff (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3)
    (v : Site s s → Amb d) : ℝ :=
  gramEnergyCoeff (Periods.square s s) Finset.univ κ a j (chartGram v)

private theorem chartCoeff_smooth (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3) :
    ContDiffAt ℝ ⊤ (chartCoeff κ a j : (Site s s → Amb d) → ℝ) 0 :=
  (gramEnergyCoeff_smooth _ _ κ a j).contDiffAt.comp 0
    (chartGram_smooth (by intro x; simp))

noncomputable def coupledChartCoeff (κ : Lattice → ℝ) (a : PolyCoef)
    (α ζ : ℝ) (j : Fin 3) (v : Site s s → Amb d) : ℝ :=
  chartCoeff κ a j v + if j = 1 then α*chartCoeff κ a 0 v
    else if j = 2 then ζ*chartCoeff κ a 0 v else 0

private theorem coupledChartCoeff_smooth (κ : Lattice → ℝ) (a : PolyCoef)
    (α ζ : ℝ) (j : Fin 3) :
    ContDiffAt ℝ ⊤ (coupledChartCoeff κ a α ζ j : (Site s s → Amb d) → ℝ) 0 := by
  unfold coupledChartCoeff
  apply (chartCoeff_smooth κ a j).add
  split_ifs
  · exact contDiffAt_const.mul (chartCoeff_smooth κ a 0)
  · exact contDiffAt_const.mul (chartCoeff_smooth κ a 0)
  · exact contDiffAt_const

omit [NeZero s] in
private theorem entry_smooth {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t => ((T.eval t).fold (Periods.square s s)).entry m I w) 0 := by
  rcases hm with rfl | rfl | rfl
  · simp only [DriftTensors.entry]
    exact (scalar_fold_smooth hh hT _ _ _).mul contDiffAt_const
  · exact quartic_fold_smooth hh hT _ I w
  · exact sextic_fold_smooth T _ I w

private theorem entry_jet {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {T : DriftSeries d Lattice} (hj : IsDriftEnergyJet Finset.univ κ a T)
    (hs : 3 ≤ s) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj' : j.val < 4-m/2) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    iteratedDeriv j.val (fun t => ((T.eval t).fold (Periods.square s s)).entry m I w) 0 =
      j.val.factorial*driftDerivative (chartCoeff κ a j) I w := by
  rw [hj s hs m hm I w j.val hj']
  simp_rw [chartEnergy_entry_polynomial _ κ a ha]
  simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,one_mul]
  rw [DriftMapContraction.quadratic_jet]
  fin_cases j <;> rfl

theorem coupled_entry_jet {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj' : j.val < 4-m/2) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    iteratedDeriv j.val (fun t =>
      let r := driftCoupling α ζ t
      r*((T.eval (t/r)).fold (Periods.square s s)).entry m I w) 0 =
      j.val.factorial*driftDerivative (coupledChartCoeff κ a α ζ j) I w := by
  let f (t : ℝ) := ((T.eval t).fold (Periods.square s s)).entry m I w
  have hf : ContDiffAt ℝ 2 f 0 := entry_smooth hh hT hm I w
  have he (j : Fin 3) (h : j.val < 4-m/2) := entry_jet ha hj hs hm j h I w
  have h0 : (0:Fin 3).val < 4-m/2 := by rcases hm with rfl | rfl | rfl <;> decide
  have hF (j : Fin 3) : ContDiffAt ℝ m (chartCoeff κ a j : (Site s s → Amb d) → ℝ) 0 :=
    (chartCoeff_smooth κ a j).of_le le_top
  change iteratedDeriv j.val (fun t => driftCoupling α ζ t*f (t/driftCoupling α ζ t)) 0 = _
  fin_cases j
  · rw [coupling_jet_zero]
    have heq : (coupledChartCoeff κ a α ζ 0 : (Site s s → Amb d) → ℝ) =
        chartCoeff κ a 0 := by funext v; simp [coupledChartCoeff]
    change iteratedDeriv 0 f 0 = (0:ℕ).factorial * driftDerivative
      (coupledChartCoeff κ a α ζ 0) I w
    rw [heq]
    exact he 0 h0
  · change iteratedDeriv 1 _ 0 = _
    rw [coupling_jet_one α ζ hf]
    have h₀ : f 0 = driftDerivative (chartCoeff κ a 0) I w := by
      simpa [iteratedDeriv_zero] using he 0 h0
    have h₁ : iteratedDeriv 1 f 0 = driftDerivative (chartCoeff κ a 1) I w := by
      simpa using he 1 hj'
    change α*f 0+iteratedDeriv 1 f 0 = _
    rw [h₀,h₁]
    norm_num
    have heq : (coupledChartCoeff κ a α ζ 1 : (Site s s → Amb d) → ℝ) =
        fun v => chartCoeff κ a 1 v+α*chartCoeff κ a 0 v := by
      funext v
      simp [coupledChartCoeff]
    rw [heq,derivative_add (hF 1) (contDiffAt_const.mul (hF 0)),derivative_mul (hF 0)]
    ring
  · change iteratedDeriv 2 _ 0 = _
    rw [coupling_jet_two α ζ hf]
    have h₀ : f 0 = driftDerivative (chartCoeff κ a 0) I w := by
      simpa [iteratedDeriv_zero] using he 0 h0
    have h₂ : iteratedDeriv 2 f 0 = 2*driftDerivative (chartCoeff κ a 2) I w := by
      simpa using he 2 hj'
    change 2*ζ*f 0+iteratedDeriv 2 f 0 = _
    rw [h₀,h₂]
    norm_num
    have heq : (coupledChartCoeff κ a α ζ 2 : (Site s s → Amb d) → ℝ) =
        fun v => chartCoeff κ a 2 v+ζ*chartCoeff κ a 0 v := by
      funext v
      simp [coupledChartCoeff]
    rw [heq,derivative_add (hF 2) (contDiffAt_const.mul (hF 0)),derivative_mul (hF 0)]
    ring

omit [NeZero s] in
private theorem coupled_entry_smooth {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (α ζ : ℝ) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t =>
      let r := driftCoupling α ζ t
      r*((T.eval (t/r)).fold (Periods.square s s)).entry m I w) 0 := by
  let r := driftCoupling α ζ
  let c (t : ℝ) := t/r t
  have hr : ContDiffAt ℝ 2 r 0 := by unfold r driftCoupling; fun_prop
  have h0 : r 0 ≠ 0 := by simp [r,driftCoupling]
  have hc : ContDiffAt ℝ 2 c 0 := contDiffAt_id.div hr h0
  have hc0 : c 0 = 0 := by simp [c]
  have hf := entry_smooth hh hT hm I w
  exact hr.mul ((show ContDiffAt ℝ 2
    (fun t => ((T.eval t).fold (Periods.square s s)).entry m I w) (c 0) by
      rw [hc0]; exact hf).comp 0 hc)

theorem coupled_diagonal_eq {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj' : j.val < 4-m/2) :
    (coupledDiagonal T α ζ m j.val : (Site s s → Amb d) → ℝ) =
      diagonalTerm (iteratedFDeriv ℝ m (coupledChartCoeff κ a α ζ j) 0) := by
  funext v
  unfold coupledDiagonal foldedDiagonal DriftTensor.diag driftFiniteCoeff
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_sum]
  · simp_rw [coupled_entry_jet ha hh hT hj hs α ζ hm j hj',← Finset.mul_sum]
    have he := derivative_diag (m := m) (coupledChartCoeff κ a α ζ j) v
    unfold DriftTensor.diag at he
    rw [he]
    unfold diagonalTerm
    have hnf : (j.val.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro I _
    exact (coupled_entry_smooth hh hT hm α ζ I (fun i => v (I i))).of_le
      (by exact_mod_cast (show j.val ≤ 2 by omega))

private theorem diagonal_property {m : ℕ} (hm : m ≤ 6)
    (A : (Site s s → Amb d) [×m]→L[ℝ] ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (diagonalTerm A) ∧
      ∀ x v, ParameterCurve 6 (fun t : ℝ => diagonalTerm A (x+t • v)) :=
  ⟨diagonalTerm_smooth A,fun x v => curve_mono (diagonalTerm_curve A x v) hm⟩

theorem coupled_action_polynomial {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) (k : Fin 3) :
    let f := (coupledActionCoeff T α ζ k : (Site s s → Amb d) → ℝ)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x v, ParameterCurve 6 (fun t : ℝ => f (x+t • v)) := by
  have hh' (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) (j : Fin 3) (hj' : j.val < 4-m/2) :
      ContDiff ℝ (⊤ : ℕ∞) (coupledDiagonal T α ζ m j.val : (Site s s → Amb d) → ℝ) ∧
      ∀ x v : Site s s → Amb d,
        ParameterCurve 6 (fun t : ℝ => coupledDiagonal T α ζ m j.val (x+t • v)) := by
    let f : (Site s s → Amb d) → ℝ := coupledChartCoeff κ a α ζ j
    rw [coupled_diagonal_eq ha hh hT hj hs α ζ hm j hj']
    exact diagonal_property (by rcases hm with rfl | rfl | rfl <;> decide)
      (iteratedFDeriv ℝ m f 0)
  have h20 := hh' 2 (by decide) 0 (by decide)
  have h21 := hh' 2 (by decide) 1 (by decide)
  have h22 := hh' 2 (by decide) 2 (by decide)
  have h40 := hh' 4 (by decide) 0 (by decide)
  have h41 := hh' 4 (by decide) 1 (by decide)
  have h60 := hh' 6 (by decide) 0 (by decide)
  fin_cases k
  · exact h20
  · exact ⟨h21.1.add h40.1,fun x v => curve_add (h21.2 x v) (h40.2 x v)⟩
  · exact ⟨(h22.1.add h41.1).add h60.1,
      fun x v => curve_add (curve_add (h22.2 x v) (h41.2 x v)) (h60.2 x v)⟩

private theorem coupled_diagonal_derivative_same {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj' : j.val < 4-m/2) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    j.val.factorial*driftDerivative (coupledDiagonal T α ζ m j.val) I w =
      iteratedDeriv j.val (fun t =>
        let r := driftCoupling α ζ t
        r*((T.eval (t/r)).fold (Periods.square s s)).entry m I w) 0 := by
  rw [coupled_diagonal_eq ha hh hT hj hs α ζ hm j hj',
    derivative_diagonal_same (coupledChartCoeff_smooth κ a α ζ j),
    coupled_entry_jet ha hh hT hj hs α ζ hm j hj']

private theorem coupled_diagonal_derivative_other {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) {l m : ℕ} (hl : l = 2 ∨ l = 4 ∨ l = 6)
    (j : Fin 3) (hj' : j.val < 4-l/2) (hne : m ≠ l)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    driftDerivative (coupledDiagonal T α ζ l j.val) I w = 0 := by
  rw [coupled_diagonal_eq ha hh hT hj hs α ζ hl j hj']
  exact derivative_diagonal_other hne _ I w

theorem coupled_action_derivative {κ : Lattice → ℝ} {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j k : Fin 3) (hj' : j.val < 4-m/2) (hk : k.val = m/2-1+j.val)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    j.val.factorial*driftDerivative (coupledActionCoeff T α ζ k) I w =
      iteratedDeriv j.val (fun t =>
        let r := driftCoupling α ζ t
        r*((T.eval (t/r)).fold (Periods.square s s)).entry m I w) 0 := by
  have he := coupled_diagonal_derivative_same ha hh hT hj hs α ζ hm j hj' I w
  have hsm (l : ℕ) (hl : l = 2 ∨ l = 4 ∨ l = 6) (q : Fin 3) (hq : q.val < 4-l/2) :
      ContDiffAt ℝ m (coupledDiagonal T α ζ l q.val : (Site s s → Amb d) → ℝ) 0 := by
    rw [coupled_diagonal_eq ha hh hT hj hs α ζ hl q hq]
    exact (diagonalTerm_smooth _).contDiffAt
  have hzero (l : ℕ) (hl : l = 2 ∨ l = 4 ∨ l = 6) (q : Fin 3) (hq : q.val < 4-l/2)
      (hne : m ≠ l) := coupled_diagonal_derivative_other ha hh hT hj hs α ζ hl q hq hne I w
  have h20 := hsm 2 (by decide) 0 (by decide)
  have h21 := hsm 2 (by decide) 1 (by decide)
  have h22 := hsm 2 (by decide) 2 (by decide)
  have h40 := hsm 4 (by decide) 0 (by decide)
  have h41 := hsm 4 (by decide) 1 (by decide)
  have h60 := hsm 6 (by decide) 0 (by decide)
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h20 h21 h22 h40 h41 h60
  rcases hm with rfl | rfl | rfl <;> fin_cases j <;> fin_cases k <;>
    norm_num at hk <;> norm_num at hj' <;> norm_num
  · change driftDerivative (coupledDiagonal T α ζ 2 0) I w = _
    simpa using he
  · change driftDerivative (fun v => coupledDiagonal T α ζ 2 1 v +
      coupledDiagonal T α ζ 4 0 v) I w = _
    rw [derivative_add h21 h40, (show driftDerivative (coupledDiagonal T α ζ 4 0) I w = 0 from
        hzero 4 (by decide) 0 (by decide) (by decide)),add_zero]
    simpa using he
  · change _ * driftDerivative (fun v => coupledDiagonal T α ζ 2 2 v+
      coupledDiagonal T α ζ 4 1 v+coupledDiagonal T α ζ 6 0 v) I w = _
    rw [derivative_add (h22.add h41) h60,derivative_add h22 h41,
      (show driftDerivative (coupledDiagonal T α ζ 4 1) I w = 0 from
        hzero 4 (by decide) 1 (by decide) (by decide)),
      (show driftDerivative (coupledDiagonal T α ζ 6 0) I w = 0 from
        hzero 6 (by decide) 0 (by decide) (by decide)),add_zero,add_zero]
    simpa using he
  · change driftDerivative (fun v => coupledDiagonal T α ζ 2 1 v+
      coupledDiagonal T α ζ 4 0 v) I w = _
    rw [derivative_add h21 h40,(show driftDerivative (coupledDiagonal T α ζ 2 1) I w = 0 from
        hzero 2 (by decide) 1 (by decide) (by decide)),zero_add]
    simpa using he
  · change driftDerivative (fun v => coupledDiagonal T α ζ 2 2 v+
      coupledDiagonal T α ζ 4 1 v+coupledDiagonal T α ζ 6 0 v) I w = _
    rw [derivative_add (h22.add h41) h60,derivative_add h22 h41,
      (show driftDerivative (coupledDiagonal T α ζ 2 2) I w = 0 from
        hzero 2 (by decide) 2 (by decide) (by decide)),
      (show driftDerivative (coupledDiagonal T α ζ 6 0) I w = 0 from
        hzero 6 (by decide) 0 (by decide) (by decide)),zero_add,add_zero]
    simpa using he
  · change driftDerivative (fun v => coupledDiagonal T α ζ 2 2 v+
      coupledDiagonal T α ζ 4 1 v+coupledDiagonal T α ζ 6 0 v) I w = _
    rw [derivative_add (h22.add h41) h60,derivative_add h22 h41,
      (show driftDerivative (coupledDiagonal T α ζ 2 2) I w = 0 from
        hzero 2 (by decide) 2 (by decide) (by decide)),
      (show driftDerivative (coupledDiagonal T α ζ 4 1) I w = 0 from
        hzero 4 (by decide) 1 (by decide) (by decide)),add_zero,zero_add]
    simpa using he

end SigmaModel.DriftTorusMatch

