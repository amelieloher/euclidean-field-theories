module

public import SigmaModel.Proofs.Obs.Isometry.PreliminaryFamily
public import SigmaModel.Proofs.Obs.Isometry.DefectAlgebra
public import SigmaModel.Proofs.Obs.Isometry.MixedBounds
public import SigmaModel.Proofs.Obs.Isometry.CurlBounds
public import SigmaModel.Proofs.Obs.Isometry.Rows

/-!
# Data of one preliminary step and its transverse defect (Isometry, L986–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift
open scoped Matrix

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

noncomputable section

structure StepInput (A : ℕ → ℝ) {F : FormClass} (p : PreliminaryFamily F)
    (a B : ℝ) where
  g : StepGrid
  κ : Lattice → ℝ
  C : Lattice → Lattice → ℝ
  T : EdgeOf Lattice → EdgeOf Lattice → ℝ
  grid : g.IsRegular A
  form : IsForm F κ
  form' : IsForm F (g.nextForm C)
  cov : g.IsCovariance κ C
  map_bound : EdgeMapBound g T a B
  map_grad : Tᵀₖ ⬝ gradKer unitStep = gradKer unitStep ⬝ g.avg
  map_pred : (T ⬝ edgeKer (p.β (g.nextForm C))) ⬝ gradKer unitStep =
    (edgeKer (p.β κ) ⬝ gradKer unitStep) ⬝ g.pred C
  map_shift : ∀ e f Z, T (e.1 + g.mat *ᵥ Z, e.2) (f.1 + Z, f.2) = T e f
  map_turn : ∀ e f, T ((turnEdge e).1 + g.offset, (turnEdge e).2) (turnEdge f) =
    turnSign e.2 * turnSign f.2 * T e f

namespace StepInput

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : StepInput A p a B)

abbrev κ' := d.g.nextForm d.C
abbrev β := p.β d.κ
abbrev β' := p.β d.κ'
abbrev J := p.J d.κ
abbrev J' := p.J d.κ'

theorem absT (ha : 0 ≤ a) : AbsBound d.T := by
  have hh := edgeMap_full d.map_bound [] (by simp)
  have h : KernelLe (fun e f : EdgeOf Lattice => d.g.centreDist e.1 f.1 / d.g.side)
      a d.T (B / (d.g.side : ℝ)^1) (2 * (B * d.g.side)) := by
    have he : (fun e f : EdgeOf Lattice => d.T (e.1, e.2) f) = d.T := by
      funext e f; cases e; rfl
    simpa only [latticeDiff, he, List.length_nil, Nat.add_zero] using hh
  exact AbsBound.of_weighted ha
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) h

theorem absP : AbsBound (d.g.pred d.C) := by
  rw [pred_eq d.grid.lawful]
  exact ((cov_abs d.cov).mul (avg_abs d.grid).transpose).2

theorem β_abs : AbsBound (edgeKer d.β) := kernel_abs p.c_pos.le (p.lift _ d.form).bound
theorem β'_abs : AbsBound (edgeKer d.β') := kernel_abs p.c_pos.le (p.lift _ d.form').bound
theorem J_abs : AbsBound (edgeKer d.J) := kernel_abs p.c_pos.le (p.inverse _ d.form).1
theorem J'_abs : AbsBound (edgeKer d.J') := kernel_abs p.c_pos.le (p.inverse _ d.form').1

/-- The input data satisfy precisely the preliminary identities used for
defect annihilation. -/
@[expose] def liftData (ha : 0 ≤ a) :
    LiftData (EdgeOf Lattice) (EdgeOf Lattice) Lattice Lattice Lattice where
  B := edgeKer d.β
  B' := edgeKer d.β'
  I := edgeKer d.J
  I' := edgeKer d.J'
  T := d.T
  D := gradKer unitStep
  D' := gradKer unitStep
  P := d.g.pred d.C
  Q := d.g.avg
  curl := curlKer
  absB := d.β_abs
  absB' := d.β'_abs
  absI := d.J_abs
  absI' := d.J'_abs
  absT := d.absT ha
  absD := ObsTorus.grad_abs
  absD' := ObsTorus.grad_abs
  absP := d.absP
  absQ := avg_abs d.grid
  absCurl := curl_abs
  inv := p.J_left d.form
  inv' := p.J_left d.form'
  edge := d.map_grad
  edge' := by
    rw [← kerMul_assoc (d.absT ha) d.β'_abs ObsTorus.grad_abs,
      ← kerMul_assoc d.β_abs ObsTorus.grad_abs d.absP]
    exact d.map_pred
  normal := by
    rw [edge_form_identity d.β'_abs, (p.lift _ d.form').form]
    funext x y
    have h := next_eq d.grid d.form d.cov x y
    change convKer d.κ' x y + kerMul d.g.avg (d.g.pred d.C) x y = _
    linarith only [h]
  curl_zero := curl_gradient_zero

@[expose] noncomputable def U : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  edgeKer d.J' - d.Tᵀₖ ⬝ (edgeKer d.J ⬝ d.T) -
    gradKer unitStep ⬝ (gradKer unitStep)ᵀₖ

@[expose] noncomputable def H : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  edgeKer d.β' ⬝ (d.U ⬝ edgeKer d.β')

@[expose] noncomputable def W : Lattice → EdgeOf Lattice → ℝ :=
  curlKer ⬝ (edgeKer d.J ⬝ (d.T ⬝ edgeKer d.β'))

theorem U_abs (ha : 0 ≤ a) : AbsBound d.U :=
  abs_sub (abs_sub d.J'_abs ((d.absT ha).transpose.mul
    (d.J_abs.mul (d.absT ha)).2).2) (ObsTorus.grad_abs.mul ObsTorus.grad_abs.transpose).2

theorem H_abs (ha : 0 ≤ a) : AbsBound d.H :=
  (d.β'_abs.mul ((d.U_abs ha).mul d.β'_abs).2).2

theorem W_abs (ha : 0 ≤ a) : AbsBound d.W :=
  (curl_abs.mul (d.J_abs.mul ((d.absT ha).mul d.β'_abs).2).2).2

theorem H_zero (ha : 0 ≤ a) : d.H ⬝ gradKer unitStep = 0 := by
  have hu := (d.liftData ha).U_zero
  change d.U ⬝ (edgeKer d.β' ⬝ gradKer unitStep) = 0 at hu
  rw [H, kerMul_assoc d.β'_abs ((d.U_abs ha).mul d.β'_abs).2 ObsTorus.grad_abs,
    kerMul_assoc (d.U_abs ha) d.β'_abs ObsTorus.grad_abs, hu, kernel_mul_zero]

theorem W_zero (ha : 0 ≤ a) : d.W ⬝ gradKer unitStep = 0 :=
  (d.liftData ha).W_zero

theorem H_symm (ha : 0 ≤ a) : d.Hᵀₖ = d.H := by
  have hj := (coef_symm_iff d.J).mp (p.J_symm d.form)
  have hj' := (coef_symm_iff d.J').mp (p.J_symm d.form')
  have hb' := (coef_symm_iff d.β').mp (p.lift _ d.form').symm
  have hu : d.Uᵀₖ = d.U := by
    have h₁ : (d.Tᵀₖ ⬝ (edgeKer d.J ⬝ d.T))ᵀₖ = d.Tᵀₖ ⬝ (edgeKer d.J ⬝ d.T) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hj,
        kerMul_assoc (d.absT ha).transpose d.J_abs (d.absT ha)]
    have h₂ : (gradKer unitStep ⬝ (gradKer unitStep)ᵀₖ)ᵀₖ =
        gradKer unitStep ⬝ (gradKer unitStep)ᵀₖ := by
      rw [transpose_mul, transpose_transpose]
    funext x y
    change edgeKer d.J' y x - kerMul d.Tᵀₖ (kerMul (edgeKer d.J) d.T) y x -
      kerMul (gradKer unitStep) (kerT (gradKer unitStep)) y x = _
    rw [show edgeKer d.J' y x = edgeKer d.J' x y from congrFun (congrFun hj' x) y,
      show kerMul d.Tᵀₖ (kerMul (edgeKer d.J) d.T) y x =
        kerMul d.Tᵀₖ (kerMul (edgeKer d.J) d.T) x y from congrFun (congrFun h₁ x) y,
      show kerMul (gradKer unitStep) (kerT (gradKer unitStep)) y x =
        kerMul (gradKer unitStep) (kerT (gradKer unitStep)) x y from
          congrFun (congrFun h₂ x) y]
    rfl
  rw [H, transpose_mul, transpose_mul, hb', hu,
    kerMul_assoc d.β'_abs (d.U_abs ha) d.β'_abs]

end StepInput

end

end SigmaModel.ObsIsometry
