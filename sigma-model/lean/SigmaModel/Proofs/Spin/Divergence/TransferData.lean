module

public import SigmaModel.Proofs.Spin.Divergence.SliceVelocity
public import SigmaModel.Proofs.Spin.Divergence.UniformBudget
public import SigmaModel.Proofs.Spin.Divergence.Tangency

/-!
# Data shared by the transfer estimates
L3305–L3317. The geometric assumptions and uniform differentiability
constants are shared by every test supported in the prescribed window.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore
noncomputable section

structure TransferGeometry {L r : ℕ} [NeZero L] {G H : Type}
    [AddCommGroup G] [AddCommGroup H] (g : StepGrid) (T : Periods G) (T' : Periods H)
    (o : Lattice) where
  aux_coarse : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1)
  actual_coarse : T.IsCoarse g T'
  source : ∀ y ∈ spinWindow o r, SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o)
    (((spinAux L r).per 0).proj (y-g.mat *ᵥ g.index o)) = y
  window : ∀ x : (spinAux L r).Grp 0,
    SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6*r)
  margin : ∀ y ∈ spinWindow o r, ∀ v : Lattice,
    v ∉ Set.range (SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o)) →
      2*r ≤ max (v 0-y 0).natAbs (v 1-y 1).natAbs
  injective : Set.InjOn T.proj (spinWindow o (6*r))

namespace TransferGeometry

variable {L r : ℕ} [NeZero L] {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {g : StepGrid} {T : Periods G} {T' : Periods H} {o : Lattice}
variable (D : TransferGeometry (L := L) (r := r) g T T' o)

@[expose] def label : (spinAux L r).Grp 0 ↪ G :=
  ⟨fun x => T.proj (SpinAuxiliary.inputLift g (g.index o) x),
    label_injective T g o D.aux_coarse D.window D.injective⟩

@[expose] def sourceIndex (_D : TransferGeometry (L := L) (r := r) g T T' o)
    (y : spinWindow o r) : (spinAux L r).Grp 0 :=
  ((spinAux L r).per 0).proj (y.1-g.mat *ᵥ g.index o)

theorem label_source (y : spinWindow o r) :
    D.label (D.sourceIndex y) = T.proj y.1 := by
  change T.proj (SpinAuxiliary.inputLift g (g.index o) (D.sourceIndex y)) = _
  rw [sourceIndex,D.source y.1 y.2]

end TransferGeometry

structure TransferConstants (n : ℕ) where
  α : ℝ
  α_pos : 0 < α
  P₀ : ℝ
  P₀_ge : 1 ≤ P₀
  Cvel : ℝ
  Cvel_nonneg : 0 ≤ Cvel
  velocity : ∀ {X : Type} [Fintype X] [DecidableEq X] (e : Sph n) (g σ : ℝ),
    0 < σ → |g| * (2*σ^20) ≤ 1/2 → ∀ (z v : X × Fin n → ℝ) (x : X),
    let q := spinChartReadAmbient e g σ z
    let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
    inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ Cvel * |g| * ‖siteVector x v‖
  Cfield : ℝ
  Cfield_nonneg : 0 ≤ Cfield
  field : ∀ {X G : Type} [Fintype X] [DecidableEq X]
    (D : ChartTransfer X G n) (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (q : Config G n) (x : X),
    ‖D.field u (ambientConfig q) (D.label x)‖ ≤
      Cfield*D.noise*‖siteVector x (u (D.coords (ambientConfig q)))‖
  Ccut : ℝ
  Ccut_pos : 0 < Ccut
  cutoff : ∀ {X G : Type} [Fintype X] (D : ChartTransfer X G n) (z v : X × Fin n → ℝ),
    |fderiv ℝ D.cutoff z v| ≤ Ccut*∑ x, ‖siteVector x v‖

namespace TransferConstants

@[expose] def Cinv {n : ℕ} (C : TransferConstants n) : ℝ :=
  Real.sqrt n*C.P₀*2*n*C.Cvel

@[expose] def Cspatial {n : ℕ} (C : TransferConstants n) : ℝ :=
  C.Cfield*C.Cinv

theorem Cinv_nonneg {n : ℕ} (C : TransferConstants n) : 0 ≤ C.Cinv := by
  unfold Cinv
  positivity [C.Cvel_nonneg,zero_le_one.trans C.P₀_ge]

theorem Cspatial_nonneg {n : ℕ} (C : TransferConstants n) : 0 ≤ C.Cspatial :=
  mul_nonneg C.Cfield_nonneg C.Cinv_nonneg

theorem exists_constants (n : ℕ) (α P₀ : ℝ) (hα : 0 < α) (hP₀ : 1 ≤ P₀) :
    ∃ C : TransferConstants n, C.α = α ∧ C.P₀ = P₀ := by
  obtain ⟨Cv,hCv,hv⟩ := chart_site_derivative_bound n
  obtain ⟨Cf,hCf,hf⟩ := ChartTransfer.field_site_bound n
  obtain ⟨Cc,hCc,hc⟩ := ChartTransfer.cutoff_derivative_bound
  exact ⟨⟨α,hα,P₀,hP₀,Cv,hCv,hv,Cf,hCf,hf,Cc,hCc,by intro X G _ D z v; exact hc D z v⟩,rfl,rfl⟩

end TransferConstants

end

end SigmaModel.SpinDivergence
