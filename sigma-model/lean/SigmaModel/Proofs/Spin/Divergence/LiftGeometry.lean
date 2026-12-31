module

public import SigmaModel.Proofs.Spin.Divergence.AuxiliaryIdentity
public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Spin.Contraction.Potential
public import SigmaModel.Proofs.Spin.Contraction.InteriorLift

/-!
# Geometry of the returned fine-site labels

L3358–L3360. Period projection of the lifted auxiliary window is injective,
and the source labels occur at their original fine sites.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg SpinContraction LiftPushforward

noncomputable section

variable {L r : ℕ} [NeZero L]

theorem inputLift_project (g : StepGrid) (O : Lattice)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (y : (spinAux L r).Grp 0) :
    ((spinAux L r).per 0).proj (SpinAuxiliary.inputLift g O y - g.mat *ᵥ O) = y := by
  let X := spinAux L r
  let T := X.per 0
  let U := X.per 1
  let j := g.index (T.lift y)
  let k := U.lift (U.proj j)
  have hk : U.proj (k - j) = 0 := by
    dsimp only [k]
    rw [map_sub, U.proj_lift, sub_self]
  have hz : T.proj (g.mat *ᵥ (k - j)) = 0 := (hc _).mpr ⟨k - j, hk, rfl⟩
  change T.proj (g.mat *ᵥ (O + k) + (T.lift y - g.mat *ᵥ j) - g.mat *ᵥ O) = y
  rw [show g.mat *ᵥ (O + k) + (T.lift y - g.mat *ᵥ j) - g.mat *ᵥ O =
    g.mat *ᵥ (k - j) + T.lift y by rw [Matrix.mulVec_add, Matrix.mulVec_sub]; abel,
    map_add, hz, T.proj_lift, zero_add]

theorem inputLift_injective (g : StepGrid) (O : Lattice)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1)) :
    Function.Injective (SpinAuxiliary.inputLift (L := L) (r := r) g O) := by
  intro x y h
  rw [← inputLift_project g O hc x, ← inputLift_project g O hc y, h]

theorem label_injective {G : Type} [AddCommGroup G] (T : Periods G) (g : StepGrid)
    (o : Lattice)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (hwin : ∀ y : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift g (g.index o) y ∈ spinWindow o (6*r))
    (hinj : Set.InjOn T.proj (spinWindow o (6*r))) :
    Function.Injective (fun y : (spinAux L r).Grp 0 =>
      T.proj (SpinAuxiliary.inputLift g (g.index o) y)) :=
  fun x y h => inputLift_injective g (g.index o) hc (hinj (hwin x) (hwin y) h)

/-- The fixed field at a good output is the restriction of the global C¹
chart extension. -/
theorem transferred_field_eq {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G]
    (D : SpinAuxiliary L r n) (g : StepGrid) (T : Periods G) (T' : Periods G')
    (o : Lattice) (S' : Finset Lattice) (b' : ℝ)
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (J : ℕ)
    (V : Config G' n) (hgood : spinGood b' 3 (spinRestrict T' S' V))
    (B : AuxiliaryTransfer (G := G) D g (SpinAuxiliary.pullOutput T' (g.index o) V))
    (hlabel : ∀ y, B.chart.label y = T.proj (SpinAuxiliary.inputLift g (g.index o) y))
    (q : Config G n) :
    spinTransferredField D g T T' o S' b' F J q V =
      B.chart.field (B.inverse F J) (ambientConfig q) := by
  classical
  let X := spinAux L r
  let v := SpinAuxiliary.pullOutput (L := L) (r := r) T' (g.index o) V
  let e := SpinAuxiliary.pole v
  let label := fun y : X.Grp 0 => T.proj (SpinAuxiliary.inputLift g (g.index o) y)
  let z := fun i : X.Grp 0 × Fin n => ((spinNoise D.b)⁻¹ •
    spinProj e (q (label i.1) : Amb n)) i.2
  have hz : B.chart.coords (ambientConfig q) = z := by
    funext ⟨y,j⟩
    simp [ChartTransfer.coords, B.pole_eq, B.noise_eq, ambientProj_apply, hlabel, z, e, v,
      label, ambientConfig]
  have hi : B.inverse F J = fun w i => spinInverse (spinCovCoords n D.ops.cov)
      (D.mean v) (D.potential g v)
      (fun w => F (spinChartReadAmbient e (spinNoise D.b) D.σ w)) J w i := by
    unfold AuxiliaryTransfer.inverse AuxiliaryTransfer.source
    rw [B.pole_eq, B.noise_eq, B.sigma_eq]
  funext x
  rw [B.chart.field_on_sphere, hz, hi]
  unfold spinTransferredField
  dsimp only
  simp only [hgood, true_and, B.pole_eq, B.noise_eq, B.sigma_eq, hlabel]
  have hcut : B.chart.cutoff z = ∏ y : X.Grp 0, descendingCutoff 1 2
      (‖(WithLp.toLp 2 fun j : Fin n => z (y,j) : Amb n)‖ / D.σ ^ 16) := by
    unfold ChartTransfer.cutoff
    rw [B.sigma_eq]
    apply Finset.prod_congr rfl
    intro y _
    have he : LiftFlatScore.siteVector y z = (WithLp.toLp 2 fun j => z (y,j) : Amb n) := by
      ext j
      exact LiftFlatScore.siteVector_apply y z j
    rw [he]
  rw [hcut]

end

end SigmaModel.SpinDivergence
