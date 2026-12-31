module

public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Spin.Output.Window
import SigmaModel.Proofs.Spin.Harmonic.Coordinates

/-!
# Rescaling the lifted output for SpinOutputRegular

Paper 1, L3322 and L5212–L5218. The site selection in `predictOn` is a
contraction in the supremum norm, including its fallback at the pole.
-/

public section

namespace SigmaModel.SpinOutput

open scoped Matrix

noncomputable section

/-- Select the lifted site used by the auxiliary prediction. -/
@[expose] def auxOutputSite {L r : ℕ} [NeZero L] {S : Finset Lattice}
    (g : StepGrid) (o : Lattice) (Y : S) (x : (spinAux L r).Grp 1) : S :=
  open Classical in
  let y := g.index o + ((spinAux L r).per 1).lift x
  if hy : y ∈ S then ⟨y, hy⟩ else Y

theorem auxOutputSite_zero {L r : ℕ} [NeZero L] {S : Finset Lattice}
    (g : StepGrid) (o : Lattice) (Y : S) (hY : Y.1 = g.index o) :
    auxOutputSite (L := L) (r := r) g o Y 0 = Y := by
  have hzero : ((spinAux L r).per 1).lift 0 = 0 := by
    ext i
    fin_cases i <;> simp [Periods.square]
  classical
  change (if hy : g.index o + ((spinAux L r).per 1).lift 0 ∈ S then
    ⟨_, hy⟩ else Y) = Y
  split
  · apply Subtype.ext
    exact (congrArg (g.index o + ·) hzero).trans (by simpa using hY.symm)
  · rfl

/-- The linear map producing chart coordinates at an already fixed pole. -/
def fixedPoleCoords {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : Sph n) (g : ℝ) (locate : J → I) :
    (I → Amb n) →L[ℝ] (J × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun y =>
    (g⁻¹ • (EuclideanSpace.proj y.2).comp
      ((Bg.SpinTangent e).subtypeL.comp (project e))).comp
      (ContinuousLinearMap.proj (R := ℝ) (locate y.1))

theorem fixedPoleCoords_apply {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : Sph n) (g : ℝ) (locate : J → I) (v : I → Amb n) (y : J × Fin n) :
    fixedPoleCoords e g locate v y = (g⁻¹ • Bg.spinProj e (v (locate y.1)) : Amb n) y.2 := by
  simp [fixedPoleCoords, project_coe, EuclideanSpace.proj, PiLp.smul_apply]

theorem fixedPoleCoords_le {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : Sph n) {g : ℝ} (hg : 0 < g) (locate : J → I) (v : I → Amb n) :
    ‖fixedPoleCoords e g locate v‖ ≤ g⁻¹ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro y
  rw [fixedPoleCoords_apply]
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  exact mul_le_mul_of_nonneg_left
    ((project_norm_le e _).trans (norm_le_pi_norm v _)) (inv_nonneg.mpr hg.le)

theorem fixedPoleCoords_chord_le {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : Sph n) {g : ℝ} (hg : 0 < g) (locate : J → I) (q : Config I n)
    {C : ℝ} (hC : 0 ≤ C) (hq : ∀ y, ‖(q y : Amb n) - e‖ ≤ C) :
    ‖fixedPoleCoords e g locate (Bg.ambientConfig q)‖ ≤ g⁻¹ * C := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro y
  rw [fixedPoleCoords_apply]
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  exact mul_le_mul_of_nonneg_left
    ((project_le_chord e (q (locate y.1))).trans (hq _)) (inv_nonneg.mpr hg.le)

end

end SigmaModel.SpinOutput
