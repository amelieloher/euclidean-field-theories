module

public import SigmaModel.Proofs.Drift.FoldedJets.IntegralComparison
public import SigmaModel.Proofs.Drift.FoldedJets.TimeClamp
public import SigmaModel.Proofs.Drift.FoldedJets.CutoffIdentity
public import SigmaModel.Proofs.Drift.FoldedJets.ReadoutGrowth
public import SigmaModel.Proofs.Drift.FoldedJets.ParentMatrixOrder
import all SigmaModel.Proofs.Drift.FoldedJets.ParentPhase

/-!
# Equality of Gaussian jets by differentiating the common compact cutoff
and then removing it, L2231–2236.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Filter LiftFlatScore
open scoped Matrix Kronecker Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d) (κ : Lattice → ℝ)

abbrev Rep (X : Type) [Fintype X] (d : ℕ) :=
  CutoffRepresentation (E := X × Fin (d+1) → ℝ) (W := X → Amb (d+1))
    (V := ReadOutput X d) 4

def parentRep (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ g, |g| < δ → (normalMatrix I v g).det ≠ 0 ∧
      (1+Matrix.of I.ops.cov * radialMatrix I v g).det ≠ 0) : Rep X d where
  L := parentLin I v
  m := scaledMean I v
  F := fun p => Real.exp (parentPhase I v κ (timeClamp δ p.1) p.2)
  u := fun p => (commonProjection I v p.1 p.2,p.2)
  smoothL := parent_lin_smooth I v
  smoothm := contDiff_pi.mpr fun x => scaled_mean_smooth I v x
  smoothF := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hp := h (timeClamp δ p.1) (time_clamp_bound hδ _)
    have h₀ := parent_phase_smooth_at I v κ (timeClamp δ p.1,p.2) hp.1 hp.2 (r := 4)
    have hc : ContDiffAt ℝ 4 (fun p : ℝ × (X → Amb (d+1)) =>
        (timeClamp δ p.1,p.2)) p :=
      ((time_clamp_smooth δ).contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd
    exact (h₀.comp p hc).exp
  smoothu := (common_projection_smooth I v).prodMk contDiff_snd
  size := fun g w => norm_snd_le (commonProjection I v g w,w)

def commonRep : Rep X d where
  L := fun _ => commonLin
  m := fun _ => commonMean I v
  F := fun p => Real.exp (commonPhase I v κ p.1 p.2)
  u := fun p => (p.2,parentProjection I v p.1 p.2)
  smoothL := contDiff_const
  smoothm := contDiff_const
  smoothF := (common_phase_smooth I v κ).exp
  smoothu := contDiff_snd.prodMk (parent_projection_smooth I v)
  size := fun g w => norm_fst_le (w,parentProjection I v g w)

def parentExp (g : ℝ) (z : X × Fin (d+1) → ℝ) : ℝ :=
  Real.exp (parentPhase I v κ g (parentLin I v g z+scaledMean I v g))

def commonExp (g : ℝ) (z : X × Fin (d+1) → ℝ) : ℝ :=
  Real.exp (commonPhase I v κ g (commonLin z+commonMean I v))

def compareLaw : Measure (X × Fin (d+1) → ℝ) :=
  Bg.gaussianCoords 0 (Matrix.of I.ops.cov ⊗ₖ (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ))

theorem phase_jet_comparison (D : ExactInputData I κ)
    (hP : ∃ B : ℝ, 0 ≤ B ∧ ∃ q : ℕ, ∀ z,
      LiftFlatScore.JetAt 4 (parentExp I v κ · z) 0 (B*(1+‖z‖)^q))
    (hC : ∃ B : ℝ, 0 ≤ B ∧ ∃ q : ℕ, ∀ z,
      LiftFlatScore.JetAt 4 (commonExp I v κ · z) 0 (B*(1+‖z‖)^q))
    (hm : ∀ n : ℕ, Integrable (fun z : X × Fin (d+1) → ℝ => (1+‖z‖)^n) (compareLaw I))
    (j : ℕ) (hj : j ≤ 4) :
    (∫ z, iteratedDeriv j (parentExp I v κ · z) 0 ∂compareLaw I) =
      ∫ z, iteratedDeriv j (commonExp I v κ · z) 0 ∂compareLaw I := by
  have hd : ∀ᶠ g in 𝓝 (0:ℝ), (1+Matrix.of I.ops.cov * radialMatrix I v g).det ≠ 0 := by
    have h : Continuous (fun g => (1+Matrix.of I.ops.cov * radialMatrix I v g).det) :=
      (matrix_det_smooth _ (fun i j => by
        simp only [Matrix.add_apply,Matrix.mul_apply]
        exact contDiff_const.add (ContDiff.sum fun z _ => contDiff_const.mul
          (radial_matrix_smooth I v z j (r := 0))))).continuous
    apply h.continuousAt.eventually_ne
    rw [radial_scale, zero_pow (by decide : 2 ≠ 0), zero_smul, mul_zero, add_zero,
      Matrix.det_one]
    exact one_ne_zero
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
    ((normal_det_near I v D.covariance D.precision).and hd)
  let P := parentRep I v κ δ hδ (fun g hg => hδ' (by
    simpa [Metric.mem_ball,Real.dist_eq] using hg))
  let C := commonRep I v κ
  have hp (z : X × Fin (d+1) → ℝ) : (P.eval · z) =ᶠ[𝓝 0] (parentExp I v κ · z) := by
    filter_upwards [time_clamp_germ hδ] with t ht
    change Real.exp (parentPhase I v κ (timeClamp δ t)
      (parentLin I v t z+scaledMean I v t)) = _
    rw [ht]
    rfl
  obtain ⟨A,hA,hu⟩ := readout_growth I 4 v
  obtain ⟨Bp,hBp,p,hpB⟩ := hP
  obtain ⟨Bc,hBc,c,hcB⟩ := hC
  let B := max Bp Bc
  let q := max p c
  have hB : 0 ≤ B := hBp.trans (le_max_left _ _)
  have hp' (z : X × Fin (d+1) → ℝ) : LiftFlatScore.JetAt 4 (P.eval · z) 0 (B*(1+‖z‖)^q) :=
    ((hpB z).congr (hp z)).mono (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_left _ _)) (by positivity) hB)
  have hc' (z : X × Fin (d+1) → ℝ) : LiftFlatScore.JetAt 4 (C.eval · z) 0 (B*(1+‖z‖)^q) :=
    (hcB z).mono (mul_le_mul (le_max_right _ _)
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_right _ _)) (by positivity) hB)
  have he (k : ℕ) :
      (fun t => ∫ z, cutoff k (P.read t z)*P.eval t z ∂compareLaw I) =ᶠ[𝓝[>] 0]
      fun t => ∫ z, cutoff k (C.read t z)*C.eval t z ∂compareLaw I := by
    have h := conditional_cutoff_equality I v D k
    filter_upwards [h, (time_clamp_germ hδ).filter_mono nhdsWithin_le_nhds] with g hg ht
    have hpe (z : X × Fin (d+1) → ℝ) : P.eval g z = parentExp I v κ g z := by
      change Real.exp (parentPhase I v κ (timeClamp δ g)
        (parentLin I v g z+scaledMean I v g)) = _
      rw [ht]
      rfl
    simp_rw [hpe]
    exact hg
  have h := cutoff_comparison P C (compareLaw I) j 5 q hj hA hB
    (fun z => (hu z).1) (fun z => (hu z).2) hp' hc' (hm 4) (hm (5*4+q)) he
  simp_rw [fun z => (hp z).iteratedDeriv_eq j] at h
  exact h

end

end SigmaModel.DriftFoldedJets

