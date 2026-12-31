module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledPathEnergy
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-!
# The total physical action agrees with the regular common-chart cost,
L2219–2224.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput DriftFiniteJoint
open scoped Matrix

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (I : SigmaModel.FormalInput (Site s s) Y)
    {κ : Lattice → ℝ} {F : FormClass} (hκ : IsForm F κ) (D : ExactInputData I κ)
    (hP : I.fine = Periods.square s s) (hSym : I.sym = Finset.univ)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)
    (v : Y → Amb d) (Z : Site s s → Amb (d+1)) (g : ℝ)

local notation "φ" => legValue (pole d) (fun y => liftTail (v y)) Z

include D hκ hP hSym ha in
theorem physical_cost_read (u : Site s s → Amb d)
    (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (hu : ∀ x, g^2*‖u x‖^2 ≤ 1/4)
    (hq : ∀ x, pathFineSpin I φ x g = driftChart (g • u x))
    (hmean : ∀ y, 3/4 ≤ ‖∑ x, I.ops.avg y x • driftChart (g • u x)‖^2) :
    (∑ r, ‖finePhysical I φ g r‖^2)/2 + (∑ y, oldPath I φ y g) =
      g^2 * commonCost I v κ g u := by
  let q (x : Site s s) := driftChartSpin (g • u x)
  have hn (x : Site s s) : ‖g • u x‖ < 1 := by
    have he : ‖g • u x‖^2 = g^2*‖u x‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    nlinarith [hu x, norm_nonneg (g • u x)]
  have hq' (x : Site s s) : pathFineSpin I φ x g = (q x : Amb (d+1)) :=
    (hq x).trans (DriftFiniteJoint.chartSpin_val (hn x)).symm
  have hkin : (∑ r : RowOf (Site s s),
      ‖pathApply I.rows (pathFineSpin I φ) r g‖^2)/2 =
      DriftTorus.kineticGram (foldKernel I.fine.lift I.fine.proj (convKer κ))
        (DriftTorus.spinGram q) := by
    have he := row_norm_quad (Matrix.of I.rows) (fun x => pathFineSpin I φ x g)
    rw [D.kinetic] at he
    have hg : (fun x y => inner ℝ (pathFineSpin I φ x g) (pathFineSpin I φ y g)) =
        DriftTorus.spinGram q := by
      funext x y
      rw [hq' x,hq' y]
      rfl
    rw [hg] at he
    simpa only [fieldApply,pathApply,tsum_fintype,Matrix.of_apply] using he
  have hobs : (∑ y, ‖pathOut φ y g - pathBlockDir I φ y g‖^2)/2 =
      driftChartDiscrepancy (Matrix.of I.ops.avg) (g • u) (g • v) := by
    have hb (y : Y) : pathBlockDir I φ y g =
        ‖∑ x, I.ops.avg y x • driftChart (g • u x)‖⁻¹ •
          ∑ x, I.ops.avg y x • driftChart (g • u x) := by
      unfold pathBlockDir pathBlockMean pathApply
      simp only [tsum_fintype, hq, sub_sub_cancel, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    simp only [driftChartDiscrepancy, path_out_chart v Z g, hb,
      Matrix.of_apply, Pi.smul_apply]
  have hE : (∑ r : RowOf (Site s s),
      ‖pathApply I.rows (pathFineSpin I φ) r g‖^2)/2 +
      (∑ y, oldPath I φ y g) = driftFormalEnergy I.fine I.sym κ I.poly q (g^2) := by
    rw [hkin, old_path_energy I φ q g hq']
    rfl
  have hquad := radialEnergy_chart hκ ha u (g^2) g hu
  have hs := radialEnergy_eq_scaled (Periods.square s s) κ I.poly u 1 (g^2)
  rw [one_mul] at hs
  rw [hs] at hquad
  have he : driftFormalEnergy I.fine I.sym κ I.poly q (g^2) =
      g^2 * scaledEnergy I.fine κ I.poly u 1 (g^2) := by
    rw [hP,hSym]
    exact hquad
  have ho := observation_chart_exact (Matrix.of I.ops.avg)
    (fun y => by simpa [tsum_fintype] using (D.mass.avg y).tsum_eq) u v g hu hv hmean
  unfold finePhysical commonCost
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,add_div]
  rw [hobs]
  calc
    _ = driftFormalEnergy I.fine I.sym κ I.poly q (g^2) +
        driftChartDiscrepancy (Matrix.of I.ops.avg) (g • u) (g • v) := by linarith [hE]
    _ = _ := by rw [he,ho]; ring

end

end SigmaModel.DriftFoldedJets
