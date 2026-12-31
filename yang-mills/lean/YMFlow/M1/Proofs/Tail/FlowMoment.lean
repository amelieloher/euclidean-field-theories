module

public import YMFlow.M1.Proofs.Tail.Moment
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# (e.moment) for the flow (helper of Tail, Step 1)

The law of `U_m` has the density `e^{-H_m}` (for `m = 0` the tilted Wilson law), it is a probability
measure (Statement 2.14), and `H_m` is admissible with coefficient `β_m` (the data `F.adm m hm`), so
`moment_core` applies with constants of the construction only.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem law_density (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m),
    F.law m hm = (haarField (F.side m)).withDensity
      fun U => ENNReal.ofReal (Real.exp (-(F.energyAt m hm U)))
  | 0, _ => by
      show wilsonLaw _ _ = _
      haveI := isProbabilityMeasure_haarField N (F.side 0)
      have hZ : 0 < ∫ V : Field (Torus (F.side 0)) (SU N),
          Real.exp (-(F.βs 0 * wilsonAction V)) ∂haarField (F.side 0) :=
        integral_exp_pos (integrable_wilsonWeight N _ _)
      unfold wilsonLaw Measure.tilted
      congr 1
      funext U
      congr 1
      show _ = Real.exp (-(wilsonEnergy _ _ U))
      rw [wilsonEnergy, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hZ,
        div_eq_mul_inv]
  | m + 1, hm => (F.energy m hm).2

/-- (e.moment) with one constant for all flows and levels. -/
theorem flow_moment (hInv : _root_.YMFlow.Facts.Haar.InvStmt N) (hSU : _root_.YMFlow.Facts.SU.Stmt N)
    (hJ : _root_.YMFlow.Joint.Stmt N ε K) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      ∫⁻ U, ENNReal.ofReal (Real.exp (K.c / 2 * F.βs m * psum (F.tau m hm) U)) ∂(F.law m hm) ≤
        ENNReal.ofReal (Real.exp (C₁ * (Fintype.card (Pt (Torus (F.side m))) : ℝ) *
          Real.log (F.βs m))) := by
  have hN2 := K.two_le_N
  obtain ⟨hprod, -, hinvabs, -, ⟨Clog, hClog, hlog⟩, -, cs, hcs, -, hball⟩ := hSU hN2
  refine ⟨momC K.c (K.Cj 2) Clog cs (N ^ 2 - 1), momC_nonneg _ _ _ _ _, fun F m hm => ?_⟩
  haveI := Lib.Gaussian.law_prob hJ F m hm
  exact moment_core (F.adm m hm) (by omega) hprod hinvabs hClog.le hlog hcs hball hInv.2.2
    (K.Cj_pos 0).le (K.Cj_pos 2).le (F.law m hm) (law_density F m hm)

end YMFlow.M1.Tail
