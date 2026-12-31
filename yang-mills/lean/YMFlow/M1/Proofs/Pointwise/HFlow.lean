module

public import YMFlow.M1.Proofs.Pointwise.HPack3
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.SUChart.SUChart01

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ}

/-- `exp(-H) = K₀ · G` for a probability space `α` and a family `W` of `SU(N)`-valued variables. -/
def EnergyRep {R : Type} [DecidableEq R] [Fintype (Link R)] (H : Field R (SU N) → ℝ) (γ : ℝ) : Prop :=
  ∃ (α : Type) (_ : MeasurableSpace α) (P : Measure α) (W : α → Link R → SU N) (K0 : ℝ),
    0 < K0 ∧ IsProbabilityMeasure P ∧
      AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P ∧
      ∀ V, Real.exp (-H V) = K0 * Lib.Haar.Gabs P γ W V

variable {ε : ℝ} {K : Construction N ε}

theorem aesm_Winv {Lc Lf : ℕ+} {μ : Measure (Field (Torus Lf) (SU N))}
    {Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N)}
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) :
    AEStronglyMeasurable (fun (x : Field (Torus Lf) (SU N) × Ω Lc) (e : Link (Torus Lc)) =>
      (((Q x.1 x.2 e)⁻¹ : SU N) : Lib.SUChart.Mat N)) (μ.prod (omegaLaw Lc)) := by
  have hW : Measurable fun x : Field (Torus Lf) (SU N) × Ω Lc => fun e => (Q x.1 x.2 e)⁻¹ :=
    measurable_pi_lambda _ fun e => ((measurable_pi_apply e).comp hQ).inv
  have hc : Continuous fun V : Link (Torus Lc) → SU N => fun e => ((V e : SU N) : Lib.SUChart.Mat N) :=
    continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)
  exact hc.comp_aestronglyMeasurable hW.aestronglyMeasurable

theorem energyRep_flow (hHaar : Facts.Haar.InvStmt N ∧ Facts.Haar.PosStmt N ∧ Facts.Haar.ChartStmt N)
    (hJ : Joint.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def (m + 1)) :
    EnergyRep (F.energyAt (m + 1) hm) (F.βs m) := by
  haveI := Lib.Gaussian.law_prob hJ F m hm.prev
  have key := Lib.Haar.energy_eq_Pointwise hHaar.1.2.1 hJ.1 hHaar.2.1 (F.side_succ hm) (K.Q (F.side_succ hm))
    (K.Q_meas _) (F.βs m) (F.law m hm.prev) (F.H m hm) (F.energy m hm)
  obtain ⟨hc, -⟩ := hJ.1 (F.βs m)
  refine ⟨_, _, (F.law m hm.prev).prod (omegaLaw (F.side (m + 1))),
    fun x e => (K.Q (F.side_succ hm) x.1 x.2 e)⁻¹,
    ((∫ W, Real.exp (-(F.βs m) * rho W) ∂haarSU N)⁻¹) ^ Fintype.card (Link (Torus (F.side (m + 1)))),
    pow_pos (inv_pos.2 hc) _, inferInstance, aesm_Winv (K.Q_meas _), fun V => key V⟩

end YMFlow.M1.Pointwise
