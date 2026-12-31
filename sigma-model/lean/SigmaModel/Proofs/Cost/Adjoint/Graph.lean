module

public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import Mathlib.Tactic.Linarith

/-! Graph projection estimates for the slow tests in CostCopiedAdjoint (L4790–L4796, L4940).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.CostAdjoint

open FormCalc Bg

/-- The graph energy and the energy of the output of a resolvent are bounded by the data. -/
theorem slowTest_bounds {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Φ V Z : E) (D : F)
    (hΦ : Φ = V + Z) (hZ : ⟪V, Z⟫_ℝ = ‖D‖ ^ 2) :
    ‖V‖ ^ 2 + ‖D‖ ^ 2 ≤ ‖Φ‖ ^ 2 ∧ ‖D‖ ^ 2 + ‖Z‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
  have h : ‖Φ‖ ^ 2 = ‖V‖ ^ 2 + 2 * ‖D‖ ^ 2 + ‖Z‖ ^ 2 := by
    rw [hΦ, norm_add_sq_real, hZ]
  constructor <;> nlinarith [sq_nonneg ‖V‖, sq_nonneg ‖D‖, sq_nonneg ‖Z‖]

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

/-- Both test energies of a projected form are bounded by the norm of its input. -/
theorem projection_energy (w : ι → ℝ) (Φ : FormSp ℝ ν p)
    (hcomplex : ∀ V D, WithLp.toLp 2 (V, D) ∈ extGraph ℝ ν w p →
      WithLp.toLp 2 (D, 0) ∈ extGraph ℝ ν w (p + 1)) :
    let P := minPair (extGraph ℝ ν w p) Φ
    ‖P.fst‖ ^ 2 + ‖P.snd‖ ^ 2 ≤ ‖Φ‖ ^ 2 ∧
      hodgeEnergy w P.snd ≤ ENNReal.ofReal (‖Φ‖ ^ 2) := by
  intro P
  let G := extGraph ℝ ν w p
  have hp : P ∈ G := G.starProjection_apply_mem _
  have ha : GraphAdjoint G P.snd (Φ - P.fst) :=
    (MinPairResidual.proof ℝ _ _ G Φ).1.adj
  have he := ha P hp
  change ⟪Φ - P.fst, P.fst⟫_ℝ = ⟪P.snd, P.snd⟫_ℝ at he
  have hb := slowTest_bounds Φ P.fst (Φ - P.fst) P.snd
    (by abel) (by rw [real_inner_comm (Φ - P.fst) P.fst, he, real_inner_self_eq_norm_sq])
  refine ⟨hb.1, ?_⟩
  let J : WithLp 2 (FormSp ℝ ν (p + 1) × PairSp ℝ ν p) :=
    WithLp.toLp 2 (P.snd, WithLp.toLp 2 (Φ - P.fst, 0))
  have hj : J ∈ hodgeGraph ℝ ν w p := ⟨ha, hcomplex _ _ hp⟩
  unfold hodgeEnergy
  refine (iInf_le_of_le J (iInf_le_of_le hj (iInf_le_of_le rfl ?_)))
  apply ENNReal.ofReal_le_ofReal
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖P.snd‖ ^ 2 + (‖Φ - P.fst‖ ^ 2 + ‖(0 : FormSp ℝ ν (p + 1 + 1))‖ ^ 2) ≤ _
  simpa using hb.2

/-- Adjunction at unit speed paired against a graph at positive constant speed. -/
theorem adjoint_scaled_pairing [IsFiniteMeasure ν] {c : ℝ} (hc : c ≠ 0)
    (U V : FormSp ℝ ν p) (T D : FormSp ℝ ν (p + 1))
    (ha : GraphAdjoint (extGraph ℝ ν (fun _ => 1) p) T U)
    (hg : WithLp.toLp 2 (V, D) ∈ extGraph ℝ ν (fun _ => c) p) :
    ⟪V, U⟫_ℝ = c⁻¹ * ⟪D, T⟫_ℝ := by
  have hu : WithLp.toLp 2 (V, c⁻¹ • D) ∈ extGraph ℝ ν (fun _ => 1) p := by
    apply (Penalty.constSpeed_mem_iff c hc V _).2
    change WithLp.toLp 2 (V, c • (c⁻¹ • D)) ∈ _
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have he := ha _ hu
  change ⟪U, V⟫_ℝ = ⟪T, c⁻¹ • D⟫_ℝ at he
  rw [real_inner_comm U V, he]
  exact (real_inner_comm (c⁻¹ • D) T).trans (real_inner_smul_left D T c⁻¹)

end SigmaModel.CostAdjoint
