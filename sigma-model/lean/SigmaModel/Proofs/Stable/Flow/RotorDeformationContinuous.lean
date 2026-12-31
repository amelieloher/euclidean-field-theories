module

public import SigmaModel.Statements.Stable.Flow

/-!
# Locally uniform convergence of rotor deformations

Proves `RotorDeformationContinuous.Stmt` for the deformation at L6418,
as used at L6426 and L6491.
-/

public section

open Filter MvPolynomial
open scoped Topology

namespace SigmaModel

namespace RotorDeformationContinuous

private theorem continuous_aeval {σ : Type*} (q : MvPolynomial σ ℝ) :
    Continuous fun z : σ → ℂ => aeval z q := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C] using continuous_const (y := algebraMap ℝ ℂ c)
  | add q r hq hr => simpa only [map_add] using hq.fun_add hr
  | mul_X q j hq => simpa only [map_mul, aeval_X] using hq.fun_mul (continuous_apply j)

private theorem continuous_aeval_linearCombination_pow {σ : Type*}
    (A B : Module.End ℝ (MvPolynomial σ ℝ)) (k : ℕ) (q : MvPolynomial σ ℝ) :
    Continuous fun x : (ℝ × ℝ) × (σ → ℂ) =>
      aeval x.2 (((x.1.1 • A + x.1.2 • B) ^ k) q) := by
  induction k generalizing q with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact (continuous_aeval q).comp continuous_snd
  | succ k ih =>
    simp only [pow_succ, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul]
    have hδ : Continuous (fun x : (ℝ × ℝ) × (σ → ℂ) => x.1.1) := continuous_fst.fst
    have ht : Continuous (fun x : (ℝ × ℝ) × (σ → ℂ) => x.1.2) := continuous_fst.snd
    exact (hδ.fun_smul (ih (A q))).fun_add (ht.fun_smul (ih (B q)))
private theorem continuous_aeval_deformation {V : Type*} [Fintype V] {d : ℕ}
    (g : SpinGraph V) (N : V → ℕ) :
    Continuous fun x : (ℝ × ℝ) × (V × Fin (d + 1) → ℂ) =>
      aeval x.2 (g.deformation N x.1.1 x.1.2) := by
  simp only [SpinGraph.deformation, rotorExpNeg, SpinGraph.deformationOp, map_sum, map_smul]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.fun_smul
      (continuous_aeval_linearCombination_pow (rotorAxisDeriv d ^ 2) (g.bondOp d) k
        (rotorProduct N))

end RotorDeformationContinuous

theorem RotorDeformationContinuous.proof : RotorDeformationContinuous.Stmt := by
  intro d V _ g N p
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let F : (ℝ × ℝ) × (V × Fin (d + 1) → ℂ) → ℂ :=
    fun x => aeval x.2 (g.deformation N x.1.1 x.1.2)
  have hF : Continuous F := RotorDeformationContinuous.continuous_aeval_deformation g N
  have hFixed : Continuous fun x : (ℝ × ℝ) × (V × Fin (d + 1) → ℂ) => F (p, x.2) :=
    hF.comp (continuous_const.prodMk continuous_snd)
  rw [← nhds_prod_eq]
  exact ((hFixed.prodMk hF).tendsto (p, z)).mono_right (nhds_le_uniformity (F (p, z)))

end SigmaModel
