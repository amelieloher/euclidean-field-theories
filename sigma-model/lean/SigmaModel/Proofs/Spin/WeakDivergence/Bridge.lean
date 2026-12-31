module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Weak divergence and the spherical adjoint

SpinWeakToDivergence, L3308–L3317 and L7519–L7522.
-/

public section

open MeasureTheory

namespace SigmaModel

namespace SpinWeakDivergenceProof

open Classical in
private theorem differential_site {G : Type} [Fintype G] {n : ℕ}
    (g : SmoothFun G n) (q : Config G n) (x : G) (v : Amb n)
    (hv : inner ℝ (q x : Amb n) v = 0) :
    inner ℝ v (g.grad q x) =
      fderiv ℝ g.toFun (ambient q) (Pi.single x v) := by
  classical
  rw [real_inner_comm (g.grad q x) v, SmoothFun.grad]
  simp only [tang, inner_sub_left, inner_smul_left, hv, mul_zero, sub_zero]
  have hs : (Pi.single x v : G → Amb n) = ∑ i, v i • Pi.single x (basisVec i) := by
    conv_lhs => rw [← Bg.FormClasses.sum_smul_basisVec v]
    funext y
    by_cases hy : y = x
    · subst y
      simp
    · simp [Pi.single_eq_of_ne hy]
  rw [hs, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end SpinWeakDivergenceProof

/-- The C¹ weak identity restricts to the smooth tests of the fixed adjoint. -/
theorem SpinWeakToDivergence.proof : SpinWeakToDivergence.Stmt := by
  classical
  intro G _ n μ U f h hf hU
  refine ⟨⟨hU, h.2.2.1⟩, hf, fun g => ?_⟩
  have hc : SpinCOne g.toFun :=
    ⟨Set.univ, isOpen_univ,
      (g.smooth.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))).contDiffOn,
      fun _ => Set.mem_univ _⟩
  have he := (h.2.2.2 g.toFun hc).2.2
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with q
  change fderiv ℝ g.toFun (ambient q) (U q) = _
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : G => Amb n) (U q), map_sum]
  exact Finset.sum_congr rfl fun x _ =>
    (SpinWeakDivergenceProof.differential_site g q x (U q x) (h.2.2.1 q x)).symm

end SigmaModel
