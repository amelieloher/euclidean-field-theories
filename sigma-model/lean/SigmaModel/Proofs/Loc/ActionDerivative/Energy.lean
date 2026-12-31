module

public import SigmaModel.Proofs.Loc.ActionDerivative.Output
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The ambient nearest-neighbor energy used by `LocActionDerivative` (L2742, L2760). -/

@[expose] public section

namespace SigmaModel.LocDerivative

open scoped RealInnerProductSpace

noncomputable section

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {n : ℕ}

def ambientEnergy (π : Bg.Lattice →+ G) (b : ℝ) (v : G → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ x : G, b * (1 - inner ℝ (v x) (v (x + π (Bg.latticeStep i))))

theorem ambientEnergy_smooth (π : Bg.Lattice →+ G) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientEnergy (n := n) π b) := by
  unfold ambientEnergy
  refine ContDiff.sum fun i _ => ContDiff.sum fun x _ => ?_
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun v : G → Amb n => v x) := by fun_prop
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun v : G → Amb n => v (x + π (Bg.latticeStep i))) := by
    fun_prop
  exact contDiff_const.mul (contDiff_const.sub (hx.inner ℝ hy))

theorem ambientEnergy_eq (π : Bg.Lattice →+ G) (b : ℝ) (q : Config G n) :
    ambientEnergy π b (Bg.ambientConfig q) = periodEnergy π b q := by
  unfold ambientEnergy periodEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Bg.ambientConfig, norm_sub_sq_real]
  simp
  ring

theorem touched_card {G : Type u} [DecidableEq G] (w : LocWord G n) :
    (w.map Prod.fst).toFinset.card ≤ w.length := by
  simpa using (List.toFinset_card_le (w.map Prod.fst))

end

end SigmaModel.LocDerivative
