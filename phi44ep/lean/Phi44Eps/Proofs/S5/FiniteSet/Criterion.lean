module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone

/-!
# Lemma 5.7(i): a test in a finite set

Paper `paper/phi44eps.tex`, lines 990–1012. The bound holds on every torus into which `Λ` embeds (`FiniteSet.torus_sum_le`). "It passes to `ℤ³`, since the free law in a finite set has a weaker
interaction than a large torus": for finite sets `F` and `Λ'` a large torus contains `Λ ∪ Λ' ∪ F` in its cube, where the periodic distance to the origin is `|x|`; then `Λ' ↑ ℤ³`, and then `F ↑ ℤ³`.

* `finiteSetTestCriterion`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- **Lemma 5.7(i)** (`l.ferro.test`, line 990). -/
theorem finiteSetTestCriterion : Phi44Eps.FiniteSetTest.partCriterion.Stmt := by
  classical
  intro ε hε g lam R hgb hR Λ s h0 hs w ρ S hρ
  obtain ⟨hJ, -, -⟩ := (interactionIncreases ε hε lam).1 R hR
  refine ⟨(freeStateLimit g (-lam) _ hgb hJ).1, ?_, fun N _ hN => FiniteSet.torus_sum_le hε hgb hR h0 hs hN hρ⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hlim : Tendsto (fun Λ' : Finset Site => ∑ x ∈ F, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ') x) * ENNReal.ofReal (w x)) atTop
      (𝓝 (∑ x ∈ F, ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x) * ENNReal.ofReal (w x))) := by
    refine tendsto_finsetSum _ fun x _ => ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.continuous_ofReal.tendsto _).comp (FreeInequalities.tendsto_pairMoment hgb hJ 0 x)
  refine le_of_tendsto' hlim fun Λ' => ?_
  obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box (Λ ∪ Λ' ∪ F)
  have hcube : ∀ x ∈ Λ ∪ Λ' ∪ F, InTorusCube (2 * n + 1) x := fun x hx => FiniteSet.inTorusCube_of_mem_box le_rfl (hn hx)
  have hΛ : EmbedsInTorus (2 * n + 1) Λ := FiniteSet.embedsInTorus_of_cube fun x hx => hcube x (by simp [hx])
  have hΛ' : EmbedsInTorus (2 * n + 1) Λ' := FiniteSet.embedsInTorus_of_cube fun x hx => hcube x (by simp [hx])
  have hF : EmbedsInTorus (2 * n + 1) F := FiniteSet.embedsInTorus_of_cube fun x hx => hcube x (by simp [hx])
  refine le_trans ?_ (FiniteSet.torus_sum_le hε hgb hR h0 hs hΛ hρ)
  refine le_trans (sum_le_sum fun x hx => ?_) ((sum_image (f := fun x : TorusSite (2 * n + 1) =>
    ENNReal.ofReal (twoPoint (torusCutLawTop (2 * n + 1) ε g lam R 0) x) * ENNReal.ofReal (Real.exp (s * torusNorm x))) hF).ge.trans
      (sum_le_univ_sum_of_nonneg fun _ => zero_le))
  rw [FiniteSet.torusNorm_of_cube (hcube x (by simp [hx]))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 := (freeLawBelowTorus ε hε g lam R hgb hR Λ' (2 * n + 1) hΛ').1 2 ![0, x]
  rw [spinMoment_pair, spinMoment_pair] at h1
  have h2 : pairMoment (torusCutLawTop (2 * n + 1) ε g lam R 0) (torusProj (2 * n + 1) 0) (torusProj (2 * n + 1) x) =
      twoPoint (torusCutLawTop (2 * n + 1) ε g lam R 0) (torusProj (2 * n + 1) x) := by
    rw [FiniteSet.torusProj_zero]
    rfl
  exact h1.trans h2.le

end Phi44Eps.Proofs
