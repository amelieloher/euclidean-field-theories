module

public import SigmaModel.Statements.Exp.Prediction

/-!
# Quadratic branch and addition of jets
For BondTermsSmall and TermsSmall (L1352–L1355, L1407–L1416).
-/

public section

namespace SigmaModel.BondTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem quad_C (B : Finset G') (q : Config G n) (V : Config G' n)
    (f : X.T'.bondsIn B) : (X.quad B q V).C f = 0 := by
  simp [EnergyData.C, EnergyData.Long, StepOn.quad, StepOn.energyIn]

theorem quad_zeta (B : Finset G') (q : Config G n) (V : Config G' n)
    (r : Fin 2 × X.T'.bondsIn B) : (X.quad B q V).ζ r = (X.quad B q V).X' r := by
  by_cases h : r.1 = 0 <;>
    simp [EnergyData.ζ, EnergyData.X', EnergyData.Long, StepOn.quad, StepOn.energyIn, h]

section Jets

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {u a b : ℝ} {V : Config I n} {f g : Config I n → E}

theorem jet_mono (hf : JetAt r u f V a) (hab : a ≤ b) : JetAt r u f V b :=
  ⟨hf.1, fun j hj A hA => (hf.2 j hj A hA).trans hab⟩

theorem jet_add (hf : JetAt r u f V a) (hg : JetAt r u g V b) :
    JetAt r u (fun W => f W + g W) V (a + b) := by
  refine ⟨fun j A => (hf.1 j A).add (hg.1 j A), fun j hj A hA => ?_⟩
  rw [show (fun z => f (rotateSpins A z V) + g (rotateSpins A z V)) =
    (fun z => f (rotateSpins A z V)) + (fun z => g (rotateSpins A z V)) by rfl]
  rw [iteratedFDeriv_add_apply ((hf.1 j A).of_le (by exact_mod_cast hj))
    ((hg.1 j A).of_le (by exact_mod_cast hj))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj A hA) (hg.2 j hj A hA))

theorem jet_zero : JetAt r u (fun _ : Config I n => (0 : E)) V 0 := by
  refine ⟨fun _ _ => contDiffAt_const, fun j _ A _ => ?_⟩
  cases j with
  | zero => simp
  | succ j => simp

theorem jet_sum {J : Type} (S : Finset J) (f : J → Config I n → E) (a : J → ℝ)
    (hf : ∀ j ∈ S, JetAt r u (f j) V (a j)) :
    JetAt r u (fun W => ∑ j ∈ S, f j W) V (∑ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (jet_zero (r := r) (u := u) (V := V) (E := E))
  | insert j S hj ih =>
    simpa only [Finset.sum_insert hj] using
      jet_add (hf j (Finset.mem_insert_self j S))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Jets

end SigmaModel.BondTerms
