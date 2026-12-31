module

public import Phi44Eps.Defs.Core.Cumulant
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Permutations of the sites that preserve the couplings (paper, line 1174)

A permutation of the sites that preserves `J` preserves the law of the signs. So the two-point function and the fourth cumulant are invariant.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.SignsLower

open Signs

variable {V : Type*} [Fintype V] {J : Matrix V V ℝ} {τ : Equiv.Perm V}

private theorem signWeight_comp (h : ∀ a b, J (τ a) (τ b) = J a b) (s : V → ℤˣ) : signWeight 1 J 0 (s ∘ τ) = signWeight 1 J 0 s := by
  have key : ∑ x, ∑ y, J x y * signField 1 (s ∘ τ) x * signField 1 (s ∘ τ) y = ∑ x, ∑ y, J x y * signField 1 s x * signField 1 s y := by
    refine Fintype.sum_equiv τ _ _ fun x => Fintype.sum_equiv τ _ _ fun y => ?_
    rw [h]
    rfl
  simp only [signWeight, ferroExponent, key, Pi.zero_apply, zero_mul]

theorem ferroExpect_comp (h : ∀ a b, J (τ a) (τ b) = J a b) (F : (V → ℝ) → ℝ) :
    ferroExpect ⊤ 1 J 0 (fun σ => F (σ ∘ τ)) = ferroExpect ⊤ 1 J 0 F := by
  classical
  rw [ferroExpect_top, ferroExpect_top]
  congr 1
  refine Fintype.sum_equiv (τ.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun s => ?_
  have hs : τ.symm.arrowCongr (Equiv.refl ℤˣ) s = s ∘ τ := rfl
  rw [hs, signWeight_comp h]
  rfl

theorem signTwoPoint_perm (h : ∀ a b, J (τ a) (τ b) = J a b) (u v : V) : signTwoPoint J (τ u) (τ v) = signTwoPoint J u v :=
  ferroExpect_comp h fun σ => σ u * σ v

theorem signedCumulant_perm (h : ∀ a b, J (τ a) (τ b) = J a b) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → V) :
    signedCumulant (signLaw J) (fun i => τ (x i)) = signedCumulant (signLaw J) x := by
  rw [signedCumulant, signedCumulant, jointCumulant, jointCumulant]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  congr 1
  exact prod_congr rfl fun Q _ => ferroExpect_comp h fun σ => ∏ i ∈ Q, σ (x i)

/-- Sums over the last site do not depend on the first one. -/
theorem sum_signTwoPoint_eq (hT : HasTransitiveSymmetry J) (f : ℝ → ℝ) (u u' : V) :
    ∑ v, f (signTwoPoint J u' v) = ∑ v, f (signTwoPoint J u v) := by
  obtain ⟨τ, rfl, h⟩ := hT u u'
  exact (Fintype.sum_equiv τ _ _ fun v => by rw [signTwoPoint_perm h]).symm

/-- The sum of the fourth cumulant over the last three sites does not depend on the first one. -/
theorem sum_signedCumulant_eq (hT : HasTransitiveSymmetry J) (u u' : V) :
    ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw J) ![u', v₂, v₃, v₄] = ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw J) ![u, v₂, v₃, v₄] := by
  obtain ⟨τ, rfl, h⟩ := hT u u'
  refine (Fintype.sum_equiv τ _ _ fun a => Fintype.sum_equiv τ _ _ fun b => Fintype.sum_equiv τ _ _ fun c => ?_).symm
  rw [← signedCumulant_perm h]
  congr 1
  funext i
  fin_cases i <;> rfl

end Phi44Eps.Proofs.SignsLower
