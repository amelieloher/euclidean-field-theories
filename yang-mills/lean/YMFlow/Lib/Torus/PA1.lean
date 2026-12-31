module

public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Torus.PA1

Library subject `Torus`: shared declarations, moved here unchanged except for their
namespace. Source:

- `YMFlow.M1.Proofs.Plaquette.Gamma`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow

theorem tsum_curlTest_mul (p : Plaq ℤ) (g : Link ℤ → ℝ) :
    ∑' e, curlTest p e * g e = ∑ s : Fin 4, plaqSign s * g (p.links s) := by
  have h : ∀ e, curlTest p e * g e =
      ∑ s : Fin 4, if e = p.links s then plaqSign s * g (p.links s) else 0 := by
    intro e
    rw [curlTest_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : p.links s = e
    · subst hs; simp
    · rw [if_neg hs, if_neg (Ne.symm hs), zero_mul]
  simp_rw [h]
  rw [Summable.tsum_finsetSum fun s _ => (hasSum_ite_eq _ _).summable]
  simp_rw [tsum_ite_eq]

theorem curlTest_support (p : Plaq ℤ) (e : Link ℤ) (he : e ∉ Finset.univ.image p.links) :
    curlTest p e = 0 := by
  rw [curlTest_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg]
  exact fun h => he (Finset.mem_image.2 ⟨s, Finset.mem_univ _, h⟩)

end YMFlow.Lib.Torus
