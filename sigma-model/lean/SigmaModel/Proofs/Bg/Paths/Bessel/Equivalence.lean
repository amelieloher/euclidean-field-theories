module

public import SigmaModel.Proofs.Bg.Paths.Bessel.Operators
public import SigmaModel.Proofs.Bg.Paths.Bessel.Compatibility

/-!
# Local equivalence of periodic and planar Bessel norms

The comparison transfers the periodic norms of L8245–L8249 to the planar
space in L522 and the local path topology of L8308–L8313.


-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace SigmaModel.Bg

private theorem fixedCutoff {n : ℕ} {K O : Set (Amb 2)} (hKO : K ⊆ O) (hO : IsOpen O)
    {χ : 𝓢(Amb 2, ℂ)} (hone : Set.EqOn χ (fun _ => 1) O)
    {u : 𝓢'(Amb 2, EuclideanSpace ℂ (Fin n))}
    (hu : Distribution.IsVanishingOn (fun g : 𝓢(Amb 2, ℂ) => u g) Kᶜ)
    (g : 𝓢(Amb 2, ℂ)) :
    u (SchwartzMap.smulLeftCLM ℂ (fun x => χ x * χ x) g) = u g := by
  let f := SchwartzMap.smulLeftCLM ℂ (fun x => χ x * χ x) g - g
  have hf : tsupport f ⊆ Oᶜ := by
    apply closure_minimal _ hO.isClosed_compl
    intro x hx hxo
    apply hx
    change (SchwartzMap.smulLeftCLM ℂ (fun y => χ y * χ y) g) x - g x = 0
    have hg : (fun y => χ y * χ y).HasTemperateGrowth :=
      χ.hasTemperateGrowth.mul χ.hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp [hone hxo]
  simpa [f, map_sub, sub_eq_zero] using hu f (hf.trans (Set.compl_subset_compl.mpr hKO))

theorem BesselLocalEquivalence.proof : BesselLocalEquivalence.Stmt := by
  intro n a L ε hL hε χ hc hs
  obtain ⟨R, hR⟩ := BesselPeriodize.proof n a L ε hL hε χ hc hs
  obtain ⟨S, hS⟩ := BesselLocalize.proof n a L ε hL hε χ hc hs
  refine ⟨max 1 ‖S‖, max 1 ‖R‖, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro K O hKO hO hone u hu
  have recover (z : FourierSpace n)
      (hz : ∀ k, z k = ((L ^ 2)⁻¹ * negativeWeight ε k) • u (cutoffSquareMode a L (-k) χ hc)) :
      (S z).toDistr = u := by
    apply ContinuousLinearMap.ext
    intro g
    exact (BesselLocalCompatibility.proof n a L ε hL hε χ χ hc hc hs hs S hS u z hz g).trans
      (fixedCutoff hKO hO hone hu g)
  constructor
  · constructor
    · rintro ⟨z, hz⟩
      exact ⟨S z, recover z hz⟩
    · rintro ⟨v, rfl⟩
      exact ⟨R v, hR v⟩
  · intro z v hz hv
    have hVz : S z = v := BesselPotentialSpace.ext ((recover z hz).trans hv.symm)
    have hRz : R v = z := by
      apply Subtype.ext
      funext k
      rw [hR, hv, hz]
    constructor
    · rw [← hVz]
      exact (S.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    · rw [← hRz]
      exact (R.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))


end SigmaModel.Bg
