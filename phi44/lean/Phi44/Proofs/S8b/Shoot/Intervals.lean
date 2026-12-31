module

public import Phi44.Defs.S8b.Flow
public import Mathlib.Topology.Order.IntermediateValue

/-! The interval cut by two successive shooting walls (paper lines 2256–2260 and 2308). -/

namespace Phi44.Proofs

open Set

/-- A strictly increasing continuous coordinate cuts out an interior interval when
the two old endpoint values lie strictly beyond the new walls. -/
public theorem shooting_interval_cut {f : ℝ → ℝ} {a b L U : ℝ} (hab : a < b)
    (hLU : L < U) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (hL : f a < L) (hU : U < f b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      Icc a b ∩ f ⁻¹' Icc L U = Icc c d ∧
      StrictMonoOn f (Icc c d) ∧ f '' Icc c d = Icc L U := by
  have him := intermediate_value_Icc hab.le hf
  obtain ⟨c, hc, hfc⟩ := him (show L ∈ Icc (f a) (f b) from
    ⟨hL.le, (hLU.trans hU).le⟩)
  obtain ⟨d, hd, hfd⟩ := him (show U ∈ Icc (f a) (f b) from
    ⟨(hL.trans hLU).le, hU.le⟩)
  have hac : a < c := hc.1.lt_of_ne (by
    intro he
    exact hL.ne (he ▸ hfc))
  have hdb : d < b := hd.2.lt_of_ne (by
    intro he
    exact hU.ne (he ▸ hfd.symm))
  have hcd : c < d := by
    by_contra! hdc
    have := hm.monotoneOn hd hc hdc
    rw [hfd, hfc] at this
    exact hLU.not_ge this
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hcut : Icc a b ∩ f ⁻¹' Icc L U = Icc c d := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      change L ≤ f x ∧ f x ≤ U at hfx
      refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
      · exact (hm hx hc h).not_ge (hfc ▸ hfx.1)
      · exact (hm hd hx h).not_ge (hfd ▸ hfx.2)
    · intro hx
      exact ⟨hsub hx, ⟨hfc ▸ hm.monotoneOn hc (hsub hx) hx.1,
        hfd ▸ hm.monotoneOn (hsub hx) hd hx.2⟩⟩
  refine ⟨c, d, hac, hcd, hdb, hcut, hm.mono hsub, ?_⟩
  rw [← hfc, ← hfd]
  exact (hf.mono hsub).image_Icc_of_monotoneOn hcd.le (hm.mono hsub).monotoneOn

end Phi44.Proofs
