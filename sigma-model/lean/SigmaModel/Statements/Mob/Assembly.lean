module

public import SigmaModel.Statements.Mob.Response

/-!
# Assembly of Theorem D

t.mob (L426–L433) follows from t.mob/i–iii (L5564–L5697).
The response is bounded on both sides before adding the zero-momentum mobility error.
-/

@[expose] public section

namespace SigmaModel

/-- Theorem D with the constants synchronized across its three estimates. -/
theorem mobAssembly (hLocalLower : MobConditionalLower.Stmt)
    (hLower : MobResponseLower.Stmt) (hCutoffUpper : MobCutoffUpper.Stmt)
    (hUpper : MobResponseUpper.Stmt) (hZero : MobZeroMomentum.Stmt) : TheoremD.Stmt := by
  intro n hn
  obtain ⟨Ll, hl⟩ := hLower hLocalLower n hn
  obtain ⟨Lu, hu⟩ := hUpper hCutoffUpper n hn
  obtain ⟨Lz, hz⟩ := hZero hLocalLower hLower hCutoffUpper hUpper n hn
  refine ⟨max Ll (max Lu Lz), ?_⟩
  intro L hL hdy
  obtain ⟨Hl, hl⟩ := hl L ((le_max_left ..).trans hL) hdy
  obtain ⟨Hu, hu⟩ := hu L ((le_max_of_le_right (le_max_left Lu Lz)).trans hL) hdy
  obtain ⟨Hz, hz⟩ := hz L ((le_max_of_le_right (le_max_right Lu Lz)).trans hL) hdy
  refine ⟨max Hl (max Hu Hz), ?_⟩
  intro H hH
  obtain ⟨ml, hml, hl⟩ := hl H ((le_max_left ..).trans hH)
  obtain ⟨mu, _, hu⟩ := hu H ((le_max_of_le_right (le_max_left Hu Hz)).trans hH)
  obtain ⟨mz, _, hz⟩ := hz H ((le_max_of_le_right (le_max_right Hu Hz)).trans hH)
  refine ⟨max ml (max mu mz), hml.trans (le_max_left ..), ?_⟩
  intro m hm
  obtain ⟨Cl, Bl, _, hBl, hl⟩ := hl m ((le_max_left ..).trans hm)
  obtain ⟨Cu, Bu, _, _, hu⟩ := hu m ((le_max_of_le_right (le_max_left mu mz)).trans hm)
  obtain ⟨Cz, Bz, _, _, hz⟩ := hz m ((le_max_of_le_right (le_max_right mu mz)).trans hm)
  refine ⟨max Cl Cu + Cz, max Bl (max Bu Bz), hBl.trans (le_max_left ..), ?_⟩
  intro β hβ R _ hR r hr hrN B hB hcut k
  have lower := hl β hβ R hR r hr hrN B hB ((le_max_left ..).trans hcut) k
  have upper := hu β hβ R hR r hr hrN B hB
    ((le_max_of_le_right (le_max_left Bu Bz)).trans hcut) k
  have zero := hz β hβ R hR r hr hrN B hB
    ((le_max_of_le_right (le_max_right Bu Bz)).trans hcut) k
  have hε : 0 ≤ mobEpsilon B := Real.rpow_nonneg
    (zero_le_one.trans (hBl.trans ((le_max_left Bl (max Bu Bz)).trans hcut))) _
  have hlow := lower.trans (mul_le_mul_of_nonneg_right (le_max_left Cl Cu) hε)
  have hupp := upper.trans (mul_le_mul_of_nonneg_right (le_max_right Cl Cu) hε)
  have hAbs : |responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B -
      1 / (1 + r ^ 2 * torusSymbol k)| ≤ max Cl Cu * mobEpsilon B := by
    refine abs_le.mpr ⟨?_, hupp⟩
    linarith only [hlow]
  simpa only [add_mul, mobEpsilon] using add_le_add hAbs zero

end SigmaModel
