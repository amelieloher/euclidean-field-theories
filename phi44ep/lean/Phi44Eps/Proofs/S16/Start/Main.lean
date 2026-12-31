module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The observation start length

Paper lines 5975–5978, using (e.crit.ginv) and its consequence at line 2618.
-/

public section

open Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- The critical coupling is at most `gbar` above the observation start length. -/
theorem obsStartLength : Phi44Eps.ObsStartLength.Stmt := by
  obtain ⟨Cw, ⟨_, hcritical⟩, ⟨_, _, B, hsize⟩⟩ :=
    (criticalMassFlowCritical.and couplingSize).exists
  obtain ⟨δ, hδ⟩ := Eventually.exists (hcritical.and hsize)
  obtain ⟨gw, hgw⟩ := hδ.exists
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hgw, eventually_gt_atTop (0 : ℝ)] with Rstar hRstar hpos
  obtain ⟨⟨ε₁, hε₁, H₁⟩, ⟨_, ε₂, hε₂, H₂⟩⟩ := hRstar
  refine ⟨min ε₁ ε₂ / 2, by positivity, ?_⟩
  intro ε g gbar hε hεstar hg hbar _ hsmall R hR
  have hhalf : min ε₁ ε₂ / 2 < min ε₁ ε₂ := by
    have := lt_min hε₁ hε₂
    linarith
  have he₁ := (hεstar.trans_lt hhalf).trans_le (min_le_left _ _)
  have he₂ := (hεstar.trans_lt hhalf).trans_le (min_le_right _ _)
  obtain ⟨_, hferro, hweak, _, _⟩ := H₁ ε hε.le he₁ g hg
  have hexp : 1 ≤ Real.exp (C / gbar) := Real.one_le_exp (by positivity)
  have hR₀ : Rstar ≤ R := by
    calc Rstar = Rstar * 1 := (mul_one _).symm
      _ ≤ Rstar * Real.exp (C / gbar) := mul_le_mul_of_nonneg_left hexp hpos.le
      _ ≤ R := hR
  have hT : C / gbar ≤ Real.log (R / Rstar) := by
    apply (Real.le_log_iff_exp_le (div_pos (hpos.trans_le hR₀) hpos)).2
    exact (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hR)
  have hTpos : 0 < Real.log (R / Rstar) := (div_pos hC hbar).trans_le hT
  have hinv : 1 / (1 + Real.log (R / Rstar)) ≤ gbar / C := by
    apply (div_le_div_iff₀ (by positivity) hC).2
    have h := (div_le_iff₀ hbar).1 hT
    linarith
  obtain ⟨_, _, _, hbound⟩ := H₂ ε hε.le he₂ g _ hferro R hR₀
    (hweak.mono Set.Icc_subset_Ici_self)
  calc runningCoupling ε g (criticalMass ε g) R ≤
        B * max ε (1 / (1 + Real.log (R / Rstar))) := hbound
    _ ≤ C * max ε (1 / (1 + Real.log (R / Rstar))) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hε.le.trans (le_max_left _ _))
    _ ≤ C * (gbar / C) := mul_le_mul_of_nonneg_left (max_le hsmall hinv) hC.le
    _ = gbar := by rw [mul_div_cancel₀ _ hC.ne']

end Phi44Eps.Proofs
