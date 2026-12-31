module

public import Phi44Eps.Statements.S8.CriticalMass
import Phi44Eps.Proofs.S7.Uncut.Proof
import Phi44Eps.Proofs.S8.CriticalMass.Barrier
import Phi44Eps.Proofs.S8.CriticalMass.Exit
import Phi44Eps.Proofs.S8.CriticalMass.WellDefined
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The critical mass: Proposition 8.3

Paper `paper/phi44eps.tex`, line 2441 (`p.crit.flow`), proof at lines 2449–2478. At `λ_c` one has `χ = ∞`, so `y_R ≥ 1` at all lengths by Lemma 7.2. A mass `λ'` with `y_R` in the strip at all lengths has `χ = ∞`, so `λ' ≤ λ_c`; for all
masses between `λ'` and `λ_c` the number `y_R` lies between its values at these two, so they are in the strip, and `λ' = λ_c` by the growth of the insertion. Such a mass exists by the connectedness argument.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CriticalMassFlow

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `y_R ≥ 1` as long as `χ = ∞` (line 2473). -/
private theorem one_le_mass (hp : IsFlowParam ε g lam) (htop : susceptibility ε g lam 0 = ⊤) {R : ℝ} (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    1 ≤ runningMass ε g lam R := by
  by_contra! hy
  have h := (uncutSusceptibility ε g lam R hp hR hχ hy).2.2
  rw [htop, top_le_iff] at h
  exact ENNReal.ofReal_ne_top h

/-- `d_R → 0`. -/
private theorem tendsto_dMass (h0 : 0 ≤ ε) : Tendsto (cutMass ε) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_neg_atTop (y := alphaExp ε) (by unfold alphaExp; linarith)).div_const (Real.Gamma (1 - alphaExp ε / 2))
  rwa [zero_div] at h1

/-- `χ = ∞` if `y_R` is in the strip at all lengths (line 2463). -/
private theorem susceptibility_eq_top (H : Rules K ε g) (hgb : IsFerroParam g (-lam)) (hs : InStrip K.δ ε g lam (Ici K.Rstar)) : susceptibility ε g lam 0 = ⊤ := by
  by_contra hne
  set X := (susceptibility ε g lam 0).toReal with hX
  have h1 : Tendsto (fun R => cutMass ε R * X) atTop (𝓝 0) := by simpa only [zero_mul] using (tendsto_dMass H.eps_nonneg).mul_const X
  obtain ⟨R, h2, hR⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_ge_atTop K.Rstar)).exists
  have h3 : cutChi ε g lam R ≤ X := ENNReal.toReal_mono hne (chi_antitone H.eps_mem (H.pos hR) hgb hgb le_rfl).2
  have h4 : runningMass ε g lam R ≤ cutMass ε R * X := mul_le_mul_of_nonneg_left h3 (dMass_pos H.eps_mem (H.pos hR)).le
  have h5 := (abs_le.1 (hs R hR).2).1
  have h6 := H.delta_le
  linarith

/-- The critical mass at fixed `ε` and `g`: `y_R ≥ 1`, `χ_R < ∞`, the strip, and uniqueness. -/
private theorem critical (H : Rules K ε g) (W : CriticalObjectsWellDefined ε g) :
    IsFerroParam g (-criticalMass ε g) ∧ (∀ R, K.Rstar ≤ R → 1 ≤ runningMass ε g (criticalMass ε g) R) ∧ InStrip K.δ ε g (criticalMass ε g) (Ici K.Rstar) ∧
      ∀ lam, IsFerroParam g (-lam) → InStrip K.δ ε g lam (Ici K.Rstar) → lam = criticalMass ε g := by
  have hc : IsFerroParam g (-criticalMass ε g) := ⟨H.coupling, fun ht => neg_pos.2 (W.criticalIsingMass ht)⟩
  have htop : susceptibility ε g (criticalMass ε g) 0 = ⊤ :=
    not_lt_top_iff.1 fun h => lt_irrefl _ ((W.susceptibility_lt_top_iff _ W.criticalIsingMass).1 h)
  have hone (R : ℝ) (hR : K.Rstar ≤ R) : 1 ≤ runningMass ε g (criticalMass ε g) R :=
    one_le_mass ⟨H.eps_nonneg, H.eps_le, hc⟩ htop (H.pos hR) (W.cutSusceptibility_lt_top R (H.pos hR))
  have huniq (lam : ℝ) (hgb : IsFerroParam g (-lam)) (hs : InStrip K.δ ε g lam (Ici K.Rstar)) : lam = criticalMass ε g := by
    have hle : lam ≤ criticalMass ε g := by
      by_contra! hlt
      exact ((W.susceptibility_lt_top_iff lam fun ht => neg_pos.1 (hgb.2 ht)).2 hlt).ne (susceptibility_eq_top H hgb hs)
    refine hle.eq_of_not_lt (H.not_lt hgb hc fun l hl R hR => (H.mem_iff hR).1 ⟨?_, ?_⟩)
    · refine le_trans ?_ (level_antitone H.eps_mem (H.pos hR) ((ordConnected_masses g).out hgb hc hl) hc hl.2)
      rw [level_eq H.eps_mem (H.pos hR) (W.cutSusceptibility_lt_top R (H.pos hR))]
      exact ENNReal.ofReal_le_ofReal (by linarith [hone R hR, H.delta_pos])
    · exact (level_antitone H.eps_mem (H.pos hR) hgb ((ordConnected_masses g).out hgb hc hl) hl.1).trans ((H.mem_iff hR).2 (hs R hR)).2
  obtain ⟨lam, hgb, hs⟩ := H.exists_inStrip
  exact ⟨hc, hone, huniq lam hgb hs ▸ hs, huniq⟩

end CriticalMassFlow

open _root_.Phi44Eps.Proofs.CriticalMassFlow

/-- **Proposition 8.3(i), The critical mass** (`p.crit.flow`, line 2441). -/
theorem criticalMassFlowCritical : Phi44Eps.CriticalMassFlow.partCritical.Stmt := by
  filter_upwards [exists_rules, exists_mass_le] with Cw h1 ⟨C, h2⟩
  refine ⟨C, (h1.and h2).mono fun K _ ⟨⟨ε₁, hε₁, r1⟩, ε₂, hε₂, r2⟩ => ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hε g hg => ?_⟩⟩
  have H := r1 ε h0 (hε.trans_le (min_le_left _ _)) g hg
  have W := criticalObjectsWellDefined H.eps_nonneg H.eps_le hg
  obtain ⟨hc, hone, hs, huniq⟩ := critical H W
  have hw : WeakOn K ε g (criticalMass ε g) (Ici K.Rstar) := fun R hR => H.weak _ hc R hR (fun S hS => hs S hS.1) R ⟨hR, le_rfl⟩
  exact ⟨W, hc, hw, fun R hR => ⟨hone R hR, r2 ε h0 (hε.trans_le (min_le_right _ _)) g _ hc hw hone R hR⟩, huniq⟩

/-- **Proposition 8.3(ii), The critical mass** (`p.crit.flow`, line 2441). -/
theorem criticalMassFlowExit : Phi44Eps.CriticalMassFlow.partExit.Stmt := by
  filter_upwards [exists_rules] with Cw h1
  refine h1.mono fun K _ ⟨ε₁, hε₁, r1⟩ => ⟨ε₁, hε₁, fun ε h0 hε g hg => ?_⟩
  have H := r1 ε h0 hε g hg
  have W := criticalObjectsWellDefined H.eps_nonneg H.eps_le hg
  obtain ⟨hc, hone, hs, huniq⟩ := critical H W
  have hδ := H.delta_pos
  have hδ1 := H.delta_le
  have hR₀ := H.pos (le_refl K.Rstar)
  have hlt : ENNReal.ofReal (1 - K.δ) < ENNReal.ofReal (1 + K.δ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  refine ⟨W, fun lam hgb => ⟨fun hl hy => ?_, fun hl hχ hy => ?_⟩⟩
  · have hup (R : ℝ) (hR : K.Rstar ≤ R) : level ε g lam R ≤ ENNReal.ofReal (1 + K.δ) :=
      (level_antitone H.eps_mem (H.pos hR) hc hgb hl.le).trans ((H.mem_iff hR).2 (hs R hR)).2
    have hχ := chi_lt_top_of_pos (lt_of_lt_of_le (by linarith) hy)
    have hstart : level ε g lam K.Rstar ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)) :=
      ⟨by rw [level_eq H.eps_mem hR₀ hχ]; exact ENNReal.ofReal_le_ofReal hy, hup _ le_rfl⟩
    obtain ⟨R, hR, hin, hw, h | h⟩ := H.exists_exit hgb hstart fun hn => hl.ne' (huniq lam hgb hn)
    · exact ⟨R, hR, (runningMass_eq_of_level H.eps_mem (H.pos hR.1.1) (by linarith) h).2, hw⟩
    · obtain ⟨S, hS, hRS⟩ := ((H.up hgb hR.1.1 hin h).and self_mem_nhdsWithin).exists
      exact absurd (hup S (hR.1.1.trans (le_of_lt hRS))) hS.not_ge
  · have hlow (R : ℝ) (hR : K.Rstar ≤ R) : ENNReal.ofReal (1 - K.δ) < level ε g lam R := by
      refine lt_of_lt_of_le ?_ (level_antitone H.eps_mem (H.pos hR) hgb hc hl.le)
      rw [level_eq H.eps_mem (H.pos hR) (hs R hR).1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hone R hR])).2 (by linarith [hone R hR])
    have hstart : level ε g lam K.Rstar ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)) :=
      ⟨(hlow _ le_rfl).le, by rw [level_eq H.eps_mem hR₀ hχ]; exact ENNReal.ofReal_le_ofReal hy⟩
    obtain ⟨R, hR, -, hw, h | h⟩ := H.exists_exit hgb hstart fun hn => hl.ne (huniq lam hgb hn)
    · exact absurd h (hlow R hR.1.1).ne'
    · exact ⟨R, hR, (runningMass_eq_of_level H.eps_mem (H.pos hR.1.1) (by linarith) h).2, hw⟩

end Phi44Eps.Proofs
