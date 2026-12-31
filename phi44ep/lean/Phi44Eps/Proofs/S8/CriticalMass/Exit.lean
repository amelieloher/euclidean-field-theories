module

public import Phi44Eps.Proofs.S8.CriticalMass.Level
public import Phi44Eps.Proofs.S8.CriticalMass.Rules
import Phi44Eps.Proofs.S8.CriticalMass.Ends
import Phi44Eps.Proofs.S8.CriticalMass.Strip

/-!
# A mass in the strip at all lengths, and exit lengths

Paper `paper/phi44eps.tex`, lines 2453–2461 and 2471, at fixed `ε` and `g`. The function `level` is continuous and crosses the ends of the strip outwards; `Strip.lean` gives a mass that keeps `y_R` in the strip, and for the other masses the
first length at an end of the strip.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CriticalMassFlow

/-- A function with a positive derivative is larger right after the point. -/
private theorem eventually_gt {f : ℝ → ℝ} {f' R : ℝ} (h : HasDerivAt f f' R) (hf : 0 < f') : ∀ᶠ S in 𝓝[>] R, f R < f S := by
  have h1 : Tendsto (slope f R) (𝓝[>] R) (𝓝 f') := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  filter_upwards [h1.eventually_const_lt hf, self_mem_nhdsWithin] with S hS hRS
  rw [slope_def_field] at hS
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hRS)).1 hS)

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

namespace Rules

theorem eps_mem (H : Rules K ε g) : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨H.eps_nonneg, H.eps_le.trans (by norm_num)⟩

theorem pos (H : Rules K ε g) (hR : K.Rstar ≤ R) : 0 < R := one_pos.trans_le (H.one_le.trans hR)

/-- The strip in terms of `level`. -/
theorem mem_iff (H : Rules K ε g) (hR : K.Rstar ≤ R) :
    level ε g lam R ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)) ↔ cutSusceptibility ε g lam R < ⊤ ∧ |runningMass ε g lam R - 1| ≤ K.δ :=
  mem_strip_iff H.eps_mem (H.pos hR) (H.delta_le.trans_lt (by norm_num)) H.delta_pos

/-- `y_R` leaves the strip through the upper end. -/
theorem up (H : Rules K ε g) (hgb : IsFerroParam g (-lam)) (hR : K.Rstar ≤ R)
    (hs : ∀ S ∈ Icc K.Rstar R, level ε g lam S ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ))) (h : level ε g lam R = ENNReal.ofReal (1 + K.δ)) :
    ∀ᶠ S in 𝓝[>] R, ENNReal.ofReal (1 + K.δ) < level ε g lam S := by
  have hδ := H.delta_pos
  have hy := (runningMass_eq_of_level H.eps_mem (H.pos hR) (by linarith) h).2
  obtain ⟨y', hd, hsign⟩ := H.exit lam hgb R hR (fun S hS => (H.mem_iff hS.1).1 (hs S hS)) (by rw [hy, add_sub_cancel_left, abs_of_pos hδ])
  rw [hy, add_sub_cancel_left] at hsign
  have h1 : 0 < y' := (mul_pos_iff_of_pos_left (H.pos hR)).1 ((mul_pos_iff_of_pos_left hδ).1 hsign)
  filter_upwards [eventually_gt hd h1, self_mem_nhdsWithin] with S hS hRS
  rw [hy] at hS
  have hS0 : 0 < runningMass ε g lam S := by linarith
  rw [level_eq H.eps_mem ((H.pos hR).trans hRS) (chi_lt_top_of_pos hS0)]
  exact (ENNReal.ofReal_lt_ofReal_iff hS0).2 hS

/-- `y_R` leaves the strip through the lower end. -/
theorem down (H : Rules K ε g) (hgb : IsFerroParam g (-lam)) (hR : K.Rstar ≤ R)
    (hs : ∀ S ∈ Icc K.Rstar R, level ε g lam S ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ))) (h : level ε g lam R = ENNReal.ofReal (1 - K.δ)) :
    ∀ᶠ S in 𝓝[>] R, level ε g lam S < ENNReal.ofReal (1 - K.δ) := by
  have hδ := H.delta_pos
  have hδ1 := H.delta_le
  have hy := (runningMass_eq_of_level H.eps_mem (H.pos hR) (by linarith) h).2
  have he : 1 - K.δ - 1 = -K.δ := by ring
  obtain ⟨y', hd, hsign⟩ := H.exit lam hgb R hR (fun S hS => (H.mem_iff hS.1).1 (hs S hS)) (by rw [hy, he, abs_neg, abs_of_pos hδ])
  rw [hy, he, neg_mul, ← mul_neg, ← mul_neg] at hsign
  have h1 : 0 < -y' := (mul_pos_iff_of_pos_left (H.pos hR)).1 ((mul_pos_iff_of_pos_left hδ).1 hsign)
  have hpos : ∀ᶠ S in 𝓝[>] R, 0 < runningMass ε g lam S :=
    (hd.continuousAt.eventually_const_lt (by rw [hy]; linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_gt hd.neg h1, hpos, self_mem_nhdsWithin] with S hS hS0 hRS
  simp only [Pi.neg_apply, hy] at hS
  rw [level_eq H.eps_mem ((H.pos hR).trans hRS) (chi_lt_top_of_pos hS0)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- `level` with the length cut off at `R_*` is continuous. -/
private theorem continuous_level (H : Rules K ε g) (s : Set ℝ) (hs : ∀ lam ∈ s, IsFerroParam g (-lam)) :
    Continuous fun q : s × ℝ => level ε g q.1.1 (max q.2 K.Rstar) := by
  have h1 : Continuous fun q : s × ℝ => ((q.1.1, max q.2 K.Rstar) : ℝ × ℝ) := by fun_prop
  exact (continuousOn_level H.eps_mem g).comp_continuous h1 fun q => ⟨hs _ q.1.2, H.pos (le_max_right _ _)⟩

/-- The level at `R_*` takes every positive value (lines 2453–2455). -/
private theorem exists_level_eq (H : Rules K ε g) {c : ℝ} (hc : 0 < c) : ∃ lam, IsFerroParam g (-lam) ∧ level ε g lam K.Rstar = ENNReal.ofReal c := by
  have hR := H.pos (le_refl K.Rstar)
  have hd := dMass_pos H.eps_mem hR
  obtain ⟨a, ha, h1⟩ := exists_le_chi H.eps_nonneg H.eps_le H.coupling hR (div_pos hc hd)
  obtain ⟨b, hb, h2⟩ := exists_susceptibility_le H.eps_mem H.coupling (div_pos hc hd)
  have he : ENNReal.ofReal (cutMass ε K.Rstar) * ENNReal.ofReal (c / cutMass ε K.Rstar) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul hd.le, mul_div_cancel₀ _ hd.ne']
  have h3 : ENNReal.ofReal c ≤ level ε g a K.Rstar := he.symm.trans_le (mul_le_mul_right h1 _)
  have h4 : level ε g b K.Rstar ≤ ENNReal.ofReal c :=
    (mul_le_mul_right ((chi_antitone H.eps_mem hR hb hb le_rfl).2.trans h2) _).trans_eq he
  have hcont : ContinuousOn (fun lam => level ε g lam K.Rstar) {lam : ℝ | IsFerroParam g (-lam)} :=
    (continuousOn_level H.eps_mem g).comp (f := fun lam : ℝ => (lam, K.Rstar)) (Continuous.prodMk_left K.Rstar).continuousOn fun lam hl => ⟨hl, hR⟩
  exact (ordConnected_masses g).isPreconnected.intermediate_value hb ha hcont ⟨h4, h3⟩

/-- **There is a mass for which `y_R` stays in the strip at all lengths** (lines 2453–2461). -/
theorem exists_inStrip (H : Rules K ε g) : ∃ lam, IsFerroParam g (-lam) ∧ InStrip K.δ ε g lam (Ici K.Rstar) := by
  have hδ := H.delta_pos
  have hδ1 := H.delta_le
  obtain ⟨a, ha, h1⟩ := H.exists_level_eq (c := 1 + K.δ) (by linarith)
  obtain ⟨b, hb, h2⟩ := H.exists_level_eq (c := 1 - K.δ) (by linarith)
  have hR := H.pos (le_refl K.Rstar)
  have hlt : ENNReal.ofReal (1 - K.δ) < ENNReal.ofReal (1 + K.δ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hab : a ≤ b := by
    by_contra! h
    exact absurd (level_antitone H.eps_mem hR hb ha h.le) (by rw [h1, h2]; exact hlt.not_ge)
  have hP (lam : ℝ) (hl : lam ∈ Icc a b) : IsFerroParam g (-lam) := (ordConnected_masses g).out ha hb hl
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hmax {S : ℝ} (hS : K.Rstar ≤ S) : max S K.Rstar = S := max_eq_left hS
  have hev (lam T : ℝ) (hT : K.Rstar ≤ T) {p : ℝ≥0∞ → Prop} (h : ∀ᶠ S in 𝓝[>] T, p (level ε g lam S)) : ∀ᶠ S in 𝓝[>] T, p (level ε g lam (max S K.Rstar)) := by
    filter_upwards [h, self_mem_nhdsWithin] with S hS hTS
    rwa [hmax (hT.trans (le_of_lt hTS))]
  obtain ⟨x, hx⟩ := exists_stay (X := Icc a b) (r₀ := K.Rstar) (Y := fun x S => level ε g x.1 (max S K.Rstar)) hlt (H.continuous_level _ hP)
    (fun x => by
      rw [max_self]
      exact ⟨h2 ▸ level_antitone H.eps_mem hR (hP _ x.2) hb x.2.2, h1 ▸ level_antitone H.eps_mem hR ha (hP _ x.2) x.2.1⟩)
    (fun x T hT hs h => hev x.1 T hT (p := (_ < ·)) (H.up (hP _ x.2) hT (fun S hS => by simpa only [hmax hS.1] using hs S hS) (by rwa [hmax hT] at h)))
    (fun x T hT hs h => hev x.1 T hT (p := (· < _)) (H.down (hP _ x.2) hT (fun S hS => by simpa only [hmax hS.1] using hs S hS) (by rwa [hmax hT] at h)))
    (x₁ := ⟨a, le_rfl, hab⟩) (x₂ := ⟨b, hab, le_rfl⟩) (by rwa [max_self]) (by rwa [max_self])
  refine ⟨x.1, hP _ x.2, fun S hS => (H.mem_iff hS).1 ?_⟩
  simpa only [hmax (mem_Ici.1 hS)] using hx S hS

/-- **The first length at an end of the strip**, for a law that starts in the strip and does not stay there. -/
theorem exists_exit (H : Rules K ε g) (hgb : IsFerroParam g (-lam)) (h0 : level ε g lam K.Rstar ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)))
    (hn : ¬InStrip K.δ ε g lam (Ici K.Rstar)) :
    ∃ R, IsLeast {S : ℝ | K.Rstar ≤ S ∧ |runningMass ε g lam S - 1| = K.δ} R ∧
      (∀ S ∈ Icc K.Rstar R, level ε g lam S ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ))) ∧ WeakOn K ε g lam (Icc K.Rstar R) ∧
      (level ε g lam R = ENNReal.ofReal (1 - K.δ) ∨ level ε g lam R = ENNReal.ofReal (1 + K.δ)) := by
  have hδ := H.delta_pos
  have hδ1 := H.delta_le
  have hmax {S : ℝ} (hS : K.Rstar ≤ S) : max S K.Rstar = S := max_eq_left hS
  have hc : Continuous fun S => level ε g lam (max S K.Rstar) :=
    (H.continuous_level {lam} (by rintro _ rfl; exact hgb)).comp (Continuous.prodMk_right (⟨lam, rfl⟩ : ({lam} : Set ℝ)))
  rcases stay_or_exit (r₀ := K.Rstar) hc (by rwa [max_self]) with h | ⟨R, hR, h1, h2, h3⟩
  · exact absurd (fun S hS => (H.mem_iff hS).1 (by simpa only [hmax (mem_Ici.1 hS)] using h S hS)) hn
  have h2' (S : ℝ) (hS : S ∈ Icc K.Rstar R) : level ε g lam S ∈ Icc (ENNReal.ofReal (1 - K.δ)) (ENNReal.ofReal (1 + K.δ)) := by
    simpa only [hmax hS.1] using h2 S hS
  simp only [hmax hR] at h3
  refine ⟨R, ⟨⟨hR, ?_⟩, fun S hS => ?_⟩, h2', H.weak lam hgb R hR fun S hS => (H.mem_iff hS.1).1 (h2' S hS), h3⟩
  · rcases h3 with h | h
    · rw [(runningMass_eq_of_level H.eps_mem (H.pos hR) (by linarith) h).2, show 1 - K.δ - 1 = -K.δ by ring, abs_neg, abs_of_pos hδ]
    · rw [(runningMass_eq_of_level H.eps_mem (H.pos hR) (by linarith) h).2, add_sub_cancel_left, abs_of_pos hδ]
  · by_contra! hlt
    have h4 := h1 S ⟨hS.1, hlt⟩
    rw [hmax hS.1, level_eq H.eps_mem (H.pos hS.1) ((H.mem_iff hS.1).1 (h2' S ⟨hS.1, hlt.le⟩)).1] at h4
    have h5 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h4.2
    have h6 := (ENNReal.ofReal_lt_ofReal_iff' .. ).1 h4.1
    exact absurd hS.2 (abs_lt.2 ⟨by linarith [h6.1], by linarith⟩).ne

end Rules

end Phi44Eps.Proofs.CriticalMassFlow
