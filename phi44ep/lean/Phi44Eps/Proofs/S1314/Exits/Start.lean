module

public import Phi44Eps.Statements.S1314.Exits
public import Phi44Eps.Proofs.S8.CriticalMass.Rules
import Phi44Eps.Proofs.S1314.MassDerivative.Main
import Phi44Eps.Proofs.S1314.MassDerivative.Start
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.CriticalMass.Exit
import Phi44Eps.Proofs.S8.CriticalMass.Level
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S8.Replica.FreeWords
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The laws near the critical mass at the length `R_*`

Paper `paper/phi44eps.tex`, line 4961. At `λ_c` one has `1 ≤ y_R ≤ 1 + δ/4`. By Lemma 13.4 at `R = R_*` the derivative of `log y_{R_*}(λ_t)` in `t` is bounded by a constant `B` as long as `y_{R_*}` is in the strip. The number
`y_{R_*}` is a continuous and decreasing function of the mass, so for `|t| ≤ t₀` it stays in the strip `|y - 1| ≤ δ/2` (`exists_start`). In the Ising model `b_c = G_{R_*}(0) ≥ c`, so `b_c - t > 0` for `|t| ≤ t₀`.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NearCriticalExit

open _root_.Phi44Eps.Proofs.CriticalMassFlow

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam R t₀ : ℝ}

/-- The factor `1 + g` in `λ_t = λ_c + (1+g) t` is at least one. -/
theorem exists_mass_factor (ε : ℝ) (g : ℝ≥0∞) : ∃ a : ℝ, 1 ≤ a ∧ (g = ⊤ → a = 1) ∧ ∀ t, nearCriticalMass ε g t = criticalMass ε g + a * t := by
  classical
  refine ⟨if g = ⊤ then 1 else 1 + g.toReal, ?_, fun h => by simp [h], fun t => by unfold nearCriticalMass; congr⟩
  split_ifs
  · exact le_rfl
  · exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem strictMono_mass (ε : ℝ) (g : ℝ≥0∞) : StrictMono (nearCriticalMass ε g) := by
  obtain ⟨a, ha, -, h⟩ := exists_mass_factor ε g
  intro s t hst
  rw [h, h]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hst (one_pos.trans_le ha)) _

theorem continuous_mass (ε : ℝ) (g : ℝ≥0∞) : Continuous (nearCriticalMass ε g) := by
  unfold nearCriticalMass
  fun_prop

/-- What is used about the laws with the masses `λ_t`, `|t| ≤ t₀`, at fixed `ε` and `g`. -/
structure Start (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (t₀ : ℝ) : Prop where
  rules : Rules K ε g
  /-- At the critical mass `1 ≤ y_R ≤ 1 + δ/4` for all `R ≥ R_*`. -/
  critical : ∀ R, K.Rstar ≤ R → cutSusceptibility ε g (criticalMass ε g) R < ⊤ ∧ 1 ≤ runningMass ε g (criticalMass ε g) R ∧ runningMass ε g (criticalMass ε g) R ≤ 1 + K.δ / 4
  ferro : ∀ t, |t| ≤ t₀ → IsFerroParam g (-nearCriticalMass ε g t)
  start : ∀ t, |t| ≤ t₀ → cutSusceptibility ε g (nearCriticalMass ε g t) K.Rstar < ⊤ ∧ |runningMass ε g (nearCriticalMass ε g t) K.Rstar - 1| ≤ K.δ / 2

/-- "In the Ising model `G_R(0) = b`" (line 4877); copied from `MassDerivative/Main.lean`, where it is private. -/
private theorem twoPoint_zero_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hl : lam < 0) (hR : 0 < R) : twoPoint (cutLaw ε ⊤ lam R 0) 0 = -lam := by
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hl⟩
  have hP : IsProbabilityMeasure (cutLaw ε ⊤ lam R 0) := (ReplicaWords.hasExpMoments_free hgb (FlowSeries.isInteractionKernel_cutKernel hε lam hR)).1
  have hae := ((secondMomentBound ε hε ⊤ lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR)).1 rfl).2
  rw [cutLawTop_ofReal ε ⊤ lam hR] at hae
  calc twoPoint (cutLaw ε ⊤ lam R 0) 0 = ∫ _, -lam ∂cutLaw ε ⊤ lam R 0 := integral_congr_ae (hae.mono fun φ hφ => (pow_two (φ 0)).symm.trans (hφ 0))
    _ = -lam := by simp

/-- Over an interval of masses on which the derivative of `log χ_R` is between `-B` and `0`, `y_R` decreases at most by the factor `1 - B(b-a)`. -/
private theorem decay {B a b : ℝ} (hab : a ≤ b) (hd : 0 ≤ cutMass ε R)
    (h : ∀ s ∈ Icc a b, 0 < cutChi ε g (nearCriticalMass ε g s) R ∧ ∃ D ≤ B, HasDerivAt (fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) R)) (-D) s) :
    runningMass ε g (nearCriticalMass ε g a) R * (1 - B * (b - a)) ≤ runningMass ε g (nearCriticalMass ε g b) R := by
  have hdiff (s : ℝ) (hs : s ∈ Icc a b) : DifferentiableAt ℝ (fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) R)) s := by
    obtain ⟨-, D, -, hD⟩ := h s hs
    exact hD.differentiableAt
  have h1 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (C := -B) (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s (interior_subset hs)).differentiableWithinAt) (fun s hs => by
      obtain ⟨-, D, hDB, hD⟩ := h s (interior_subset hs)
      rw [hD.deriv]
      exact neg_le_neg hDB) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have ha := (h a ⟨le_rfl, hab⟩).1
  have hb := (h b ⟨hab, le_rfl⟩).1
  have h2 : cutChi ε g (nearCriticalMass ε g a) R * (1 - B * (b - a)) ≤ cutChi ε g (nearCriticalMass ε g b) R := by
    calc cutChi ε g (nearCriticalMass ε g a) R * (1 - B * (b - a)) ≤ cutChi ε g (nearCriticalMass ε g a) R * Real.exp (-B * (b - a)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-B * (b - a))]) ha.le
      _ = Real.exp (Real.log (cutChi ε g (nearCriticalMass ε g a) R) + -B * (b - a)) := by rw [Real.exp_add, Real.exp_log ha]
      _ ≤ Real.exp (Real.log (cutChi ε g (nearCriticalMass ε g b) R)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log hb
  rw [runningMass, runningMass, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hd

/-- `y_{R_*}` stays in the strip for `|t| ≤ t₀` (line 4961), if the critical field is close to `1` and the derivative is bounded by `B` in the strip. -/
private theorem start_of_bound (H : Rules K ε g) {B : ℝ} (hB : 0 ≤ B) (ht₀ : B * t₀ ≤ K.δ / 16)
    (hc : cutSusceptibility ε g (criticalMass ε g) K.Rstar < ⊤ ∧ 1 ≤ runningMass ε g (criticalMass ε g) K.Rstar ∧ runningMass ε g (criticalMass ε g) K.Rstar ≤ 1 + K.δ / 4)
    (hferro : ∀ t, |t| ≤ t₀ → IsFerroParam g (-nearCriticalMass ε g t))
    (hder : ∀ s, IsFerroParam g (-nearCriticalMass ε g s) → cutSusceptibility ε g (nearCriticalMass ε g s) K.Rstar < ⊤ → |runningMass ε g (nearCriticalMass ε g s) K.Rstar - 1| ≤ K.δ →
      0 < cutChi ε g (nearCriticalMass ε g s) K.Rstar ∧ ∃ D ≤ B, HasDerivAt (fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) K.Rstar)) (-D) s)
    {t : ℝ} (ht : |t| ≤ t₀) : cutSusceptibility ε g (nearCriticalMass ε g t) K.Rstar < ⊤ ∧ |runningMass ε g (nearCriticalMass ε g t) K.Rstar - 1| ≤ K.δ / 2 := by
  have hδ := H.delta_pos
  have hδ1 := H.delta_le
  have hR := H.pos (le_refl K.Rstar)
  have hd := (dMass_pos H.eps_mem hR).le
  have hmono := (strictMono_mass ε g).monotone
  rw [← nearCriticalMass_zero] at hc
  have h0 : |(0 : ℝ)| ≤ t₀ := by rw [abs_zero]; exact (abs_nonneg t).trans ht
  have e0 := level_eq (g := g) (lam := nearCriticalMass ε g 0) H.eps_mem hR hc.1
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hanti {a b : ℝ} (ha : |a| ≤ t₀) (hb : |b| ≤ t₀) (hab : a ≤ b) : level ε g (nearCriticalMass ε g b) K.Rstar ≤ level ε g (nearCriticalMass ε g a) K.Rstar :=
    level_antitone H.eps_mem hR (hferro a ha) (hferro b hb) (hmono hab)
  have hcont {a b : ℝ} (ha : -t₀ ≤ a) (hb : b ≤ t₀) : ContinuousOn (fun s => level ε g (nearCriticalMass ε g s) K.Rstar) (Icc a b) :=
    (continuousOn_level H.eps_mem g).comp (f := fun s => (nearCriticalMass ε g s, K.Rstar)) ((continuous_mass ε g).prodMk continuous_const).continuousOn
      fun s hs => ⟨hferro s (abs_le.2 ⟨ha.trans hs.1, hs.2.trans hb⟩), hR⟩
  have hstrip {s : ℝ} (h1 : ENNReal.ofReal (1 - K.δ / 2) ≤ level ε g (nearCriticalMass ε g s) K.Rstar)
      (h2 : level ε g (nearCriticalMass ε g s) K.Rstar ≤ ENNReal.ofReal (1 + K.δ / 2)) :
      cutSusceptibility ε g (nearCriticalMass ε g s) K.Rstar < ⊤ ∧ |runningMass ε g (nearCriticalMass ε g s) K.Rstar - 1| ≤ K.δ / 2 :=
    (mem_strip_iff H.eps_mem hR (by linarith) (by linarith)).1 ⟨h1, h2⟩
  have hin {s : ℝ} (hs : |s| ≤ t₀) (h1 : ENNReal.ofReal (1 - K.δ / 2) ≤ level ε g (nearCriticalMass ε g s) K.Rstar)
      (h2 : level ε g (nearCriticalMass ε g s) K.Rstar ≤ ENNReal.ofReal (1 + K.δ / 2)) := by
    obtain ⟨h3, h4⟩ := hstrip h1 h2
    exact hder s (hferro s hs) h3 (h4.trans (by linarith))
  have hlow0 : ENNReal.ofReal (1 - K.δ / 2) ≤ level ε g (nearCriticalMass ε g 0) K.Rstar := by
    rw [e0]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hup0 : level ε g (nearCriticalMass ε g 0) K.Rstar ≤ ENNReal.ofReal (1 + K.δ / 2) := by
    rw [e0]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_total 0 t with h | h
  · refine hstrip ?_ ((hanti h0 ht h).trans hup0)
    by_contra! hlt
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' h (hcont (by linarith) ht2) ⟨hlt.le, hlow0⟩
    have hst : s ≤ t₀ := hs.2.trans ht2
    have hs0 : |s| ≤ t₀ := by rwa [abs_of_nonneg hs.1]
    have h1 := (runningMass_eq_of_level H.eps_mem hR (by linarith) hs1).2
    have h2 := decay (B := B) hs.1 hd fun r hr => by
      have hr0 : |r| ≤ t₀ := by rw [abs_of_nonneg hr.1]; exact hr.2.trans hst
      exact hin hr0 (hs1 ▸ hanti hr0 hs0 hr.2) ((hanti h0 hr0 hr.1).trans hup0)
    have h3 : B * (s - 0) ≤ B * t₀ := mul_le_mul_of_nonneg_left (by linarith) hB
    rw [h1] at h2
    nlinarith [hc.2.1]
  · refine hstrip (hlow0.trans (hanti ht h0 h)) ?_
    by_contra! hlt
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' h (hcont ht1 (by linarith)) ⟨hup0, hlt.le⟩
    have hst : -t₀ ≤ s := ht1.trans hs.1
    have hs0 : |s| ≤ t₀ := abs_le.2 ⟨hst, by linarith [hs.2]⟩
    have h1 := (runningMass_eq_of_level H.eps_mem hR (by linarith) hs1).2
    have h2 := decay (B := B) hs.2 hd fun r hr => by
      have hr0 : |r| ≤ t₀ := abs_le.2 ⟨hst.trans hr.1, by linarith [hr.2]⟩
      exact hin hr0 (hlow0.trans (hanti hr0 h0 hr.2)) (hs1 ▸ hanti hs0 hr0 hr.1)
    have h3 : B * (0 - s) ≤ B * t₀ := mul_le_mul_of_nonneg_left (by linarith) hB
    rw [h1] at h2
    nlinarith [hc.2.2]

/-- **The laws near the critical mass start in the strip** (line 4961). -/
theorem exists_start : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ t₀ > (0 : ℝ), ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → Start K ε g t₀ := by
  filter_upwards [exists_rules, criticalMassFlowCritical, slowVariation, massDerivative, responseLowerBound] with Cw h1 ⟨C, h2⟩ h3 h4 ⟨_, hcr, Cr, h5⟩
  refine (((h1.and h2).and (h3.and (h4.and h5))).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun δ => δ / (4 * (|C| + 1))) (fun _ _ => by positivity)
    fun _ _ => 1)).mono fun K _ ⟨⟨⟨⟨ε₁, hε₁, r1⟩, ε₂, hε₂, r2⟩, ⟨ε₃, hε₃, r3⟩, ⟨c₄, C₄, hc₄, ε₄, hε₄, r4⟩, ε₅, hε₅, r5⟩, ⟨hδ, hδ1⟩, ⟨hgw, hgw1⟩, hK⟩ => ?_
  obtain ⟨c₀, hc₀, C₀, -, r0⟩ := MassDerivative.exists_spin_bounds hK K.Cw
  set B := |C₄| * |Cr| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min (c₀ / 2) (K.δ / (16 * (B + 1))), lt_min (by positivity) (by positivity), min (min ε₁ ε₂) (min ε₃ (min ε₄ ε₅)),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min hε₄ hε₅)), fun ε he hε g hg => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := hε
  have H := r1 ε he.le e1 g hg
  obtain ⟨-, hgc, hwc, hyc, -⟩ := r2 ε he.le e2 g hg
  have hcrit (R : ℝ) (hR : K.Rstar ≤ R) :
      cutSusceptibility ε g (criticalMass ε g) R < ⊤ ∧ 1 ≤ runningMass ε g (criticalMass ε g) R ∧ runningMass ε g (criticalMass ε g) R ≤ 1 + K.δ / 4 := by
    have w := hwc R hR
    refine ⟨w.chi_lt_top, (hyc R hR).1, (hyc R hR).2.trans ?_⟩
    have g0 := ((r3 ε he.le e3 g _ hgc).1 R hR w).2.1
    have g1 : C * runningCoupling ε g (criticalMass ε g) R ≤ (|C| + 1) * (K.δ / (4 * (|C| + 1))) :=
      mul_le_mul ((le_abs_self C).trans (by linarith)) (w.coupling.trans hgw1) g0.le (by positivity)
    have g2 : (|C| + 1) * (K.δ / (4 * (|C| + 1))) = K.δ / 4 := by field_simp
    linarith
  have hferro (t : ℝ) (ht : |t| ≤ min (c₀ / 2) (K.δ / (16 * (B + 1)))) : IsFerroParam g (-nearCriticalMass ε g t) := by
    refine ⟨hg, fun h => ?_⟩
    subst h
    have hl := neg_pos.1 (hgc.2 rfl)
    have w := hwc K.Rstar le_rfl
    have b1 := (r0 ε ⊤ _ ⟨he.le, H.eps_le, hgc⟩ w.chi_lt_top (w.mass.trans hδ1) w.bounds.profile).1
    rw [twoPoint_zero_ising H.eps_mem hl (H.pos le_rfl)] at b1
    obtain ⟨a, -, ha, hm⟩ := exists_mass_factor ε ⊤
    rw [hm, ha rfl]
    linarith [(abs_le.1 (ht.trans (min_le_left _ _))).2]
  have hbt : B * min (c₀ / 2) (K.δ / (16 * (B + 1))) ≤ K.δ / 16 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨H, hcrit, hferro, fun t ht => start_of_bound H hB0 hbt (hcrit _ le_rfl) hferro (fun s hs hχ hy => ?_) ht⟩
  have hw : WeakOn K ε g (nearCriticalMass ε g s) (Icc K.Rstar K.Rstar) := H.weak _ hs _ le_rfl fun S hS => by
    rw [Icc_self] at hS
    rw [mem_singleton_iff.1 hS]
    exact ⟨hχ, hy⟩
  obtain ⟨-, D, hD, -, hD1⟩ := r4 ε he e4 g hg s K.Rstar le_rfl hw
  obtain ⟨hI, -, -, hlo, hup⟩ := r5 ε he.le e5 g _ hs K.Rstar K.Rstar le_rfl le_rfl hw
  rw [div_self (H.pos le_rfl).ne', mul_one] at hlo
  rw [div_self (H.pos le_rfl).ne', Real.one_rpow, mul_one] at hup
  rw [intervalIntegral.integral_same, add_zero] at hD1
  exact ⟨hI.chi_pos, D, hD1.trans (mul_le_mul (le_abs_self _) (hup.trans (le_abs_self _)) (hcr.le.trans hlo) (abs_nonneg _)), hD⟩

end Phi44Eps.Proofs.NearCriticalExit
