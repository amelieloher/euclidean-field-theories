module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Weak.Proof
import Phi44Eps.Proofs.S8.Mass.Finite
import Phi44Eps.Proofs.S8.Mass.Ising
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# What the proof of Proposition 8.3 uses

Paper `paper/phi44eps.tex`, lines 2457 and 2465–2469. `Rules K ε g` collects, at fixed `ε` and `g`, the consequences of Theorem 7.8 and of Lemmas 8.1 and 8.2 for the constants `K`: a law in the strip is weak, `y_R` crosses the ends
of the strip with a nonzero speed, and `∂_λ log χ_R ≤ -κR` for weak laws, uniformly for masses in a compact interval. `exists_rules` proves them. It follows that at most one mass keeps `y_R` in the strip at all lengths.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CriticalMassFlow

/-- The facts from Sections 7 and 8 at fixed `ε` and `g`. -/
structure Rules (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) : Prop where
  eps_nonneg : 0 ≤ ε
  eps_le : ε ≤ 1 / 10
  coupling : 0 < g
  delta_pos : 0 < K.δ
  delta_le : K.δ ≤ 1 / 10
  one_le : 1 ≤ K.Rstar
  weak : ∀ lam : ℝ, IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → InStrip K.δ ε g lam (Icc K.Rstar R) → WeakOn K ε g lam (Icc K.Rstar R)
  exit : ∀ lam : ℝ, IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → InStrip K.δ ε g lam (Icc K.Rstar R) → |runningMass ε g lam R - 1| = K.δ →
    ∃ y' : ℝ, HasDerivAt (runningMass ε g lam) y' R ∧ 0 < (runningMass ε g lam R - 1) * (R * y')
  growth : ∀ a b : ℝ, IsFerroParam g (-a) → IsFerroParam g (-b) → ∃ κ > (0 : ℝ), ∀ R : ℝ, K.Rstar ≤ R → ∀ lam ∈ Icc a b, WeakOn K ε g lam (Icc K.Rstar R) →
    DifferentiableAt ℝ (fun l => cutChi ε g l R) lam ∧ 0 < cutChi ε g lam R ∧ deriv (fun l => Real.log (cutChi ε g l R)) lam ≤ -(κ * R)

private theorem exists_growth : ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞,
    ∀ a b : ℝ, IsFerroParam g (-a) → IsFerroParam g (-b) → ∃ κ > (0 : ℝ), ∀ R : ℝ, K.Rstar ≤ R → ∀ lam ∈ Icc a b, WeakOn K ε g lam (Icc K.Rstar R) →
      DifferentiableAt ℝ (fun l => cutChi ε g l R) lam ∧ 0 < cutChi ε g lam R ∧ deriv (fun l => Real.log (cutChi ε g l R)) lam ≤ -(κ * R) := by
  filter_upwards [responseLowerBound, insertionAndMassQuartic, insertionAndMassIsing] with Cw ⟨c₀, hc₀, _, h1⟩ h2 h3
  refine ((h1.and (h2.and h3)).and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨ε₁, hε₁, r1⟩, ⟨c₂, hc₂, _, ε₂, hε₂, r2⟩, c₃, hc₃, _, ε₃, hε₃, r3⟩, _, _, hK⟩ => ?_
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε h0 hε g a b ha hb => ?_⟩
  have e1 := hε.trans_le (min_le_left _ _)
  have e2 := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases ht : g = ⊤
  · subst ht
    have ha0 := ha.2 rfl
    refine ⟨c₃ * (c₀ / K.Rstar) / -a, by positivity, fun R hR lam hl hw => ?_⟩
    have hl0 : lam < 0 := hl.2.trans_lt (neg_pos.1 (hb.2 rfl))
    obtain ⟨hI, -, -, hθ, -⟩ := r1 ε h0 e1 ⊤ lam ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hl0⟩ K.Rstar R le_rfl hR hw
    obtain ⟨-, hd, -, hlow, -⟩ := r3 ε h0 e3 lam hl0 R hR hw
    refine ⟨hd, hI.chi_pos, ?_⟩
    have hR0 := hK0.trans_le hR
    set D := deriv (fun l => Real.log (cutChi ε ⊤ l R)) lam
    have k1 : c₃ * (c₀ * (R / K.Rstar)) ≤ -lam * -D := by
      rw [neg_mul_neg]
      exact (mul_le_mul_of_nonneg_left hθ hc₃.le).trans hlow
    have k2 : 0 < -lam * -D := lt_of_lt_of_le (by positivity) k1
    have k3 : 0 < -D := (pos_iff_pos_of_mul_pos k2).1 (neg_pos.2 hl0)
    have k4 : -lam * -D ≤ -a * -D := mul_le_mul_of_nonneg_right (neg_le_neg hl.1) k3.le
    have k5 : c₃ * (c₀ / K.Rstar) / -a * R ≤ -D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0, mul_comm (-D)]
      refine le_trans (le_of_eq ?_) (k1.trans k4)
      ring
    linarith
  · refine ⟨c₂ * (1 + g.toReal)⁻¹ * (c₀ / K.Rstar), by positivity, fun R hR lam hl hw => ?_⟩
    have hgb : IsFerroParam g (-lam) := ⟨ha.1, fun h => absurd h ht⟩
    obtain ⟨hI, -, -, hθ, -⟩ := r1 ε h0 e1 g lam hgb K.Rstar R le_rfl hR hw
    obtain ⟨-, hd, hlow, -⟩ := r2 ε h0 e2 g lam hgb (lt_top_iff_ne_top.2 ht) R hR hw
    refine ⟨hd, hI.chi_pos, ?_⟩
    have k1 := (mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ c₂ * (1 + g.toReal)⁻¹)).trans hlow
    have k2 : c₂ * (1 + g.toReal)⁻¹ * (c₀ / K.Rstar) * R = c₂ * (1 + g.toReal)⁻¹ * (c₀ * (R / K.Rstar)) := by ring
    linarith

/-- The facts hold for the constants of the paper. -/
theorem exists_rules : ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → Rules K ε g := by
  filter_upwards [weakRegionTheorem, exists_growth] with Cw h1 h2
  obtain ⟨r₁, Ck, Cnk, C, h1⟩ := h1.exists
  have h3 : ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
      ∀ R : ℝ, K.Rstar ≤ R → InStrip K.δ ε g lam (Icc K.Rstar R) → WeakOn K ε g lam (Icc K.Rstar R) ∧
        (|runningMass ε g lam R - 1| = K.δ → ∃ y' : ℝ, HasDerivAt (runningMass ε g lam) y' R ∧ 0 < (runningMass ε g lam R - 1) * (R * y')) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with δ hδ
    filter_upwards [h1 δ hδ.1 hδ.2] with gw h4
    filter_upwards [h4] with Rstar h4'
    obtain ⟨-, _, -, εs, hε, h5⟩ := h4'
    refine ⟨εs, hε, fun ε h0 h6 g lam hgb R hR hs => ?_⟩
    obtain ⟨k1, -, -, k2, -⟩ := h5 ε h0 h6 g lam hgb R hR hs
    exact ⟨k1, k2 R ⟨hR, le_rfl⟩⟩
  refine ((h3.and h2).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨ε₁, hε₁, r1⟩, ε₂, hε₂, r2⟩, ⟨hδ, hδ1⟩, _, hK⟩ => ?_
  refine ⟨min (min ε₁ ε₂) (1 / 10), lt_min (lt_min hε₁ hε₂) (by norm_num), fun ε h0 hε g hg => ?_⟩
  have e1 := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨h0, (hε.trans_le (min_le_right _ _)).le, hg, hδ, hδ1, hK, fun lam hgb R hR hs => (r1 ε h0 e1 g lam hgb R hR hs).1,
    fun lam hgb R hR hs => (r1 ε h0 e1 g lam hgb R hR hs).2, r2 ε h0 e2 g⟩

/-- **At most one mass keeps `y_R` in the strip** (lines 2465–2469): if all masses between `a` and `b` do, then `a = b`. -/
theorem Rules.not_lt {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} (H : Rules K ε g) {a b : ℝ} (ha : IsFerroParam g (-a)) (hb : IsFerroParam g (-b))
    (hs : ∀ lam ∈ Icc a b, InStrip K.δ ε g lam (Ici K.Rstar)) : ¬a < b := by
  intro hab
  obtain ⟨κ, hκ, hgr⟩ := H.growth a b ha hb
  have hgb (lam : ℝ) (hl : lam ∈ Icc a b) : IsFerroParam g (-lam) := ⟨ha.1, fun ht => (hb.2 ht).trans_le (neg_le_neg hl.2)⟩
  have key (R : ℝ) (hR : K.Rstar ≤ R) : κ * R * (b - a) ≤ Real.log 2 := by
    have hR0 : 0 < R := one_pos.trans_le (H.one_le.trans hR)
    have h1 (lam : ℝ) (hl : lam ∈ Icc a b) := hgr R hR lam hl (H.weak lam (hgb lam hl) R hR fun S hS => hs lam hl S hS.1)
    have hdiff (lam : ℝ) (hl : lam ∈ Icc a b) : DifferentiableAt ℝ (fun l => Real.log (cutChi ε g l R)) lam := (h1 lam hl).1.log (h1 lam hl).2.1.ne'
    have h2 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (fun lam hl => (hdiff lam hl).continuousAt.continuousWithinAt)
      (fun lam hl => (hdiff lam (interior_subset hl)).differentiableWithinAt) (fun lam hl => (h1 lam (interior_subset hl)).2.2)
      a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
    have pa := (h1 a ⟨le_rfl, hab.le⟩).2.1
    have pb := (h1 b ⟨hab.le, le_rfl⟩).2.1
    have ya := abs_le.1 (hs a ⟨le_rfl, hab.le⟩ R hR).2
    have yb := abs_le.1 (hs b ⟨hab.le, le_rfl⟩ R hR).2
    have hδ := H.delta_le
    rw [runningMass] at ya yb
    have hd : 0 < cutMass ε R := pos_of_mul_pos_left (a := cutMass ε R) (by linarith [ya.1] : 0 < cutMass ε R * cutChi ε g a R) pa.le
    have h3 : cutChi ε g a R ≤ 2 * cutChi ε g b R := by
      refine le_of_mul_le_mul_left ?_ hd
      linarith [ya.2, yb.1]
    have h4 := Real.log_le_log pa h3
    rw [Real.log_mul two_ne_zero pb.ne'] at h4
    linarith
  have hq : 0 < κ * (b - a) := mul_pos hκ (sub_pos.2 hab)
  have h5 := key (max K.Rstar (2 / (κ * (b - a)))) (le_max_left _ _)
  have h6 := mul_le_mul_of_nonneg_left (le_max_right K.Rstar (2 / (κ * (b - a)))) hq.le
  rw [mul_div_cancel₀ _ hq.ne'] at h6
  have h7 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
  linarith [mul_right_comm κ (b - a) (max K.Rstar (2 / (κ * (b - a))))]

end Phi44Eps.Proofs.CriticalMassFlow
