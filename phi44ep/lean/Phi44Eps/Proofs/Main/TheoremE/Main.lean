module

public import Phi44Eps.Statements.P1a.Exponents
import Phi44Eps.Proofs.Closed.ProofsCriticalIsotherm
import Phi44Eps.Proofs.Closed.ProofsGrowthRate
import Phi44Eps.Proofs.Closed.ProofsSpecificHeatBounds
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.Main.TheoremE.Coupling
import Phi44Eps.Proofs.Main.TheoremE.Logs
import Phi44Eps.Proofs.S1314.Exits.Main
import Phi44Eps.Proofs.S8.CouplingSize.Size

/-!
# Theorem E: the critical exponents

`criticalExponents` proves Theorem E (`paper/phi44eps.tex`, `t.exponents`, lines 330–343; proof at lines 5426–5442).

* `exists_inputs`: for small `ε` there is `ν` with `|1/ν - (α - ε/3)| ≤ Cε²`, and for every coupling the facts `Inputs` hold with this `ν`.
* `limits`: the limits at the masses `λ_c ± t`; the factor `1 + g` in `λ_t` does not change them.
* `criticalExponents`: at `g = 1` the first limit says `exponentNu ε = ν`. The last limit is the critical isotherm.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Exponents

/-- `λ_t = λ_c + m t` with a number `m > 0`. -/
private theorem exists_factor (ε : ℝ) (g : ℝ≥0∞) : ∃ m > (0 : ℝ), ∀ t : ℝ, nearCriticalMass ε g t = criticalMass ε g + m * t := by
  unfold nearCriticalMass
  split_ifs with h
  · exact ⟨1, one_pos, fun _ => rfl⟩
  · exact ⟨1 + g.toReal, by positivity, fun _ => rfl⟩

/-- For the Ising model `λ_s < 0` if `s` is small. -/
private theorem exists_ferro {ε : ℝ} {g : ℝ≥0∞} (hg : 0 < g) (h : g = ⊤ → criticalMass ε g < 0) :
    ∃ t₀ > (0 : ℝ), ∀ s : ℝ, |s| ≤ t₀ → IsFerroParam g (-nearCriticalMass ε g s) := by
  obtain ⟨m, hm, e⟩ := exists_factor ε g
  by_cases ht : g = ⊤
  · have h0 := h ht
    refine ⟨-criticalMass ε g / (2 * m), div_pos (by linarith) (by positivity), fun s hs => ⟨hg, fun _ => ?_⟩⟩
    rw [le_div_iff₀ (by positivity)] at hs
    have h1 : m * s ≤ m * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hm.le
    rw [e]
    linarith
  · exact ⟨1, one_pos, fun s _ => ⟨hg, fun h' => absurd h' ht⟩⟩

/-- The coupling of a weak law lies between two positive numbers that depend on `ε` and `g` (e.crit.ginv). -/
private theorem coupling_bounds {ε c C C' : ℝ} {g : ℝ≥0∞} (hε : 0 < ε) (hg : 0 < g) {P : ℝ → ℝ → Prop} {γ : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ lam R : ℝ, P lam R → r ≤ R → 0 < γ lam R ∧
      (γ lam R)⁻¹ ≤ C' * (Real.exp (-(ε * Real.log (R / r))) / (min g 1).toReal) + C * inverseCouplingGrowth ε (Real.log (R / r)) ∧
      γ lam R ≤ c * max ε (1 / (1 + Real.log (R / r)))) :
    ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ lam R : ℝ, P lam R → r ≤ R → a ≤ γ lam R ∧ γ lam R ≤ b := by
  have hm : 0 < (min g 1).toReal := ENNReal.toReal_pos (lt_min hg one_pos).ne' ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(|C'| * (1 / (min g 1).toReal) + |C| * (1 / ε) + 1)⁻¹, by positivity, |c| * (ε + 1), fun lam R hP hR => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h lam R hP hR
  have hT : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hR)
  have he : Real.exp (-(ε * Real.log (R / r))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε.le hT))
  have he0 := Real.exp_pos (-(ε * Real.log (R / r)))
  constructor
  · rw [inv_le_comm₀ (by positivity) h0]
    have k1 : C' * (Real.exp (-(ε * Real.log (R / r))) / (min g 1).toReal) ≤ |C'| * (1 / (min g 1).toReal) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by gcongr)
    have k2 : C * inverseCouplingGrowth ε (Real.log (R / r)) ≤ |C| * (1 / ε) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) (inverseCouplingGrowth_nonneg hε.le hT)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      rw [inverseCouplingGrowth, ite_eq_right hε.ne']
      gcongr
      linarith
    linarith
  · have k3 : 1 / (1 + Real.log (R / r)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have k4 : max ε (1 / (1 + Real.log (R / r))) ≤ ε + 1 := max_le (by linarith) (by linarith)
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self c) (hε.le.trans (le_max_left _ _))).trans (mul_le_mul_of_nonneg_left k4 (abs_nonneg c)))

/-- Everything that is used at the masses near `λ_c`, for one choice of the constants `C_w`, `δ`, `g_w`, `R_*`. The number `ν` does not depend on the coupling. -/
private theorem exists_inputs : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ ν : ℝ, 0 < ν ∧ |1 / ν - (alphaExp ε - ε / 3)| ≤ C * ε ^ 2 ∧ 3 / 2 < 1 / ν ∧
    ∀ g : ℝ≥0∞, 0 < g → (g = ⊤ → criticalMass ε g < 0) → ∃ K : StaticConstants, Inputs K ε g ν ∧
      ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ t₀ → susceptibility ε g (nearCriticalMass ε g t) 0 < ⊤ ∧
        0 < susceptibility ε g (nearCriticalMass ε g t) 0 ∧ 0 < spontMagnetisation ε g (nearCriticalMass ε g (-t)) ∧
        Tendsto (boxPressure ε g (nearCriticalMass ε g t) 0 0) atTop (𝓝 (pressure ε g (nearCriticalMass ε g t) 0 0)) ∧
        ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) (nearCriticalMass ε g t) := by
  obtain ⟨Cw, H1, H2, H3, H4, H5, _, -, C₆, H6⟩ := (growthRate.and (nearCriticalExitLength.and (nearCriticalExitTiming.and
    (nearCriticalExitObservables.and (specificHeatBounds.and couplingSize))))).exists
  obtain ⟨K, -, ⟨⟨Cnu, ε₁, hε₁, K1⟩, ⟨t₂, ht₂, ε₂, hε₂, K2⟩, t₃, ht₃, c₃, hc₃, C₃, ε₃, hε₃, K3⟩, ⟨⟨t₄, ht₄, c₄, hc₄, C₄, ε₄, hε₄, K4⟩, ε₅, hε₅, K5⟩,
    ⟨CR, ε₆, hε₆, K6⟩, -, -, hR⟩ := ((H1.and (H2.and H3)).and ((H4.and H5).and (H6.and
      (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)))).exists
  have hR0 : 0 < K.Rstar := one_pos.trans_le hR
  refine ⟨|Cnu|, min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min ε₅ ε₆) (1 / (12 * (|Cnu| + 1)))), abs_nonneg _, by positivity, fun ε hε hε' => ?_⟩
  simp only [lt_min_iff] at hε'
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, e7⟩ := hε'
  obtain ⟨ν, hν, hν', hgr⟩ := K1 ε hε e1
  have hν2 : |1 / ν - (alphaExp ε - ε / 3)| ≤ |Cnu| * ε ^ 2 := hν'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hν3 : 3 / 2 < 1 / ν := by
    rw [lt_div_iff₀ (by positivity)] at e7
    have h1 := (abs_le.1 hν2).1
    rw [alphaExp] at h1
    nlinarith [mul_pos hε hε]
  refine ⟨ν, hν, hν2, hν3, fun g hg hcrit => ⟨K, ?_, ?_⟩⟩
  · obtain ⟨t₅, ht₅, C₅, hC₅, K5⟩ := K5 g hg
    exact
      { one_le := hR
        nu_pos := hν
        heat_pos := by linarith
        ferro := exists_ferro hg hcrit
        growth := fun η hη => by
          obtain ⟨C, hC, h⟩ := hgr g hg η hη
          exact ⟨C, hC, fun lam hl r R hr hrR hw => h g lam le_rfl hl r R hr hrR hw⟩
        exit := ⟨t₂, ht₂, fun t h0 ht => ⟨(K2 ε hε e2 g hg t h0 ht).2.1, (K2 ε hε e2 g hg t h0 ht).2.2.2⟩⟩
        timing := ⟨t₃, ht₃, c₃, hc₃, C₃, fun t h0 ht R hRt => by
          obtain ⟨a1, -, a3, a4, -, a6, a7⟩ := K3 ε hε e3 g hg t h0 ht R hRt
          exact ⟨a1, a3, a4, a6, a7⟩⟩
        chi := ⟨t₄, ht₄, c₄, hc₄, C₄, fun t h0 ht R hRt => ((K4 ε hε e4 g hg t h0.ne' (by rwa [abs_of_pos h0]) R hRt).1 h0).2⟩
        magn := ⟨t₄, ht₄, c₄, hc₄, C₄, fun t h0 ht R hRt =>
          ((K4 ε hε e4 g hg (-t) (neg_ne_zero.2 h0.ne') (by rwa [abs_neg, abs_of_pos h0]) R hRt).2 (neg_lt_zero.2 h0)).2.2⟩
        coupling := by
          obtain ⟨a, ha, b, hab⟩ := coupling_bounds (P := fun lam R => IsFerroParam g (-lam) ∧ WeakOn K ε g lam (Icc K.Rstar R)) (γ := runningCoupling ε g) hε hg hR0
            fun lam R hP hRR => by
              obtain ⟨b1, -, b3, b4⟩ := K6 ε hε.le e6 g lam hP.1 R hRR hP.2
              exact ⟨b1, b3, b4⟩
          exact ⟨a, ha, b, fun lam R hl hRR hw => hab lam R ⟨hl, hw⟩ hRR⟩
        heat := ⟨t₅, ht₅, C₅, hC₅, fun t h0 ht lam Rt hlam hRt => (K5 ε hε e5 t h0 ht lam Rt hlam hRt).2.2⟩ }
  · obtain ⟨t₅, ht₅, _, _, K5⟩ := K5 g hg
    refine ⟨min t₂ (min t₄ t₅), by positivity, fun t h0 ht => ?_⟩
    simp only [le_min_iff] at ht
    obtain ⟨h2, h4, h5⟩ := ht
    have hneg : |-t| = t := by rw [abs_neg, abs_of_pos h0]
    have hRt := hR0.trans (K2 ε hε e2 g hg t h0.ne' (by rwa [abs_of_pos h0])).2.1
    have hRt' := hR0.trans (K2 ε hε e2 g hg (-t) (neg_ne_zero.2 h0.ne') (by rwa [hneg])).2.1
    obtain ⟨a1, a2, -⟩ := (K4 ε hε e4 g hg t h0.ne' (by rwa [abs_of_pos h0]) _ rfl).1 h0
    obtain ⟨-, b2, b3, -⟩ := (K4 ε hε e4 g hg (-t) (neg_ne_zero.2 h0.ne') (by rwa [hneg]) _ rfl).2 (neg_lt_zero.2 h0)
    obtain ⟨d1, d2, -⟩ := K5 ε hε e5 t h0 h5 _ _ rfl rfl
    exact ⟨a1, (ENNReal.toReal_pos_iff.1 ((by positivity : (0 : ℝ) < _).trans_le a2)).1, (by positivity : (0 : ℝ) < _).trans_le b3, d1.self_of_nhds, d2⟩

/-- The three limits at the masses `λ_c + t` and `λ_c - t`. -/
private theorem limits {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {ν : ℝ} (H : Inputs K ε g ν) :
    Tendsto (fun t : ℝ => Real.log (susceptibility ε g (criticalMass ε g + t) 0).toReal / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (alphaExp ε * ν)) ∧
    Tendsto (fun t : ℝ => Real.log (specificHeat ε g (criticalMass ε g + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (2 - 3 * ν)) ∧
    Tendsto (fun t : ℝ => Real.log (spontMagnetisation ε g (criticalMass ε g - t)) / Real.log t) (𝓝[>] 0) (𝓝 ((3 - alphaExp ε) / 2 * ν)) := by
  obtain ⟨m, hm, e⟩ := exists_factor ε g
  have e1 (t : ℝ) : nearCriticalMass ε g (t / m) = criticalMass ε g + t := by rw [e, mul_div_cancel₀ t hm.ne']
  have e2 (t : ℝ) : nearCriticalMass ε g (-(t / m)) = criticalMass ε g - t := by rw [e, mul_neg, mul_div_cancel₀ t hm.ne', sub_eq_add_neg]
  have h1 := tendsto_rescale hm H.limit_chi
  have h2 := tendsto_rescale hm H.limit_heat.1
  have h3 := (tendsto_rescale hm H.limit_magnetisation).neg
  simp only [e1] at h1 h2
  simp only [e2, one_div, Real.log_inv, div_neg, neg_neg, neg_mul] at h3
  exact ⟨h1, h2, h3⟩

end Exponents

open Exponents in
/-- **Theorem E** (`t.exponents`, line 330; proof at lines 5426–5442). -/
theorem criticalExponents : Phi44Eps.CriticalExponents.Stmt := by
  obtain ⟨R₀, -, HA⟩ := criticalPoint
  obtain ⟨_, _, ε₁, -, -, hε₁, HA⟩ := HA R₀ le_rfl
  obtain ⟨C₂, ε₂, hε₂, HI⟩ := criticalIsotherm
  obtain ⟨C₃, ε₃, hC₃, hε₃, HE⟩ := exists_inputs
  refine ⟨max C₂ C₃, min (min ε₁ ε₂) (min ε₃ (1 / 5)), by positivity, fun ε hε hε' => ?_⟩
  simp only [lt_min_iff] at hε'
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hε'
  obtain ⟨ν, hν, hν1, hν2, HE⟩ := HE ε hε e3
  obtain ⟨hM, HI⟩ := HI ε hε e2
  have hα : 0 < alphaExp ε := by rw [alphaExp]; positivity
  have hnu : exponentNu ε = ν := by
    obtain ⟨K, H, -⟩ := HE 1 one_pos fun h => absurd h ENNReal.one_ne_top
    rw [exponentNu, (limits H).1.limUnder_eq, mul_div_cancel_left₀ ν hα.ne']
  refine ⟨?_, hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), fun g hg => ?_⟩
  · -- `|ν - b⁻¹| = |1/ν - b| ν b⁻¹` and both factors are at most one
    have hb : 1 ≤ alphaExp ε - ε / 3 := by rw [alphaExp]; linarith
    have hb0 : 0 < alphaExp ε - ε / 3 := one_pos.trans_le hb
    have hν3 : ν ≤ 1 := by
      rw [lt_div_iff₀ hν] at hν2
      linarith
    have e : ν - (alphaExp ε - ε / 3)⁻¹ = -((1 / ν - (alphaExp ε - ε / 3)) * (ν * (alphaExp ε - ε / 3)⁻¹)) := by
      have h1 := hν.ne'
      have h2 := hb0.ne'
      generalize alphaExp ε - ε / 3 = b at h2
      field_simp
      ring
    have h5 : ν * (alphaExp ε - ε / 3)⁻¹ ≤ 1 := (mul_le_mul hν3 (inv_le_one_of_one_le₀ hb) (inv_nonneg.2 hb0.le) zero_le_one).trans_eq (one_mul 1)
    have h6 : 0 ≤ ν * (alphaExp ε - ε / 3)⁻¹ := by positivity
    rw [hnu, e, abs_neg, abs_mul, abs_of_nonneg h6]
    calc _ ≤ |1 / ν - (alphaExp ε - ε / 3)| * 1 := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ ≤ C₃ * ε ^ 2 := by rw [mul_one]; exact hν1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · obtain ⟨hwd, -, hcrit, -⟩ := HA ε hε e1 g hg
    obtain ⟨K, H, t₀, ht₀, HN⟩ := HE g hg hcrit
    obtain ⟨l1, l2, l3⟩ := limits H
    obtain ⟨m, hm, e⟩ := exists_factor ε g
    have e1 (t : ℝ) : nearCriticalMass ε g (t / m) = criticalMass ε g + t := by rw [e, mul_div_cancel₀ t hm.ne']
    have e2 (t : ℝ) : nearCriticalMass ε g (-(t / m)) = criticalMass ε g - t := by rw [e, mul_neg, mul_div_cancel₀ t hm.ne', sub_eq_add_neg]
    have hN := (tendsto_div_nhdsGT hm).eventually (Ioc_mem_nhdsGT ht₀)
    obtain ⟨t₁, ht₁, hf⟩ := H.ferro
    have hF := (tendsto_div_nhdsGT hm).eventually (Ioc_mem_nhdsGT ht₁)
    have hH := (tendsto_div_nhdsGT hm).eventually H.limit_heat.2
    rw [hnu]
    refine ⟨hwd, fun lam h hl hh => (spontaneousMagnetisationExists ε g lam hε.le e4.le hg hl).1 h hh,
      fun lam hl => (spontaneousMagnetisationExists ε g lam hε.le e4.le hg hl).2.2, ?_, ?_, l1, l2, l3, HI g hg⟩
    · filter_upwards [hN] with t ht
      obtain ⟨-, -, -, k1, k2⟩ := HN _ ht.1 ht.2
      rw [e1] at k1 k2
      exact ⟨k1, k2⟩
    · filter_upwards [hN, hF, hH] with t ht ht' ht''
      obtain ⟨k1, k2, k3, -⟩ := HN _ ht.1 ht.2
      have k4 := (hf (t / m) (by rw [abs_of_pos ht'.1]; exact ht'.2)).2
      rw [e1] at k1 k2 k4 ht''
      rw [e2] at k3
      exact ⟨fun h => neg_pos.1 (k4 h), k2, k1, ht'', k3⟩

end Phi44Eps.Proofs
