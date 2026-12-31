module

public import Phi44Eps.Statements.S1314.Isotherm
public import Phi44Eps.Statements.S1314.Magnetisation
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S1314.CriticalMagnetisation.Maximum
import Phi44Eps.Proofs.S1314.PressureComparison.Main
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The magnetisation at and below the critical point: Proposition 13.3

Paper `paper/phi44eps.tex`, lines 4790–4835. By Lemma 13.2 the magnetisation `w_k` in units of `R` maximises `kw + ψ(w)` up to a bounded error; `Maximum.lean` contains what follows from this for the
number `w_k`. Here the constants are chosen in the order `C_w`, `δ`, `g_w`, `R_*`, `ε_*`, and the results are written for `M(λ,h)`:

* `criticalMagnetisationVanishing`: at `λ_c` the number `g_R w_0²` is bounded, and `g_R ≥ ε` at late lengths, so `M(λ_c) = 0`;
* `criticalMagnetisationIsotherm`: the field `k = 1` at the length `R = h^{-2/(3+α)}`;
* `spontaneousMagnetisation`: the field `k = 0` at a length with `y_R = 1 + δ`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CriticalMagnetisation

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `d₁` lies between two positive absolute constants. -/
private theorem exists_cutMass_bounds : ∃ a > (0 : ℝ), ∃ D > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → a ≤ cutMass ε 1 ∧ cutMass ε 1 ≤ D := by
  obtain ⟨m, hm, M, hM, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨1 / M, one_div_pos.2 hM, 1 / m, one_div_pos.2 hm, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [h0, h1])
  rw [cutMass, Real.one_rpow]
  exact ⟨one_div_le_one_div_of_le (hm.trans_le h2) h3, one_div_le_one_div_of_le hm h2⟩

/-- `w_k ≥ 0`. -/
private theorem scaledMagnetisation_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ scaledMagnetisation ε g lam R k := by
  have hpos (h : ℝ) (hh : 0 < h) : 0 ≤ magnetisation ε g lam 0 h := (uniformFieldMonotone ε hε.1 hε.2 g lam hgb 0 (Or.inl rfl) h hh).1.le
  unfold scaledMagnetisation
  refine mul_nonneg (Real.rpow_nonneg hR.le _) ?_
  split_ifs with h0
  · refine ge_of_tendsto (spontaneousMagnetisationExists ε g lam hε.1 hε.2 hgb.1 fun ht => neg_pos.1 (hgb.2 ht)).2.2 ?_
    filter_upwards [self_mem_nhdsWithin] with h hh using hpos h hh
  · exact hpos _ (mul_pos (Real.rpow_pos_of_pos hR _) (hk.lt_of_ne' h0))

/-- `NearMax` for the weak law `(ε, g, lam)` at the length `R`, at every field `k ≥ 0`. -/
private def Compared (c₂ C ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k → ∃ q : ℝ, NearMax (runningCoupling ε g lam R) (massExcess ε g lam R) c₂ C k (scaledMagnetisation ε g lam R k) q

/-- Lemma 13.2 in real numbers. -/
private theorem compared : ∀ᶠ Cw : ℝ in atTop, ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 ≤ C ∧ ForStaticConstants Cw fun K =>
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → IsWeak K ε g lam R →
      0 < runningCoupling ε g lam R ∧ Compared c₂ C ε g lam R := by
  filter_upwards [pressureComparison] with Cw ⟨c₂, C, hc, H⟩
  refine ⟨c₂, |C|, hc, abs_nonneg C, H.mono fun K _ hK ε h0 h1 g lam R hgb hR hw => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hK ε h0 h1 g lam R hgb hR hw
  exact ⟨(runningEquations ε g lam R ⟨h0, h1, hgb⟩ hR hw.chi_lt_top).1.coupling_pos, fun k hk =>
    exists_nearMax (le_abs_self C) (scaledMagnetisation_nonneg ⟨h0, h1.trans (by norm_num)⟩ hgb hR hk) a1 a2 a3 fun w hw' hG => a4 k w hk hw' hG⟩

/-- At `1 ≤ y`: `0 ≤ η ≤ D(y - 1)`. -/
private theorem massExcess_bounds {D : ℝ} (hd : 0 ≤ cutMass ε 1) (hD : cutMass ε 1 ≤ D) (hy : 1 ≤ runningMass ε g lam R) :
    0 ≤ massExcess ε g lam R ∧ massExcess ε g lam R ≤ D * (runningMass ε g lam R - 1) := by
  have h0 : 0 < runningMass ε g lam R := one_pos.trans_le hy
  have h1 : 0 ≤ 1 - 1 / runningMass ε g lam R := by rw [sub_nonneg, div_le_one h0]; exact hy
  have h2 : 1 - 1 / runningMass ε g lam R ≤ runningMass ε g lam R - 1 := by
    have h3 : 1 - 1 / runningMass ε g lam R = (runningMass ε g lam R - 1) / runningMass ε g lam R := by field_simp
    rw [h3]
    exact div_le_self (by linarith) hy
  exact ⟨mul_nonneg hd h1, mul_le_mul hD h2 h1 (hd.trans hD)⟩

/-- The critical field: at every length `R ≥ R_*` it is compared, with `η ≤ c₂²/8` and `η ≤ C₁g_R` and with a small coupling. The bound `gbar` of the coupling is any positive function of the
constants before it. -/
private theorem critical (gbar : ℝ → ℝ → ℝ → ℝ) (hgbar : ∀ a b c, 0 < gbar a b c) :
    ∃ c₂ C C₁ Rstar εstar : ℝ, 0 < c₂ ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 1 ≤ Rstar ∧ 0 < εstar ∧ ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ε ≤ 1 / 10 ∧ ∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧ IsFerroParam g (-criticalMass ε g) ∧ ∀ R : ℝ, Rstar ≤ R →
        0 < runningCoupling ε g (criticalMass ε g) R ∧ runningCoupling ε g (criticalMass ε g) R ≤ gbar c₂ C C₁ ∧ Compared c₂ C ε g (criticalMass ε g) R ∧
        0 ≤ massExcess ε g (criticalMass ε g) R ∧ massExcess ε g (criticalMass ε g) R ≤ c₂ ^ 2 / 8 ∧
        massExcess ε g (criticalMass ε g) R ≤ C₁ * runningCoupling ε g (criticalMass ε g) R := by
  obtain ⟨a, ha, D, hD, hd⟩ := exists_cutMass_bounds
  obtain ⟨Cw, ⟨c₂, C, hc, hC, H1⟩, C', H2⟩ := (compared.and criticalMassFlowCritical).exists
  have hb := forStaticConstants_bounds Cw (δ₀ := c₂ ^ 2 / (8 * D)) (by positivity) (G := fun _ => gbar c₂ C (D * |C'|)) (fun _ _ => hgbar _ _ _) fun _ _ => 1
  obtain ⟨K, -, h1, ⟨ε₁, hε₁, h2⟩, ⟨-, hδ⟩, ⟨-, hgw⟩, hRs⟩ := (H1.and (H2.and hb)).exists
  refine ⟨c₂, C, D * |C'|, K.Rstar, min ε₁ (1 / 10), hc, hC, by positivity, hRs, by positivity, fun ε h0 hε => ?_⟩
  have hε1 : ε ≤ 1 / 10 := (hε.trans_le (min_le_right _ _)).le
  refine ⟨hε1, fun g hg => ?_⟩
  obtain ⟨hwd, hgb, hw, hy, -⟩ := h2 ε h0 (hε.trans_le (min_le_left _ _)) g hg
  refine ⟨hwd, hgb, fun R hR => ?_⟩
  have hwR := hw R hR
  obtain ⟨hG, hcomp⟩ := h1 ε h0 hε1 g _ R hgb (by linarith) hwR
  obtain ⟨e0, e1⟩ := massExcess_bounds (ha.le.trans (hd ε h0 hε1).1) (hd ε h0 hε1).2 (hy R hR).1
  refine ⟨hG, hwR.coupling.trans hgw, hcomp, e0, e1.trans ?_, e1.trans ?_⟩
  · calc D * (runningMass ε g (criticalMass ε g) R - 1) ≤ D * (c₂ ^ 2 / (8 * D)) := mul_le_mul_of_nonneg_left (((le_abs_self _).trans hwR.mass).trans hδ) hD.le
      _ = c₂ ^ 2 / 8 := by field_simp
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    linarith [(hy R hR).2, mul_le_mul_of_nonneg_right (le_abs_self C') hG.le]

/-- The coupling of the critical field is bounded below at late lengths (e.thm.Alate). -/
private theorem coupling_lower : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ᶠ R in atTop, ε ≤ runningCoupling ε g (criticalMass ε g) R := by
  obtain ⟨R₀, -, H⟩ := lateRunningCoupling
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := H R₀ le_rfl
  refine ⟨min ε₀ (1 / C), by positivity, fun ε h0 h1 g hg => ?_⟩
  filter_upwards [eventually_ge_atTop (lateLengthWith 2 R₀ ε g)] with R hR
  have h2 := (abs_le.1 ((H ε h0 (h1.trans_le (min_le_left _ _)) g hg).2 R hR).2).1
  have h3 : C * ε ≤ 1 := by
    have := h1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have h4 : C * ε ^ 2 ≤ ε := by
    calc C * ε ^ 2 = C * ε * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h3 h0.le
      _ = ε := one_mul ε
  have h5 : 2 ≤ 2 * Real.pi ^ 2 / 9 := by nlinarith only [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right h5 h0.le]

end CriticalMagnetisation

open _root_.Phi44Eps.Proofs.CriticalMagnetisation

/-- **Proposition 13.3(i)** (`p.magn.bounds`, line 4790), first sentence. -/
theorem criticalMagnetisationVanishing : Phi44Eps.CriticalMagnetisation.partVanishing.Stmt := by
  obtain ⟨c₂, C, C₁, Rs, ε₁, hc, hC, -, hRs, hε₁, H⟩ := critical (fun _ _ _ => 1) fun _ _ _ => one_pos
  obtain ⟨ε₂, hε₂, L⟩ := coupling_lower
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hε g lam hgb hlam => ?_⟩
  obtain ⟨hε1, H⟩ := H ε h0.le (hε.trans_le (min_le_left _ _))
  obtain ⟨-, hgc, H⟩ := H g hgb.1
  have hε5 : ε ≤ 1 / 5 := by linarith
  have hlim := (spontaneousMagnetisationExists ε g (criticalMass ε g) h0.le hε5 hgb.1 fun ht => neg_pos.1 (hgc.2 ht)).2.2
  -- the spontaneous magnetisation vanishes at the critical mass
  have hzero : spontMagnetisation ε g (criticalMass ε g) = 0 := by
    set M := spontMagnetisation ε g (criticalMass ε g) with hM
    set B : ℝ := (c₂ ^ 2 + 16 * C / c₂ ^ 2) / ε with hB
    have hexp : 0 < 3 - alphaExp ε := by unfold alphaExp; linarith
    have hbound : ∀ᶠ R in atTop, R ^ (3 - alphaExp ε) * M ^ 2 ≤ B := by
      filter_upwards [L ε h0 (hε.trans_le (min_le_right _ _)) g hgb.1, eventually_ge_atTop Rs] with R hεG hR
      have hR0 : 0 < R := by linarith
      obtain ⟨hG, hG1, hcomp, -, hη, -⟩ := H R hR
      obtain ⟨q, hq⟩ := hcomp 0 le_rfl
      have h1 := hq.sq_le hG.le hC hc hη
      have e : scaledMagnetisation ε g (criticalMass ε g) R 0 ^ 2 = R ^ (3 - alphaExp ε) * M ^ 2 := by
        rw [scaledMagnetisation, ite_eq_left rfl, mul_pow, ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR0.le]
        congr 2
        push_cast
        ring
      rw [e] at h1
      have h2 : 0 ≤ R ^ (3 - alphaExp ε) * M ^ 2 := by positivity
      rw [hB, le_div_iff₀ h0]
      have h3 : 16 * C / c₂ ^ 2 * runningCoupling ε g (criticalMass ε g) R ≤ 16 * C / c₂ ^ 2 := mul_le_of_le_one_right (by positivity) hG1
      linarith [mul_le_mul_of_nonneg_right hεG h2]
    by_contra hne
    have h1 : Tendsto (fun R : ℝ => R ^ (3 - alphaExp ε) * M ^ 2) atTop atTop := (tendsto_rpow_atTop hexp).atTop_mul_const (by positivity)
    obtain ⟨R, h2, h3⟩ := (hbound.and (h1.eventually_gt_atTop B)).exists
    exact h3.not_ge h2
  rw [hzero] at hlim
  -- the magnetisation decreases in the mass
  have h1 : Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (uniformFieldMonotone ε h0.le hε5 g lam hgb 0 (Or.inl rfl) h hh).1.le
    · filter_upwards [self_mem_nhdsWithin] with h hh using (uniformFieldMonotone ε h0.le hε5 g _ hgc 0 (Or.inl rfl) h hh).2.2 lam hlam hgb
  exact ⟨h1, h1.limUnder_eq⟩

/-- **Proposition 13.3(i)** (`p.magn.bounds`, line 4790), second sentence, e.magn.isotherm. -/
theorem criticalMagnetisationIsotherm : Phi44Eps.CriticalMagnetisation.partIsotherm.Stmt := by
  -- the largest value of `t = g_R^{1/3}` for which the comparison gives the isotherm
  let τ : ℝ → ℝ → ℝ → ℝ := fun c₂ C C₁ => min (min 1 (c₂ ^ 2)) (min (1 / (8 * (|C| + 1))) (min (1 / (|C₁| + 1)) (1 / (2 * (2 * |C| + 4 / c₂ ^ 2 + 1)))))
  let γ : ℝ → ℝ → ℝ → ℝ := fun c₂ C C₁ => if c₂ = 0 then 1 else τ c₂ C C₁ ^ 3
  have hτ (c₂ C C₁ : ℝ) (h : c₂ ≠ 0) : 0 < τ c₂ C C₁ := by positivity
  obtain ⟨c₂, C, C₁, Rs, ε₁, hc, hC, hC₁, hRs, hε₁, H⟩ := critical γ fun c₂ C C₁ => by
    simp only [γ]
    split_ifs with h
    · exact one_pos
    · exact pow_pos (hτ _ _ _ h) 3
  refine ⟨Rs ^ (-3 : ℝ), √(6000 * C + 16 * C₁), ε₁, by positivity, hε₁, fun ε h0 hε g hg h R hh hhs hR => ?_⟩
  obtain ⟨hε1, H⟩ := H ε h0.le hε
  obtain ⟨hwd, hgc, H⟩ := H g hg
  have hα : 0 < 3 + alphaExp ε := by unfold alphaExp; linarith
  have hR0 : 0 < R := hR ▸ Real.rpow_pos_of_pos hh _
  have hRR : Rs ≤ R := by
    have hRs0 : 0 < Rs := by linarith
    have h1 : (Rs ^ (-3 : ℝ)) ^ (-(2 / (3 + alphaExp ε))) ≤ R := by
      rw [hR]
      exact Real.rpow_le_rpow_of_nonpos hh hhs (neg_nonpos.2 (by positivity))
    refine le_trans ?_ h1
    rw [← Real.rpow_mul hRs0.le]
    refine Real.self_le_rpow_of_one_le hRs ?_
    have e : -3 * -(2 / (3 + alphaExp ε)) = 6 / (3 + alphaExp ε) := by ring
    rw [e, one_le_div hα]
    unfold alphaExp
    linarith
  obtain ⟨hG, hGγ, hcomp, hη0, hη8, hη⟩ := H R hRR
  refine ⟨(spontaneousMagnetisationExists ε g _ h0.le (by linarith) hg hwd.criticalIsingMass).1 h hh, hwd.cutSusceptibility_lt_top R hR0, hG, ?_⟩
  obtain ⟨q, hq⟩ := hcomp 1 zero_le_one
  have hv : scaledMagnetisation ε g (criticalMass ε g) R 1 = R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g (criticalMass ε g) 0 h := by
    rw [scaledMagnetisation, ite_eq_right one_ne_zero, fieldAtLength_one h0.le hh hR]
  rw [hv] at hq
  rw [← rpow_length_eq h0.le hh hR]
  generalize runningCoupling ε g (criticalMass ε g) R = G at *
  generalize magnetisation ε g (criticalMass ε g) 0 h = M at *
  generalize massExcess ε g (criticalMass ε g) R = η at *
  -- `t = g_R^{1/3}`
  obtain ⟨t, ht, htG⟩ : ∃ t : ℝ, 0 < t ∧ G = t ^ 3 := ⟨G ^ (1 / 3 : ℝ), by positivity, by rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]; norm_num⟩
  have htτ : t ≤ τ c₂ C C₁ := by
    simp only [γ, hc.ne', ite_false, htG] at hGγ
    exact le_of_pow_le_pow_left₀ three_ne_zero (hτ _ _ _ hc.ne').le hGγ
  simp only [τ, abs_of_nonneg hC, abs_of_nonneg hC₁, le_min_iff] at htτ
  obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := htτ
  rw [le_div_iff₀ (by positivity)] at t3 t4 t5
  have hb := isotherm_bound (htG ▸ hq) ht hc hC hC₁ (htG ▸ hη) hη8 t1 t2 (by linarith) (by linarith) (by linarith) hη0
  have e1 : G ^ (-(1 / 3 : ℝ)) = t⁻¹ := by
    rw [htG, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; norm_num
  have e2 : G ^ (1 / 6 : ℝ) = √t := by
    rw [htG, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow]; norm_num
  have e3 : M / (R ^ (-((3 - alphaExp ε) / 2)) * t⁻¹) = t * (R ^ ((3 - alphaExp ε) / 2) * M) := by
    rw [Real.rpow_neg hR0.le]
    field_simp
  rw [e1, e2, e3, ← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt hb

/-- **Proposition 13.3(ii)** (`p.magn.bounds`, line 4790), e.magn.spont. -/
theorem spontaneousMagnetisation : Phi44Eps.SpontaneousMagnetisation.Stmt := by
  obtain ⟨a, ha, D, hD, hd⟩ := exists_cutMass_bounds
  filter_upwards [compared] with Cw ⟨c₂, C, hc, hC, H⟩
  have hb := forStaticConstants_bounds Cw (δ₀ := min 1 (c₂ ^ 2 / (8 * D))) (by positivity) (G := fun δ => min 1 ((a * δ / 2) ^ 2 / (16 * (C + 1))))
    (fun δ hδ => by positivity) fun _ _ => 0
  refine (H.and hb).mono ?_
  rintro K - ⟨H, ⟨hδ, hδ'⟩, ⟨-, hgw⟩, -⟩
  obtain ⟨hδ1, hδD⟩ := le_min_iff.1 hδ'
  obtain ⟨hgw1, hgw2⟩ := le_min_iff.1 hgw
  refine ⟨√(a * K.δ / 2 / 8), √(c₂ ^ 2 + 16 * C / c₂ ^ 2), by positivity, fun ε h0 h1 g lam R hgb hR hw hy => ?_⟩
  obtain ⟨hG, hcomp⟩ := H ε h0 h1 g lam R hgb hR hw
  obtain ⟨hd1, hd2⟩ := hd ε h0 h1
  refine ⟨(spontaneousMagnetisationExists ε g lam h0 (by linarith) hgb.1 fun ht => neg_pos.1 (hgb.2 ht)).2.2, hG, ?_⟩
  have hη2 : massExcess ε g lam R ≤ c₂ ^ 2 / 8 := by
    refine (massExcess_bounds (ha.le.trans hd1) hd2 (by linarith)).2.trans ?_
    rw [hy, add_sub_cancel_left]
    calc D * K.δ ≤ D * (c₂ ^ 2 / (8 * D)) := mul_le_mul_of_nonneg_left hδD hD.le
      _ = c₂ ^ 2 / 8 := by field_simp
  have hη1 : a * K.δ / 2 ≤ massExcess ε g lam R := by
    have e : massExcess ε g lam R = cutMass ε 1 * (K.δ / (1 + K.δ)) := by rw [massExcess, hy]; field_simp; ring
    rw [e, mul_div_assoc]
    exact mul_le_mul hd1 (div_le_div_of_nonneg_left hδ.le (by linarith) (by linarith)) (by positivity) (ha.le.trans hd1)
  have hG1 := hw.coupling.trans hgw1
  have hG2 := hw.coupling.trans hgw2
  obtain ⟨q, hq⟩ := hcomp 0 le_rfl
  have hv : scaledMagnetisation ε g lam R 0 = R ^ ((3 - alphaExp ε) / 2) * spontMagnetisation ε g lam := by rw [scaledMagnetisation, ite_eq_left rfl]
  have hv' : spontMagnetisation ε g lam = R ^ (-((3 - alphaExp ε) / 2)) * scaledMagnetisation ε g lam R 0 := by
    rw [hv, ← mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hv']
  have hP : 0 ≤ R ^ (-((3 - alphaExp ε) / 2)) := Real.rpow_nonneg hR.le _
  have hv0 := hq.nonneg
  generalize scaledMagnetisation ε g lam R 0 = v at *
  generalize runningCoupling ε g lam R = G at *
  generalize massExcess ε g lam R = η at *
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have up := hq.sq_le hG.le hC hc hη2
  have low := hq.le_sq hG hη (by linarith [sq_nonneg c₂]) (by
    rw [le_div_iff₀ (by positivity)] at hG2
    calc 16 * C * G ≤ G * (16 * (C + 1)) := by linarith
      _ ≤ (a * K.δ / 2) ^ 2 := hG2
      _ ≤ η ^ 2 := by gcongr)
  have hs : 0 < √G := Real.sqrt_pos.2 hG
  have e : G ^ (-(1 / 2 : ℝ)) = (√G)⁻¹ := by rw [Real.rpow_neg hG.le, Real.sqrt_eq_rpow]
  have e' : √(G * v ^ 2) = √G * v := by rw [Real.sqrt_mul hG.le, Real.sqrt_sq hv0]
  rw [e]
  constructor
  · have h2 : √(a * K.δ / 2 / 8) * (√G)⁻¹ ≤ v := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs, mul_comm v, ← e']
      exact Real.sqrt_le_sqrt (by linarith)
    calc _ = R ^ (-((3 - alphaExp ε) / 2)) * (√(a * K.δ / 2 / 8) * (√G)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hP
  · have h2 : v ≤ √(c₂ ^ 2 + 16 * C / c₂ ^ 2) * (√G)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs, mul_comm v, ← e']
      have h3 : 16 * C / c₂ ^ 2 * G ≤ 16 * C / c₂ ^ 2 := mul_le_of_le_one_right (by positivity) hG1
      exact Real.sqrt_le_sqrt (by linarith)
    calc _ ≤ R ^ (-((3 - alphaExp ε) / 2)) * (√(c₂ ^ 2 + 16 * C / c₂ ^ 2) * (√G)⁻¹) := mul_le_mul_of_nonneg_left h2 hP
      _ = _ := by ring

end Phi44Eps.Proofs
