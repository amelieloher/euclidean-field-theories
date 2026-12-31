module

public import Phi44.Statements.P1b.FiniteLength
public import Phi44.Statements.S1314.Ratio
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.P1b.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Stiffness and mobility at length R

Proposition 1.3, paper lines 228–237 and 5361–5367. The bands of Theorem 14.1
give normalized limits after multiplying the ratios by `log R`.
-/

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace Phi44.Proofs

private noncomputable def band (D : TunedSetup) (R : ℝ) : ℕ :=
  ⌊Real.logb (D.b : ℝ) R⌋₊

private theorem band_tendsto (D : TunedSetup) (hb : 1 < (D.b : ℝ)) :
    Tendsto (band D) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop hb)

private theorem mem_band (D : TunedSetup) (hb : 1 < (D.b : ℝ)) :
    ∀ᶠ R in atTop, R ∈ Set.Icc (D.ell (band D R)) (D.ell (band D R + 1)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRpos := zero_lt_one.trans_le hR
  change (D.b : ℝ) ^ band D R ≤ R ∧ R ≤ (D.b : ℝ) ^ (band D R + 1)
  simp only [← Real.rpow_natCast]
  exact ⟨(Real.le_logb_iff_rpow_le hb hRpos).mp (Nat.floor_le (Real.logb_nonneg hb hR)),
    ((Real.logb_lt_iff_lt_rpow hb hRpos).mp (by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _)).le⟩

/-- Divide the reciprocal estimate of Proposition 9.5 (line 2919) by the level. -/
private theorem inverse_flow_limit {g beta C : ℝ} (hg : 0 < g)
    (G : ℕ → ℝ)
    (hG : ∀ m : ℕ, |1 / G m - (1 / g + beta * m)| ≤ C * (1 + Real.log (1 + g * m))) :
    Tendsto (fun m : ℕ => (1 / G m) / (m : ℝ)) atTop (𝓝 beta) := by
  have hx : Tendsto (fun m : ℕ => 1 + g * (m : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hg)
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 / g)
  have hlog : Tendsto (fun m : ℕ => Real.log (1 + g * m) / (m : ℝ)) atTop (𝓝 0) := by
    have hgconst : Tendsto (fun _ : ℕ => g) atTop (𝓝 g) := tendsto_const_nhds
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx).mul
      ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).add hgconst)
    rw [zero_add, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hpos : 0 < 1 + g * (m : ℝ) := by positivity
    change Real.log (1 + g * m) / (1 + g * m) * (1 / (m : ℝ) + g) = _
    field_simp
  have hbound : Tendsto (fun m : ℕ => C * ((1 + Real.log (1 + g * m)) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa only [← add_div, add_zero, mul_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).add hlog).const_mul C
  have herror : Tendsto (fun m : ℕ => (1 / G m - (1 / g + beta * m)) / (m : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hG m) (Nat.cast_nonneg m)
  have hbeta : Tendsto (fun _ : ℕ => beta) atTop (𝓝 beta) := tendsto_const_nhds
  have h := herror.add (hconst.add hbeta)
  rw [zero_add, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  change (1 / G m - (1 / g + beta * m)) / (m : ℝ) + (1 / g / (m : ℝ) + beta) = _
  field_simp
  ring

/-- The limit of `g_m log R` at line 5362, with β_* from line 2116. -/
private theorem band_flow_limit (D : TunedSetup) (hb : 1 < (D.b : ℝ))
    {g C : ℝ} (hg : 0 < g) (G : ℕ → ℝ)
    (hG : ∀ m : ℕ, |1 / G m - (1 / g + betaStar D.b * m)| ≤ C * (1 + Real.log (1 + g * m))) :
    Tendsto (fun R : ℝ => G (band D R) * Real.log R) atTop (𝓝 (8 * Real.pi ^ 2 / 9)) := by
  have hlogb := (Real.log_pos hb).ne'
  have hm : Tendsto (fun R : ℝ => (band D R : ℝ) / Real.log R) atTop
      (𝓝 (1 / Real.log D.b)) := by
    refine ((tendsto_nat_floor_div_atTop.comp (Real.tendsto_logb_atTop hb)).div_const _).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hlog := (Real.log_pos hR).ne'
    change ((band D R : ℝ) / (Real.log R / Real.log D.b)) / Real.log D.b = _
    field_simp
  have hinv := (inverse_flow_limit hg G hG |>.comp (band_tendsto D hb)).mul hm
  have hscale : betaStar D.b * (1 / Real.log D.b) = 9 / (8 * Real.pi ^ 2) := by
    unfold betaStar
    field_simp [Real.pi_ne_zero]
  rw [hscale] at hinv
  have hinv' : Tendsto (fun R : ℝ => (1 / G (band D R)) / Real.log R)
      atTop (𝓝 (9 / (8 * Real.pi ^ 2))) := by
    refine hinv.congr' ?_
    filter_upwards [(band_tendsto D hb).eventually_ne_atTop 0] with R hm
    have hm' : (band D R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    change (1 / G (band D R)) / (band D R : ℝ) * ((band D R : ℝ) / Real.log R) = _
    rw [div_mul_div_cancel₀ hm']
  have hpos : (0 : ℝ) < 9 / (8 * Real.pi ^ 2) := by positivity
  convert hinv'.inv₀ hpos.ne' using 1
  · ext R
    simp only [div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv, mul_comm]
  · field_simp [Real.pi_ne_zero]

/-- Uniform errors on the bands in (e.ratio2nu) and (e.ratio2eta), lines 5071 and 5076. -/
private theorem band_ratio_limit (D : TunedSetup) (hb : 1 < (D.b : ℝ))
    (G : ℕ → ℝ) (A : ℝ → ℂ) (a : ℝ)
    (hG : Tendsto (fun R => G (band D R) * Real.log R) atTop (𝓝 (8 * Real.pi ^ 2 / 9)))
    (hA : ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
      ‖A R - ((a * G m : ℝ) : ℂ)‖ ≤ ε * G m) :
    Tendsto (fun R => A R * (Real.log R : ℂ)) atTop (𝓝 ((a * (8 * Real.pi ^ 2 / 9) : ℝ) : ℂ)) := by
  let k : ℝ := 8 * Real.pi ^ 2 / 9
  have hk : 0 < k := by dsimp [k]; positivity
  have herr : Tendsto (fun R => (A R - ((a * G (band D R) : ℝ) : ℂ)) * (Real.log R : ℂ))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := hA (ε / (2 * (k + 1))) (by positivity)
    filter_upwards [mem_band D hb, (band_tendsto D hb).eventually_ge_atTop m₀,
      hG.eventually_lt_const (lt_add_one k), eventually_gt_atTop (1 : ℝ)] with R hR hm hupper hR'
    have hlog : 0 < Real.log R := Real.log_pos hR'
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog.le]
    calc
      _ ≤ (ε / (2 * (k + 1)) * G (band D R)) * Real.log R :=
        mul_le_mul_of_nonneg_right (hm₀ _ hm _ hR) hlog.le
      _ = ε / (2 * (k + 1)) * (G (band D R) * Real.log R) := mul_assoc _ _ _
      _ < ε / (2 * (k + 1)) * (k + 1) := by gcongr
      _ < ε := by calc
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  have hmain := Complex.continuous_ofReal.continuousAt.tendsto.comp (hG.const_mul a)
  refine (herr.add hmain).congr ?_ |>.trans_eq (by simp only [zero_add])
  intro R
  change (A R - ((a * G (band D R) : ℝ) : ℂ)) * (Real.log R : ℂ) +
    ((a * (G (band D R) * Real.log R) : ℝ) : ℂ) = _
  push_cast
  ring

private theorem littleO_invLog_of_mul_log {F : ℝ → ℂ}
    (h : Tendsto (fun R => F R * (Real.log R : ℂ)) atTop (𝓝 0)) :
    F =o[atTop] (fun R => 1 / Real.log R) := by
  have hc : F =o[atTop] (fun R : ℝ => ((1 / Real.log R : ℝ) : ℂ)) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR hz
      exact False.elim ((by
        exact_mod_cast one_div_ne_zero (Real.log_pos hR).ne' :
          ((1 / Real.log R : ℝ) : ℂ) ≠ 0) hz)
    · simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_inv, div_eq_mul_inv, one_mul, inv_inv] using h
  refine IsLittleO.of_bound fun ε hε => ?_
  simpa only [Complex.norm_real] using hc.bound hε

private theorem stiffness_asymptotic (V : ℝ → ℂ) {v : ℂ} (hv : v ≠ 0)
    (h : Tendsto (fun R => (1 - V R / v) * (Real.log R : ℂ)) atTop (𝓝 (1 / 54))) :
    (fun R => V R - v * ((1 - 1 / (54 * Real.log R) : ℝ) : ℂ)) =o[atTop]
      (fun R => 1 / Real.log R) := by
  apply littleO_invLog_of_mul_log
  have ht := (tendsto_const_nhds (x := (1 / 54 : ℂ)).sub h).const_mul v
  rw [sub_self, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hlog : (Real.log R : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hR).ne'
  push_cast
  field_simp
  ring

/-- At line 5366, the normalized mobility correction uses the exact quotient
`(η(R) - η∞) / η∞ = A(R) / (1 - A(R))`. -/
private theorem mobility_asymptotic (E : ℝ → ℂ) {e : ℂ} (he : e ≠ 0) (c : ℝ)
    (hne : ∀ᶠ R in atTop, E R ≠ 0)
    (h : Tendsto (fun R => (1 - e / E R) * (Real.log R : ℂ)) atTop (𝓝 (c : ℂ))) :
    (fun R => E R - e * ((1 + c / Real.log R : ℝ) : ℂ)) =o[atTop]
      (fun R => 1 / Real.log R) := by
  let A : ℝ → ℂ := fun R => 1 - e / E R
  have hinv : Tendsto (fun R : ℝ => ((Real.log R)⁻¹ : ℂ)) atTop (𝓝 0) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    change Tendsto (fun R : ℝ => (((Real.log R)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) at ht
    simpa only [Complex.ofReal_zero, Complex.ofReal_inv] using ht
  have hA : Tendsto A atTop (𝓝 0) := by
    have ht := h.mul hinv
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hlog : (Real.log R : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hR).ne'
    change _ = 1 - e / E R
    rw [mul_assoc, mul_inv_cancel₀ hlog, mul_one]
  have hden : Tendsto (fun R => 1 - A R) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hA
  apply littleO_invLog_of_mul_log
  have ht := ((h.div hden one_ne_zero).sub (tendsto_const_nhds (x := (c : ℂ)))).const_mul e
  rw [div_one, sub_self, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hne, eventually_gt_atTop (1 : ℝ)] with R hR hR'
  have hlog : (Real.log R : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hR').ne'
  change e * ((1 - e / E R) * (Real.log R : ℂ) / (1 - (1 - e / E R)) - c) = _
  rw [sub_sub_cancel]
  push_cast
  field_simp
  ring

private theorem exists_depth_ratio (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, ∃ _hQ : 0 < Q, IsDepthRatio b θ Q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hn₁ : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnpos : 0 < n := by exact_mod_cast (zero_lt_one.trans hn₁)
  refine ⟨n + n, Nat.add_pos_left hnpos _, hθ, Nat.add_pos_left hnpos _, ⟨n, rfl⟩, ?_⟩
  have hnQ : (n : ℝ) ≤ ((n + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n n
  have hQ₁ : (1 : ℝ) ≤ ((n + n : ℕ) : ℝ) := hn₁.le.trans hnQ
  exact ((le_max_right _ _).trans hn.le).trans (hnQ.trans (le_self_pow₀ hQ₁ (by decide)))

/-- Proposition 1.3 from Theorem 14.1, the critical flow, and existence of the two constructions. -/
public theorem finiteLengthStiffnessMobility_of
    (h1 : FiniteLengthRatio.Stmt) (h2 : CriticalFlow.Stmt) (h3 : TunedFlowExists.Stmt)
    (h4 : CriticalLangevinExists.Stmt) (h5 : LatticeNoiseWithInitialField.Stmt) :
    FiniteLengthStiffnessMobility.Stmt := by
  unfold FiniteLengthRatio.Stmt TunedSetup.Eventually at h1
  unfold CriticalFlow.Stmt TunedSetup.Eventually at h2
  unfold TunedFlowExists.Stmt TunedSetup.Eventually at h3
  have hk := h1.and (h2.and h3)
  obtain ⟨kap, hk1, hk2, hk3⟩ := hk.exists
  have hbs := ((hk1.and (hk2.and hk3)).and (eventually_gt_atTop (1 : ℕ)))
  obtain ⟨b, ⟨⟨hb1, hb2, hb3⟩, hb⟩, hodd⟩ := (hbs.and_frequently Nat.frequently_odd).exists
  have hbpos : 0 < b := zero_lt_one.trans hb
  have hθs := (hb1 hbpos hodd).and ((hb2 hbpos hodd).and (hb3 hbpos hodd))
  have hθpos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, ⟨hθ1, hθ2, hθ3⟩, hθ⟩ := (hθs.and hθpos).exists
  obtain ⟨Q, hQ, hratio⟩ := exists_depth_ratio b hθ
  obtain ⟨Cbar, hC1, hC2, hC3⟩ := ((hθ1 Q hQ hratio).and
    ((hθ2 Q hQ hratio).and (hθ3 Q hQ hratio))).exists
  obtain ⟨K', hK1, hK2, hK3⟩ := (hC1.and (hC2.and hC3)).exists
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hbpos, hQ⟩
  have hb' : 1 < (D.b : ℝ) := by exact_mod_cast hb
  obtain ⟨_, _, _, _, hflow⟩ := hK2
  obtain ⟨g₁, hg₁, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hK1.and (hflow.and hK3))
  obtain ⟨g₂, hg₂, hexists⟩ := h4
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, ?_⟩
  intro g hg
  have hg1 : g ∈ Set.Ioo 0 g₁ := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg2 : g ∈ Set.Ioo 0 g₂ := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  obtain ⟨⟨hobjects, hη, hratios⟩, hflowg, ⟨T⟩⟩ := hsmall hg1
  refine ⟨hobjects, hη, ?_, ?_⟩
  · obtain ⟨hLaw, hsolution⟩ := hexists g hg2
    obtain ⟨Ω, mΩ, P, ξ, φ₀, hP, hξ, hφ₀, hind⟩ :=
      h5 (criticalLaw g) hLaw.isProbabilityMeasure_criticalLaw
    obtain ⟨φ, _, hφ⟩ := @hsolution Ω mΩ P hP ξ φ₀ hξ hφ₀ hind
    exact ⟨Ω, mΩ, P, ξ, φ, hP, hφ⟩
  · intro Ω _ P _ ξ φ hφ
    obtain ⟨hsymbol, hband⟩ := hratios T Ω P ξ φ hφ
    obtain ⟨_, _, _, _, hreciprocal, _⟩ := hflowg.2 T
    have hG := band_flow_limit D hb' hg.1 T.critG hreciprocal
    refine ⟨hsymbol, ?_, ?_⟩
    · have h := band_ratio_limit D hb' T.critG (fun R => 1 - dynStiffnessAt φ P R / (stiffness g : ℂ))
          (1 / (48 * Real.pi ^ 2)) hG (by
        intro ε hε
        obtain ⟨m₀, hm₀⟩ := hband ε hε
        exact ⟨m₀, fun m hm R hR => by simpa only [one_div_mul_eq_div] using (hm₀ m hm R hR).1⟩)
      have hc : (1 / (48 * Real.pi ^ 2) : ℝ) * (8 * Real.pi ^ 2 / 9) = 1 / 54 := by
        field_simp [Real.pi_ne_zero]
        ring
      rw [hc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
      exact stiffness_asymptotic _ (by exact_mod_cast hobjects.stiffness_pos.ne') h
    · have h := band_ratio_limit D hb' T.critG (fun R => 1 - (criticalMobility g : ℂ) / dynMobilityAt φ P R)
          (Real.log (4 / 3) / (8 * Real.pi ^ 2)) hG (by
        intro ε hε
        obtain ⟨m₀, hm₀⟩ := hband ε hε
        exact ⟨m₀, fun m hm R hR => (hm₀ m hm R hR).2⟩)
      have hc : Real.log (4 / 3) / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 / 9) =
          Real.log (4 / 3) / 9 := by
        field_simp [Real.pi_ne_zero]
      rw [hc] at h
      have hne : ∀ᶠ R : ℝ in atTop, dynMobilityAt φ P R ≠ 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hsym : dynSymbolInv φ P R 0 ≠ 0 := by
          intro hzero
          have hp := ((hsymbol R hR).inv_real_pos 0).2
          rw [hzero, Complex.zero_re] at hp
          exact (lt_irrefl _ hp)
        have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        unfold dynMobilityAt dynSymbol
        exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ hR') (inv_ne_zero hsym))
      have hηne : (criticalMobility g : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
      refine (mobility_asymptotic _ hηne _ hne h).congr_left ?_
      intro R
      rw [div_div]

end Phi44.Proofs
