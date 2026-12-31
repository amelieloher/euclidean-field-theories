module

public import Phi44.Proofs.P1.W2.Spectral
public import Phi44.Statements.S9.CriticalPoint
import Mathlib.Topology.Order.LeftRightNhds

/-! Combining the critical flow and covariance estimates at paper line 3417. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44.Proofs.W2

private theorem setupAnd {P Q : TunedSetup → Prop} (hp : TunedSetup.Eventually P)
    (hq : TunedSetup.Eventually Q) : TunedSetup.Eventually fun D => P D ∧ Q D := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hp, hq] with κ hp hq
  filter_upwards [hp, hq] with b hp hq
  intro hb hbodd
  filter_upwards [hp hb hbodd, hq hb hbodd] with θ hp hq
  intro n hn hratio
  filter_upwards [hp n hn hratio, hq n hn hratio] with C hp hq
  filter_upwards [hp, hq] with K hp hq
  exact ⟨hp, hq⟩

private theorem chooseSetup {P : TunedSetup → Prop} (h : TunedSetup.Eventually P) :
    ∃ D : TunedSetup, 1 < D.b ∧ P D := by
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 hκ
  let b := 2 * N + 3
  have hb : 1 < b := by dsimp [b]; omega
  have hbN : N ≤ b := by dsimp [b]; omega
  have ho : Odd b := ⟨N + 1, by dsimp [b]; omega⟩
  obtain ⟨θ, hθ, hθp⟩ := ((hN b hbN (zero_lt_one.trans hb) ho).and self_mem_nhdsWithin).exists
  have ht : 0 < θ := hθp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hn₀ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from by linarith [le_max_left (1 : ℝ) ((b : ℝ) ^ 2 / θ)])
  let Q := 2 * n
  have hQ : 0 < Q := Nat.mul_pos (by decide) hn₀
  have hratio : IsDepthRatio b θ Q := by
    refine ⟨ht, hQ, ⟨n, by dsimp [Q]; omega⟩, ?_⟩
    have hQ' : (n : ℝ) ≤ Q := by
      exact_mod_cast (show n ≤ Q from by dsimp [Q]; omega)
    have hn' := (le_max_left (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans hn.le
    exact ((le_max_right (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans hn.le).trans
      (hQ'.trans (le_self_pow₀ (hn'.trans hQ') (by norm_num)))
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', zero_lt_one.trans hb, hQ⟩, hb, hK'⟩

private theorem smallInterval {P : ℝ → Prop} (h : ∀ᶠ g in 𝓝[>] (0 : ℝ), P g) :
    ∃ δ > 0, ∀ g, 0 < g → g ≤ δ → P g := by
  obtain ⟨e, he, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨e / 2, div_pos he (by norm_num), fun g hg hg' => hP ⟨hg, hg'.trans_lt (by linarith)⟩⟩

/-- The covariance multiplier exceeds the continuum-stiffness multiplier
throughout the Brillouin zone, and by a uniform running-coupling bound on
`1 ≤ R |p|`. The setup and constants are fixed before `g`. -/
theorem criticalAnnulusExcess (hCov : CriticalCovariance.Stmt) (hFlow : CriticalFlow.Stmt)
    (hStiff : FlowStiffnessEq.Stmt) (hExists : TunedFlowExists.Stmt)
    (hPoint : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      ∃ G : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g G ∧
        ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
          0 ≤ latticeSymbol p * G p - (stiffness g)⁻¹ ∧
          ∀ R : ℝ, 1 ≤ R → 1 ≤ R * euclidNorm p →
            c / (g⁻¹ + Real.log R) ≤ latticeSymbol p * G p - (stiffness g)⁻¹ := by
  obtain ⟨D, hb, hc, hf, hs, hex⟩ := chooseSetup (setupAnd hCov (setupAnd hFlow (setupAnd hStiff hExists)))
  obtain ⟨K₁, hK₁, hc⟩ := hc
  obtain ⟨k, hk, K₂, hK₂, hf⟩ := hf
  obtain ⟨δ, hδ, hd⟩ := smallInterval (hc.and (hf.and (hs.and hex)))
  obtain ⟨δp, hδp, A, hA, B, hB, hPoint⟩ := hPoint
  let a := (48 * Real.pi ^ 2)⁻¹
  let ε₁ := a / (8 * K₁ * K₂)
  let ε₂ := a / (2 * K₂ * K₂)
  let J := max (1 : ℝ) (Real.log D.b)⁻¹
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0 < a := by unfold a; positivity
  have hε₁ : 0 < ε₁ := by unfold ε₁; positivity
  have hε₂ : 0 < ε₂ := by unfold ε₂; positivity
  refine ⟨min (min δ δp) (min ε₁ ε₂), lt_min (lt_min hδ hδp) (lt_min hε₁ hε₂),
    k / (J * (384 * Real.pi ^ 2)), by positivity, fun g hg hg' => ?_⟩
  have hgδ := hg'.trans ((min_le_left _ _).trans (min_le_left δ δp))
  have hgδp := hg'.trans ((min_le_left _ _).trans (min_le_right δ δp))
  have hgε₁ := hg'.trans ((min_le_right _ _).trans (min_le_left ε₁ ε₂))
  have hgε₂ := hg'.trans ((min_le_right _ _).trans (min_le_right ε₁ ε₂))
  obtain ⟨hc, hf, hs, hT⟩ := hd g hg hgδ
  obtain ⟨T⟩ := hT
  obtain ⟨hν₀, hg₀, hsize, he, hrec, hsum, ht, ν, hν, hdiff, htotal⟩ := hf.2 T
  have hνeq : ν = stiffness g := tendsto_nhds_unique hν (hs.2.2 T)
  have hνpos : 0 < ν := hνeq ▸ hs.2.1.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G, hG, _⟩ := hPoint g hg hgδp
  refine ⟨G, hG, ?_⟩
  filter_upwards [(hc.2 T).1 G hG] with p hp hpz
  let m := momentumLevel D.b (euclidNorm p)
  obtain ⟨hglo, hghi, hnum⟩ := hsize m
  have hden : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hgm : 0 ≤ T.critG m := (div_nonneg hk.le hden.le).trans hglo
  have hsmall : T.critG m ≤ K₂ * g := by
    refine hghi.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ (inv_pos.mpr hg) (le_add_of_nonneg_right (by positivity))).trans_eq (inv_inv g)) hK₂.le
  have hsmall₁ : K₁ * T.critG m ≤ a / 8 := by
    calc
      _ ≤ K₁ * (K₂ * ε₁) := by gcongr; exact hsmall.trans (mul_le_mul_of_nonneg_left hgε₁ hK₂.le)
      _ = _ := by dsimp only [ε₁]; field_simp
  have hsmall₂ : K₂ * T.critG m ≤ a / 2 := by
    calc
      _ ≤ K₂ * (K₂ * ε₂) := by gcongr; exact hsmall.trans (mul_le_mul_of_nonneg_left hgε₂ hK₂.le)
      _ = _ := by dsimp only [ε₂]; field_simp
  have hgaps := spectralExcess hgm (show 0 < T.critNu m by linarith [(abs_le.mp hnum).1])
    (show T.critNu m ≤ 2 by linarith [(abs_le.mp hnum).2]) hνpos (hp hpz) (hdiff m) hsmall₁ hsmall₂
  rw [hνeq] at hgaps
  refine ⟨(by positivity : 0 ≤ T.critG m / (384 * Real.pi ^ 2)).trans hgaps, fun R hR hr => ?_⟩
  have hm := momentumLevel_le_log hb hR hr
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hm' : (m : ℝ) ≤ J * Real.log R := by
    refine hm.trans ?_
    rw [div_eq_mul_inv, mul_comm (Real.log R)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
  have hden' : g⁻¹ + (m : ℝ) ≤ J * (g⁻¹ + Real.log R) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (inv_nonneg.mpr hg.le) (le_max_left _ _)) hm'
  refine le_trans ?_ hgaps
  calc
    _ = (k / (J * (g⁻¹ + Real.log R))) / (384 * Real.pi ^ 2) := by
      rw [div_div, div_div]
      congr 1
      ring
    _ ≤ (k / (g⁻¹ + m)) / (384 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hk.le hden hden') (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right hglo (by positivity)

end Phi44.Proofs.W2
