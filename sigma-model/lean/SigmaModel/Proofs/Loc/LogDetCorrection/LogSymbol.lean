module

public import SigmaModel.Proofs.Loc.LogDetCorrection.SymbolBounds
public import SigmaModel.Proofs.Loc.LogDetCorrection.SmoothSymbol
public import SigmaModel.Proofs.Obs.FreeStep.PeriodicBox
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The order-two derivative bounds for `LocLogDetCorrection.Stmt` (L3136). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open Filter Function Metric Set FreeStep
open scoped Topology

/-- Real-valued logarithmic correction, viewed as a complex Fourier multiplier. -/
@[expose] noncomputable def logCorrection (κ : Lattice → ℝ) (p : Fin 2 → ℝ) : ℂ :=
  (Real.log (formSymbol κ p) - Real.log (formSymbol laplaceForm p) : ℝ)

@[simp] theorem logCorrection_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    logCorrection κ 0 = 0 := by
  have hz := hκ.elliptic 0 (fun _ => by simp [Real.pi_nonneg])
  simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, mul_one,
    sub_self, Finset.sum_const_zero, mul_zero] at hz
  rw [logCorrection, le_antisymm hz.2 hz.1, LaplaceForm.proof.2]
  simp [latticeSymbol]

private theorem complexLog_sub_bound {z w : ℂ} {b : ℝ}
    (hb : 0 < b) (hz : b ≤ z.re) (hw : b ≤ w.re) :
    ‖Complex.log z - Complex.log w‖ ≤ b⁻¹ * ‖z - w‖ := by
  let S : Set ℂ := {u | b ≤ u.re}
  have hS : Convex ℝ S := (convex_Ici b).linear_preimage Complex.reCLM.toLinearMap
  have hslit (u : ℂ) (hu : u ∈ S) : u ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hb.trans_le hu))
  refine hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun u hu => (Complex.hasStrictFDerivAt_log_real (hslit u hu)).differentiableAt) ?_ hw hz
  intro u hu
  rw [(Complex.hasStrictFDerivAt_log_real (hslit u hu)).hasFDerivAt.fderiv,
    norm_smul, norm_inv]
  have h : b ≤ ‖u‖ := hu.trans (Complex.re_le_norm _)
  exact (mul_le_mul ((inv_le_inv₀ (hb.trans_le h) hb).2 h)
    ContinuousLinearMap.norm_id_le (norm_nonneg _) (inv_nonneg.mpr hb.le)).trans_eq (mul_one _)

private theorem norm_realEmbedding : ‖realEmbedding‖ ≤ 1 := by
  apply realEmbedding.opNorm_le_bound zero_le_one
  intro p
  rw [norm_realEmbedding_apply, one_mul]

private theorem local_log_bound {F G : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (hlap : IsForm G laplaceForm)
    {p : Fin 2 → ℝ} {d c A : ℝ} (hd : 0 < d) (hc : 0 < c) (hp₀ : p ≠ 0)
    (hball : ∀ z ∈ ball (realEmbedding p) (d * ‖p‖),
      (z ∈ Bg.momentumStrip (F.rate / 8) ∧ z ∈ Bg.momentumStrip (G.rate / 8)) ∧
      (c * ‖p‖ ^ 2 ≤ (waveSymbol κ z).re ∧ c * ‖p‖ ^ 2 ≤ (waveSymbol laplaceForm z).re) ∧
      ‖waveSymbol κ z - waveSymbol laplaceForm z‖ ≤ A * ‖p‖ ^ 4)
    (j : ℕ) :
    ‖iteratedFDeriv ℝ j (logCorrection κ) p‖ ≤
      ((A / c) * (4 ^ j / d) ^ j) * ‖p‖ ^ ((2 : ℤ) - (j : ℤ)) := by
  let r := ‖p‖
  have hr : 0 < r := norm_pos_iff.mpr hp₀
  let S := ball (realEmbedding p) (d * r)
  have hS : S ∈ 𝓝 (realEmbedding p) := ball_mem_nhds _ (mul_pos hd hr)
  let H (z : Fin 2 → ℂ) := Complex.log (waveSymbol κ z) - Complex.log (waveSymbol laplaceForm z)
  have hpos : 0 < c * r ^ 2 := by positivity
  have hH : ContDiffOn ℂ (↑(⊤ : ℕ∞)) H S := by
    intro z hz
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, _⟩ := hball z hz
    have hk := (waveSymbol_contDiffOn hκ).contDiffAt ((isOpen_strip _).mem_nhds h₁)
    have hl := (waveSymbol_contDiffOn hlap).contDiffAt ((isOpen_strip _).mem_nhds h₂)
    exact (((Complex.contDiffAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inl (hpos.trans_le h₃)))).comp z hk).sub
      ((Complex.contDiffAt_log (Complex.mem_slitPlane_iff.mpr
        (Or.inl (hpos.trans_le h₄)))).comp z hl)).contDiffWithinAt
  have hav : ∀ z ∈ S, ‖H z‖ ≤ (A / c) * r ^ 2 := by
    intro z hz
    obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := hball z hz
    calc
      _ ≤ (c * r ^ 2)⁻¹ * ‖waveSymbol κ z - waveSymbol laplaceForm z‖ :=
        complexLog_sub_bound hpos h₁ h₂
      _ ≤ (c * r ^ 2)⁻¹ * (A * r ^ 4) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by field_simp
  have heq : logCorrection κ =ᶠ[𝓝 p] H ∘ realEmbedding := by
    filter_upwards [realEmbedding.continuous.continuousAt.preimage_mem_nhds hS] with q hq
    obtain ⟨_, ⟨h₁, h₂⟩, _⟩ := hball (realEmbedding q) hq
    rw [waveSymbol_realEmbedding hκ, Complex.ofReal_re] at h₁
    rw [waveSymbol_realEmbedding hlap, Complex.ofReal_re] at h₂
    simp only [logCorrection, comp_apply, H, waveSymbol_realEmbedding hκ,
      waveSymbol_realEmbedding hlap, ← Complex.ofReal_log (hpos.trans_le h₁).le,
      ← Complex.ofReal_log (hpos.trans_le h₂).le, Complex.ofReal_sub]
  have hcont := hH.contDiffAt hS
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (norm_iteratedFDeriv_real_comp norm_realEmbedding (hcont.of_le (by simp))).trans ?_
  refine (norm_iteratedFDeriv_complex_ball (mul_pos hd hr) hH hav j).trans_eq ?_
  rw [zpow_sub₀ hr.ne', zpow_natCast, show
    (4 : ℝ) ^ j / (d * r) = (4 ^ j / d) / r by ring, div_pow]
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  rfl

theorem logCorrection_orderTwo (F : FormClass) : ∃ B : ℝ, 0 < B ∧
    ∀ κ, IsForm F κ → ∀ j ≤ 6, ∀ p : Fin 2 → ℝ, p ≠ 0 → (∀ i, |p i| ≤ Real.pi) →
      ‖iteratedFDeriv ℝ j (logCorrection κ) p‖ ≤ B * ‖p‖ ^ ((2 : ℤ) - (j : ℤ)) := by
  obtain ⟨G, hlap⟩ := LaplaceForm.proof.1
  obtain ⟨d₁, c₁, A₁, hd₁, hc₁, hA₁, hb₁⟩ := waveSymbol_disk_bounds F
  obtain ⟨d₂, c₂, A₂, hd₂, hc₂, hA₂, hb₂⟩ := waveSymbol_disk_bounds G
  let d := min d₁ d₂
  let c := min c₁ c₂
  let A := A₁ + A₂
  have hd : 0 < d := lt_min hd₁ hd₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hA : 0 ≤ A := add_nonneg hA₁ hA₂
  let b (j : ℕ) := (A / c) * (4 ^ j / d) ^ j
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  refine ⟨1 + ∑ j ∈ Finset.range 7, b j, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => hb j), ?_⟩
  intro κ hκ j hj p hp₀ hp
  have hball (z : Fin 2 → ℂ) (hz : z ∈ ball (realEmbedding p) (d * ‖p‖)) :=
    show (z ∈ Bg.momentumStrip (F.rate / 8) ∧ z ∈ Bg.momentumStrip (G.rate / 8)) ∧
      (c * ‖p‖ ^ 2 ≤ (waveSymbol κ z).re ∧ c * ‖p‖ ^ 2 ≤ (waveSymbol laplaceForm z).re) ∧
      ‖waveSymbol κ z - waveSymbol laplaceForm z‖ ≤ A * ‖p‖ ^ 4 from by
    let v := z - realEmbedding p
    have hze : realEmbedding p + v = z := by simp [v]
    have hv : ‖v‖ ≤ d * ‖p‖ := (show ‖v‖ < d * ‖p‖ by
      simpa only [v, mem_ball, dist_eq_norm] using hz).le
    obtain ⟨hs₁, h₁, hq₁⟩ := hb₁ κ hκ p v hp
      (hv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    obtain ⟨hs₂, h₂, hq₂⟩ := hb₂ _ hlap p v hp
      (hv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    rw [hze] at hs₁ h₁ hq₁ hs₂ h₂ hq₂
    refine ⟨⟨hs₁, hs₂⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h₁
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h₂
    · rw [add_mul]
      calc
        _ ≤ ‖waveSymbol κ z - momentumSquare z‖ + ‖momentumSquare z - waveSymbol laplaceForm z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add hq₁ (by rwa [norm_sub_rev])
  refine (local_log_bound hκ hlap hd hc hp₀ hball j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := Finset.single_le_sum (f := b) (fun i _ => hb i)
    (Finset.mem_range.mpr (show j < 7 by omega))
  linarith only [hh]

end SigmaModel.LocLogDetCorrectionAnalysis
