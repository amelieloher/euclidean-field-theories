module

public import SigmaModel.Proofs.Spin.Output.Window
public import SigmaModel.Proofs.Spin.Output.Graph

/-! Good output configurations lie within a single fixed-pole chart, L3322 and L5212. -/

public section

namespace SigmaModel.SpinOutput

open scoped Topology

/-- The open configuration region of small displacement from the central spin. -/
@[expose] def poleRegion {S : Finset Lattice} {n : ℕ} (p : S) (δ : ℝ) : Set (Config S n) :=
  {q | ∀ y, ‖(q y : Amb n) - q p‖ < δ}

theorem poleRegion_open {S : Finset Lattice} {n : ℕ} (p : S) (δ : ℝ) :
    IsOpen (poleRegion (n := n) p δ) := by
  have he : poleRegion (n := n) p δ =
      ⋂ y : S, {q | ‖(q y : Amb n) - q p‖ < δ} := by ext q; simp [poleRegion]
  rw [he]
  apply isOpen_iInter_of_finite
  intro y
  exact isOpen_lt (((continuous_subtype_val.comp (continuous_apply y)).sub
    (continuous_subtype_val.comp (continuous_apply p))).norm) continuous_const

theorem poleRegion_rotate {S : Finset Lattice} {n : ℕ} {p : S} {δ : ℝ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n) (hq : q ∈ poleRegion p δ) :
    rotConfig R q ∈ poleRegion p δ := by
  intro y
  change ‖R (q y : Amb n) - R (q p : Amb n)‖ < δ
  rw [← map_sub R, R.norm_map]
  exact hq y

/-- Uniform scale and cardinality estimates on good lifted output squares. -/
theorem output_scale_bound (a K : ℝ) :
    ∃ J b₀ : ℝ, 1 ≤ J ∧ 1 < b₀ ∧ ∀ b b' σ : ℝ, b₀ ≤ b → b₀ ≤ b' →
      |b' - b| ≤ K → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      let R := 400 * J * σ ^ 12
      1 ≤ σ ∧ 0 < spinNoise b ∧ spinNoise b ≤ 1 ∧ 1 ≤ Real.log b' ∧
      (spinNoise b')⁻¹ ≤ 2 * (spinNoise b)⁻¹ ∧
      R ≤ σ ^ 20 ∧ spinNoise b * (2 * σ ^ 20) < 1 ∧
      ∀ (o : Lattice) (n : ℕ) (p : spinWindow o (spinOutputRadius a b')),
        p.1 = o →
        (∀ q : Config (spinWindow o (spinOutputRadius a b')) n, spinGood b' 3 q →
          q ∈ poleRegion p (spinNoise b * R / 2)) ∧
        ((spinBonds (spinWindow o (spinOutputRadius a b'))).card : ℝ) ≤
          (2 * J + 1) ^ 4 * σ ^ 40 := by
  obtain ⟨J, b₁, hJ, hb₁, hcmp⟩ := strength_comparison a K
  obtain ⟨b₂, hb₂, hsmall⟩ := noise_small 20 (show 0 < (1 / 4 : ℝ) by norm_num)
  let b₀ := max (max b₁ b₂) (Real.exp (800 * J))
  have hb₀ : 1 < b₀ := hb₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨J, b₀, hJ, hb₀, ?_⟩
  intro b b' σ hb hb' hdiff hs hu R
  have h1 := (le_max_left b₁ b₂).trans (le_max_left (max b₁ b₂) (Real.exp (800 * J)))
  obtain ⟨hσ, hlog', hlog_le, hg', hi', hr⟩ := hcmp b b' σ (h1.trans hb) (h1.trans hb') hdiff hs
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hnoise : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr hbpos)
  have hnoise₁ : spinNoise b ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hb₀.le.trans hb))
  have hlog : 800 * J ≤ Real.log b := by
    rw [← Real.log_exp (800 * J)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hb)
  have hσJ : 400 * J ≤ σ := by linarith
  have hR : R ≤ σ ^ 20 := calc
    _ ≤ σ * σ ^ 12 := mul_le_mul_of_nonneg_right hσJ (by positivity)
    _ = σ ^ 13 := by ring
    _ ≤ _ := pow_le_pow_right₀ hσ (by decide)
  have hsm := hsmall b σ ((le_max_right b₁ b₂).trans ((le_max_left _ _).trans hb))
    (by linarith) hu
  have hsm' : spinNoise b * (2 * σ ^ 20) < 1 := by linarith
  refine ⟨hσ, hnoise, hnoise₁, hlog', hi', hR, hsm', fun o n p hp => ⟨?_, ?_⟩⟩
  · intro q hq y
    have hp' : p = ⟨o, spinWindow_centre o (spinOutputRadius a b')⟩ := Subtype.ext hp
    have h := output_chord q hq y
    rw [← hp'] at h
    have hlog_sq : Real.log b' ^ 2 ≤ 16 * σ ^ 2 := by
      nlinarith [sq_nonneg (4 * σ - Real.log b'), mul_nonneg
        (show 0 ≤ Real.log b' by linarith) (show 0 ≤ 4 * σ - Real.log b' by linarith)]
    have hh : 2 * (spinOutputRadius a b' : ℝ) * (3 * spinNoise b' * Real.log b' ^ 2) ≤
        2 * (J * σ ^ 10) * (3 * (2 * spinNoise b) * (16 * σ ^ 2)) := by
      have hp' : 0 ≤ spinNoise b' := inv_nonneg.mpr (Real.sqrt_nonneg _)
      gcongr
    refine h.trans_lt (hh.trans_lt ?_)
    change _ < spinNoise b * (400 * J * σ ^ 12) / 2
    have hpos : 0 < J * spinNoise b * σ ^ 12 := by positivity
    linear_combination 8 * hpos
  · have h := output_bonds_card o (spinOutputRadius a b')
    have hc : ((spinBonds (spinWindow o (spinOutputRadius a b'))).card : ℝ) ≤
        (2 * (spinOutputRadius a b' : ℝ) + 1) ^ 4 := by exact_mod_cast (by convert h using 1; ring)
    refine hc.trans ?_
    rw [show (2 * J + 1) ^ 4 * σ ^ 40 = ((2 * J + 1) * σ ^ 10) ^ 4 by ring]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [one_le_pow₀ hσ (n := 10)]

end SigmaModel.SpinOutput
