module

public import Phi44Eps.Proofs.S19.Chaos.Integrand
public import Phi44Eps.Statements.S19.ConstantStatements
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The integrand of (e.upper.region): the middle region

Paper `paper/phi44eps.tex`, lines 8507–8523. With `P = max(|p|,|p'|)`:
* `starIntegrand_le_mid`: the region `P ≤ κ/r`, where `σ_*` is compared with `|p|^α/d_r`;
* `mul_logIntegrand_le`: the product majorant of `(rP)^{2-α}` times the integrand of e.upper.log, which replaces the sum over shells.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

/-! ### The region `P ≤ κ/r` -/

private theorem abs_two_one_sub_cos (t : ℝ) : t ^ 2 - t ^ 4 ≤ 2 * (1 - Real.cos t) := by
  rcases le_total |t| 1 with h | h
  · have h2 := (abs_le.1 (Real.cos_bound h)).2
    have h3 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h3] at h2
    nlinarith [sq_nonneg (t ^ 2)]
  · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    nlinarith [Real.cos_le_one t]

private theorem le_lapSymbol (p : Space) : ‖p‖ ^ 2 * (1 - ‖p‖ ^ 2) ≤ lapSymbol p := by
  have h1 : ‖p‖ ^ 2 = ∑ k, p k ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ k, p k ^ 4 ≤ (‖p‖ ^ 2) ^ 2 := by
    rw [h1]
    refine (sum_congr rfl fun k _ => by ring : ∑ k, p k ^ 4 = ∑ k, (p k ^ 2) ^ 2).trans_le ?_
    exact sum_sq_le_sq_sum_of_nonneg fun k _ => sq_nonneg _
  have h3 : ∑ k, (p k ^ 2 - p k ^ 4) ≤ lapSymbol p := by
    rw [lapSymbol, mul_sum]
    exact sum_le_sum fun k _ => abs_two_one_sub_cos (p k)
  rw [sum_sub_distrib, ← h1] at h3
  linarith

/-- `s(q) ≥ (|q|^α/d_r)(1 - M (r|q|)^{2-α})` for `r|q| ≤ 1` (line 8511). -/
private theorem exists_s_lower : ∃ M > (0 : ℝ), ∀ {B : UpperBlock} {C₀ c₀ : ℝ}, BlockFacts C₀ c₀ B → ∀ q : Space, B.r * ‖q‖ ≤ 1 →
    ‖q‖ ^ B.α / B.d * (1 - M * (B.r * ‖q‖) ^ (2 - B.α)) ≤ B.s q := by
  obtain ⟨M, hM, hlow⟩ := exists_lower
  refine ⟨M + 1, by positivity, fun {B C₀ c₀} hB q hq => ?_⟩
  have hr := hB.contractive.pos
  have hd := mass_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hq0 := norm_nonneg q
  have hu0 : 0 ≤ B.r * ‖q‖ := mul_nonneg hr.le hq0
  have hqu : ‖q‖ ≤ B.r * ‖q‖ := le_mul_of_one_le_left hq0 hB.one_le
  set v := (B.r * ‖q‖) ^ (2 - B.α) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hu0 _
  have hqv : ‖q‖ ^ 2 ≤ v := by
    calc ‖q‖ ^ 2 ≤ (B.r * ‖q‖) ^ 2 := pow_le_pow_left₀ hq0 hqu 2
      _ = (B.r * ‖q‖) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ v := Real.rpow_le_rpow_of_exponent_ge_of_imp hu0 hq (by linarith) fun _ h => absurd h (by linarith)
  have hA : 0 ≤ ‖q‖ ^ B.α / B.d := div_nonneg (Real.rpow_nonneg hq0 _) hd.le
  rcases lt_or_ge (1 - M * v) 0 with h | h
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hA (by linarith)) (s_pos hB q).le
  · refine le_trans ?_ (hlow hB q)
    have ht1 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hq0 (hqu.trans hq)
    have hω : ‖q‖ ^ B.α * (1 - ‖q‖ ^ 2) ≤ latticeSymbol B.ε q := by
      have h1 : (‖q‖ ^ 2 * (1 - ‖q‖ ^ 2)) ^ (B.α / 2) ≤ latticeSymbol B.ε q :=
        Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (by linarith)) (le_lapSymbol q) (by linarith)
      refine le_trans ?_ h1
      rw [Real.mul_rpow (sq_nonneg _) (by linarith), ← Real.rpow_two, ← Real.rpow_mul hq0, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.rpow_two]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hq0 _)
      exact Real.self_le_rpow_of_le_one (by linarith) (by linarith [sq_nonneg ‖q‖]) (by linarith)
    calc ‖q‖ ^ B.α / B.d * (1 - (M + 1) * v) ≤ ‖q‖ ^ B.α / B.d * ((1 - ‖q‖ ^ 2) * (1 - M * v)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA
          nlinarith [mul_nonneg (sq_nonneg ‖q‖) (mul_nonneg hM.le hv0)]
      _ = ‖q‖ ^ B.α * (1 - ‖q‖ ^ 2) / B.d * (1 - M * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hω hd.le) h

/-- The numerical inequality behind the bound for `𝓜` (line 8517). -/
private theorem factor_expand {η w W : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 3 / 4) (hw : 0 ≤ w) (hW : w ≤ W) : (1 / (1 - η)) ^ 4 * (1 + w) ^ 2 ≤ 1 + 340 * η + 256 * (2 + W) * w := by
  have e1 : 1 / (1 - η) ≤ 1 + 4 * η := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have e2 : (1 / (1 - η)) ^ 4 ≤ (1 + 4 * η) ^ 4 := pow_le_pow_left₀ (one_div_nonneg.2 (by linarith)) e1 4
  have e3 : (1 + 4 * η) ^ 4 ≤ 1 + 340 * η := by
    have f2 : η ^ 2 ≤ 3 / 4 * η := by nlinarith
    have f3 : η ^ 3 ≤ 9 / 16 * η := by nlinarith [mul_nonneg h0 h0]
    have f4 : η ^ 4 ≤ 27 / 64 * η := by nlinarith [mul_nonneg h0 h0, pow_nonneg h0 3]
    nlinarith
  have e4 : (1 + w) ^ 2 ≤ 1 + (2 + W) * w := by nlinarith
  have e5 : 0 ≤ (2 + W) * w := mul_nonneg (by linarith) hw
  calc _ ≤ (1 + 340 * η) * (1 + (2 + W) * w) := mul_le_mul (e2.trans e3) e4 (sq_nonneg _) (by linarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 e5]

/-- The factor `𝓜` at `(1-η) |q|^α/d`. -/
private theorem modeFactor_scaled {d x y z η W : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (h0 : 0 ≤ η) (h1 : η ≤ 3 / 4) (hW : x / d + y / d ≤ W) :
    modeFactor ((1 - η) * (x / d)) ((1 - η) * (y / d)) ((1 - η) * (z / d)) ≤
      (1 + 340 * η + 256 * (2 + W) * (x / d + y / d)) * (d ^ 4 * (1 / (x * y * (x + y + z) ^ 2))) := by
  have hη : 0 < 1 - η := by linarith
  have hs : 0 < x + y + z := by positivity
  have hq : 0 < x / d + y / d := by positivity
  set w := (1 - η) * (x / d + y / d) with hw
  have hw0 : 0 ≤ w := (mul_pos hη hq).le
  have hw1 : w ≤ x / d + y / d := mul_le_of_le_one_left hq.le (by linarith)
  have e : modeFactor ((1 - η) * (x / d)) ((1 - η) * (y / d)) ((1 - η) * (z / d)) = (1 / (1 - η)) ^ 4 * (1 + w) ^ 2 * (d ^ 4 * (1 / (x * y * (x + y + z) ^ 2))) := by
    have e1 : 1 + (1 - η) * (x / d) + (1 - η) * (y / d) = 1 + w := by rw [hw]; ring
    have e2 : (1 - η) * (x / d) + (1 - η) * (y / d) + (1 - η) * (z / d) = (1 - η) * (x + y + z) / d := by ring
    rw [modeFactor, e1, e2]
    clear_value w
    generalize 1 - η = t at *
    generalize x + y + z = S at *
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ((factor_expand h0 h1 hw0 (hw1.trans hW)).trans ?_) (by positivity)
  have hW0 : 0 ≤ 256 * (2 + W) := by linarith
  linarith [mul_le_mul_of_nonneg_left hw1 hW0]

/-- The lower bound `σ_*(q) ≥ (1-η)|q|^α/d_r`, `η = θ + 2M U^{2-α}`, for `|q| ≤ 2P` and `U = rP` (line 8511). -/
private theorem star_lower {M P : ℝ} (hM : 0 < M) (hB : BlockFacts C₀ c₀ B) (hC₀ : 0 < C₀) (hP : 0 < P) (hU : 2 * (B.r * P) ≤ 1) {q : Space} (hq : ‖q‖ ≤ 2 * P)
    (hlow : B.r * ‖q‖ ≤ 1 → ‖q‖ ^ B.α / B.d * (1 - M * (B.r * ‖q‖) ^ (2 - B.α)) ≤ B.s q) :
    (1 - (C₀ * B.ε / B.ρ + M * (2 * (B.r * P) ^ (2 - B.α)))) * (‖q‖ ^ B.α / B.d) ≤ sigmaStar B C₀ q := by
  have hr := hB.contractive.pos
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hU0 : 0 < B.r * P := mul_pos hr hP
  have hq' : B.r * ‖q‖ ≤ 2 * (B.r * P) := by nlinarith
  set v := (B.r * P) ^ (2 - B.α)
  have hv0 : 0 ≤ v := Real.rpow_nonneg hU0.le _
  have h1 : (B.r * ‖q‖) ^ (2 - B.α) ≤ 2 * v := by
    calc (B.r * ‖q‖) ^ (2 - B.α) ≤ (2 * (B.r * P)) ^ (2 - B.α) := Real.rpow_le_rpow (mul_nonneg hr.le (norm_nonneg q)) hq' (by linarith)
      _ = 2 ^ (2 - B.α) * v := Real.mul_rpow zero_le_two hU0.le
      _ ≤ 2 ^ (1 : ℝ) * v := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) hv0
      _ = 2 * v := by rw [Real.rpow_one]
  have hA : 0 ≤ ‖q‖ ^ B.α / B.d := div_nonneg (Real.rpow_nonneg (norm_nonneg q) _) (mass_pos hB).le
  have h2 : ‖q‖ ^ B.α / B.d * (1 - M * (2 * v)) ≤ B.s q :=
    (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h1 hM.le]) hA).trans (hlow (hq'.trans hU))
  have hθ0 := theta_nonneg hB hC₀
  have hθ1 := eps_div_rho_le hB
  rw [sigmaStar]
  set θ := C₀ * B.ε / B.ρ
  set b := ‖q‖ ^ B.α / B.d
  calc (1 - (θ + M * (2 * v))) * b ≤ (1 - θ) * (b * (1 - M * (2 * v))) := by
        have h3 : 0 ≤ θ * (M * (2 * v)) * b := by positivity
        linarith
    _ ≤ (1 - θ) * B.s q := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- `|q|^α/d_r ≤ C (rP)^{2-α}` for `|q| ≤ P` and `rP ≤ 1` (line 8515). -/
private theorem norm_div_mass_le (F : ChaosFacts C₀ c₀ C B) (hC : 0 < C) {P : ℝ} (hP : 0 < P) (hU : B.r * P ≤ 1) {q : Space} (hq : ‖q‖ ≤ P) : ‖q‖ ^ B.α / B.d ≤ C * (B.r * P) ^ (2 - B.α) := by
  have hr := F.block.contractive.pos
  have hd := mass_pos F.block
  obtain ⟨a1, a2⟩ := alpha_mem F.block
  have h4 : ‖q‖ ^ B.α ≤ P ^ B.α := Real.rpow_le_rpow (norm_nonneg q) hq (by linarith)
  have h5 : B.r ^ B.α * P ^ B.α ≤ (B.r * P) ^ (2 - B.α) := by
    rw [← Real.mul_rpow hr.le hP.le]
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hr hP) hU (by linarith)
  rw [div_le_iff₀ hd]
  have h6 := mul_le_mul_of_nonneg_right F.mass_low (Real.rpow_nonneg hP.le B.α)
  have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC.le hd.le)
  linarith

/-- The region `P ≤ κ/r` (lines 8507–8519), with an absolute `κ`. -/
theorem starIntegrand_le_mid : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∀ C₀ C : ℝ, 0 < C₀ → 0 < C → ∃ A > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, ChaosFacts C₀ c₀ C B →
    ∀ p : Space × Space, p.1 ≠ 0 → p.2 ≠ 0 → B.r * max ‖p.1‖ ‖p.2‖ ≤ κ →
      starIntegrand B C₀ p ≤ (1 + A * (C₀ * B.ε / B.ρ + (B.r * max ‖p.1‖ ‖p.2‖) ^ (2 - B.α))) * (B.d ^ 4 * logIntegrand B.α p) := by
  obtain ⟨M, hM, hlow⟩ := exists_s_lower
  set a := 1 / (8 * (M + 1)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  refine ⟨min (1 / 2) (a ^ (5 / 2 : ℝ)), lt_min (by norm_num) (Real.rpow_pos_of_pos ha0 _), (min_le_left _ _).trans (by norm_num), fun C₀ C hC₀ hC => ?_⟩
  refine ⟨340 * (1 + 2 * M) + 256 * (2 + 2 * C) * (2 * C), by positivity, fun {B c₀} F p hp1 hp2 hP => ?_⟩
  have hB := F.block
  have hd := mass_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hn1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
  have hn2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
  have hP0 : 0 < max ‖p.1‖ ‖p.2‖ := lt_max_of_lt_left (norm_pos_iff.2 hp1)
  set P := max ‖p.1‖ ‖p.2‖
  have hU0 : 0 < B.r * P := mul_pos hB.contractive.pos hP0
  have hU2 : 2 * (B.r * P) ≤ 1 := by linarith [hP.trans (min_le_left _ _)]
  have g1 := norm_div_mass_le F hC hP0 (by linarith) hn1
  have g2 := norm_div_mass_le F hC hP0 (by linarith) hn2
  have l1 := star_lower hM hB hC₀ hP0 hU2 (by linarith) (hlow hB p.1)
  have l2 := star_lower hM hB hC₀ hP0 hU2 (by linarith) (hlow hB p.2)
  have l3 := star_lower hM hB hC₀ hP0 hU2 ((norm_add_le _ _).trans (by linarith : ‖p.1‖ + ‖p.2‖ ≤ 2 * P)) (hlow hB (p.1 + p.2))
  have hva : (B.r * P) ^ (2 - B.α) ≤ a := by
    calc (B.r * P) ^ (2 - B.α) ≤ (B.r * P) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hU0 (by linarith) (by linarith)
      _ ≤ (a ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow hU0.le (hP.trans (min_le_right _ _)) (by norm_num)
      _ = a := by rw [← Real.rpow_mul ha0.le]; norm_num
  have hv0 : 0 ≤ (B.r * P) ^ (2 - B.α) := Real.rpow_nonneg hU0.le _
  have hθ0 : 0 ≤ C₀ * B.ε / B.ρ := theta_nonneg hB hC₀
  have hθ1 : C₀ * B.ε / B.ρ ≤ 1 / 2 := eps_div_rho_le hB
  have h11 := star_le_one hB hC₀ (p.1 + p.2)
  have hf := starIntegrand_le_factor hB (C₀ := C₀) p
  have h8 : ‖-p.1 - p.2‖ = ‖p.1 + p.2‖ := by rw [← norm_neg (p.1 + p.2)]; congr 1; abel
  have hx : 0 < ‖p.1‖ ^ B.α := Real.rpow_pos_of_pos (norm_pos_iff.2 hp1) _
  have hy : 0 < ‖p.2‖ ^ B.α := Real.rpow_pos_of_pos (norm_pos_iff.2 hp2) _
  have hz : 0 ≤ ‖p.1 + p.2‖ ^ B.α := Real.rpow_nonneg (norm_nonneg _) _
  rw [logIntegrand, h8]
  generalize (B.r * P) ^ (2 - B.α) = v at *
  generalize C₀ * B.ε / B.ρ = θ at *
  generalize ‖p.1‖ ^ B.α = x at *
  generalize ‖p.2‖ ^ B.α = y at *
  generalize ‖p.1 + p.2‖ ^ B.α = z at *
  have hv1 : v ≤ 1 := hva.trans ha1
  have hMv : M * (2 * v) ≤ 1 / 4 := by
    have h1 : 8 * (M + 1) * v ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hva (show 0 ≤ 8 * (M + 1) by positivity)
      rwa [ha, mul_one_div_cancel (by positivity)] at h2
    linarith
  have hη0 : 0 ≤ θ + M * (2 * v) := by positivity
  have hη1 : θ + M * (2 * v) ≤ 3 / 4 := by linarith
  have hη2 : 0 < 1 - (θ + M * (2 * v)) := by linarith
  have hw : x / B.d + y / B.d ≤ 2 * C * v := by linarith
  have hW : x / B.d + y / B.d ≤ 2 * C := hw.trans (mul_le_of_le_one_right (by positivity) hv1)
  have hmono := modeFactor_mono (mul_pos hη2 (div_pos hx hd)) (mul_pos hη2 (div_pos hy hd)) (mul_nonneg hη2.le (div_nonneg hz hd.le)) l1 l2 l3 (l3.trans h11)
  refine hf.trans (hmono.trans ((modeFactor_scaled hd hx hy hz hη0 hη1 hW).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))
  have k1 : 256 * (2 + 2 * C) * (x / B.d + y / B.d) ≤ 256 * (2 + 2 * C) * (2 * C * v) := mul_le_mul_of_nonneg_left hw (by positivity)
  have k2 : 0 ≤ (340 * (2 * M) + 256 * (2 + 2 * C) * (2 * C)) * θ := by positivity
  have k3 : 0 ≤ 340 * v := by positivity
  linarith

/-! ### The product majorant -/

/-- The majorant of the term with `(rP)^{2-α}`, a function of `r p`. -/
@[expose] noncomputable def midProfile (q : Space) : ℝ := (Metric.closedBall (0 : Space) 1).indicator (fun q => ‖q‖ ^ (-(23 / 8) : ℝ)) q

/-- `(rP)^{2-α}/(|p|^α|p'|^α P^{2α}) ≤ r^{4α} (r|p| r|p'|)^{-23/8}` for `rP ≤ 1` and `α ≤ 31/20`; this replaces the sum over shells (line 8520). -/
theorem mul_logIntegrand_le {r α : ℝ} (hr : 0 < r) (h1 : 3 / 2 ≤ α) (h2 : α ≤ 31 / 20) (p : Space × Space) (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) (hP : r * max ‖p.1‖ ‖p.2‖ ≤ 1) :
    (r * max ‖p.1‖ ‖p.2‖) ^ (2 - α) * logIntegrand α p ≤ r ^ (4 * α) * (midProfile (r • p.1) * midProfile (r • p.2)) := by
  have hn1 := norm_pos_iff.2 hp1
  have hn2 := norm_pos_iff.2 hp2
  have hx : r * ‖p.1‖ ≤ r * max ‖p.1‖ ‖p.2‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le
  have hy : r * ‖p.2‖ ≤ r * max ‖p.1‖ ‖p.2‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hm (q : Space) (hq : r * ‖q‖ ≤ 1) : midProfile (r • q) = (r * ‖q‖) ^ (-(23 / 8) : ℝ) := by
    have e : ‖r • q‖ = r * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    rw [midProfile, Set.indicator_of_mem (by rwa [mem_closedBall_zero_iff, e]), e]
  rw [hm _ (hx.trans hP), hm _ (hy.trans hP)]
  have hu : 0 < r * ‖p.1‖ := mul_pos hr hn1
  have hu' : 0 < r * ‖p.2‖ := mul_pos hr hn2
  set P := max ‖p.1‖ ‖p.2‖ with hPd
  have hP0 : 0 < P := lt_max_of_lt_left hn1
  have hU : 0 < r * P := mul_pos hr hP0
  have hα : 0 ≤ α := by linarith
  have hpow : P ^ α ≤ ‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖-p.1 - p.2‖ ^ α := by
    have z1 := Real.rpow_nonneg (norm_nonneg p.1) α
    have z2 := Real.rpow_nonneg (norm_nonneg p.2) α
    have z3 := Real.rpow_nonneg (norm_nonneg (-p.1 - p.2)) α
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [hPd, h] <;> linarith
  have hx0 := Real.rpow_pos_of_pos hn1 α
  have hy0 := Real.rpow_pos_of_pos hn2 α
  have hL : logIntegrand α p ≤ r ^ (4 * α) * ((r * ‖p.1‖) ^ (-α) * (r * ‖p.2‖) ^ (-α) * (r * P) ^ (-(2 * α))) := by
    have e : r ^ (4 * α) * ((r * ‖p.1‖) ^ (-α) * (r * ‖p.2‖) ^ (-α) * (r * P) ^ (-(2 * α))) = 1 / (‖p.1‖ ^ α * ‖p.2‖ ^ α * (P ^ α) ^ 2) := by
      have hr' := Real.rpow_pos_of_pos hr α
      have hP' := Real.rpow_pos_of_pos hP0 α
      rw [Real.rpow_neg hu.le, Real.rpow_neg hu'.le, Real.rpow_neg hU.le, mul_comm 2 α, mul_comm 4 α, Real.rpow_mul hU.le, Real.rpow_mul hr.le, Real.mul_rpow hr.le hn1.le, Real.mul_rpow hr.le hn2.le,
        Real.mul_rpow hr.le hP0.le, Real.rpow_two, show (r ^ α) ^ (4 : ℝ) = (r ^ α) ^ 4 by exact_mod_cast Real.rpow_natCast (r ^ α) 4]
      field_simp
    rw [e]
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hP0.le _) hpow 2) (by positivity))
  set u := r * ‖p.1‖
  set u' := r * ‖p.2‖
  set U := r * P
  have hgeo : U ^ (2 - 3 * α) ≤ u ^ (1 - 3 / 2 * α) * u' ^ (1 - 3 / 2 * α) := by
    have h3 : u ^ (1 / 2 : ℝ) * u' ^ (1 / 2 : ℝ) ≤ U := by
      calc u ^ (1 / 2 : ℝ) * u' ^ (1 / 2 : ℝ) ≤ U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow hu.le hx (by norm_num)) (Real.rpow_le_rpow hu'.le hy (by norm_num)) (Real.rpow_nonneg hu'.le _) (Real.rpow_nonneg hU.le _)
        _ = U := by rw [← Real.rpow_add hU]; norm_num
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu.le, ← Real.rpow_mul hu'.le]
    congr 2 <;> ring
  have hend {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : x ^ (-α) * x ^ (1 - 3 / 2 * α) ≤ x ^ (-(23 / 8) : ℝ) := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  calc U ^ (2 - α) * logIntegrand α p ≤ U ^ (2 - α) * (r ^ (4 * α) * (u ^ (-α) * u' ^ (-α) * U ^ (-(2 * α)))) := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hU.le _)
    _ = r ^ (4 * α) * (u ^ (-α) * u' ^ (-α) * U ^ (2 - 3 * α)) := by
        rw [show 2 - 3 * α = (2 - α) + -(2 * α) by ring, Real.rpow_add hU]
        ring
    _ ≤ r ^ (4 * α) * (u ^ (-α) * u' ^ (-α) * (u ^ (1 - 3 / 2 * α) * u' ^ (1 - 3 / 2 * α))) := by gcongr
    _ = r ^ (4 * α) * ((u ^ (-α) * u ^ (1 - 3 / 2 * α)) * (u' ^ (-α) * u' ^ (1 - 3 / 2 * α))) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hend hu (hx.trans hP)) (hend hu' (hy.trans hP)) (by positivity) (by positivity)) (by positivity)

end Phi44Eps.Proofs.Chaos
