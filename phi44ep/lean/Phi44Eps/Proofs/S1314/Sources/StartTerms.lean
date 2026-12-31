module

public import Phi44Eps.Proofs.S1314.Sources.Slots
public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S1314.Sources.FlowPairing
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Phi44Eps.Proofs.S9.Transfer.Identities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivatives of `½ tr(Q ∂²W) + ½ ⟨∂W, Q ∂W⟩` at unit probes

Paper `paper/phi44eps.tex`, lines 5183–5190: "`r ∂_r log Z_r = ½ tr(Q_r ∂² log Z_r) + ½ ⟨∂ log Z_r, Q_r ∂ log Z_r⟩`. The derivatives of the right side of order at most four contain derivatives of `log Z_r` of order at most six. … If `j ≥ 3`, then every term contains a
derivative of `log Z_r` of order at least three". Each term is a bilinear functional paired with `Q_r` (`exists_flow_pairing`), and its values at two functions that decay around a site `y` are bounded by `exists_slot`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SourceFlow

open LinearEq

variable {s : ℕ}

/-! ### Sums over the sites -/

private noncomputable def cell (R : ℝ) (z : Site) : Site := fun k => ⌊2 * (z k : ℝ) / R⌋

private noncomputable def cellPoint (R : ℝ) (m : Site) : Space := (R / 2) • siteToSpace m

private theorem norm_le_of_coord {v : Space} {a : ℝ} (ha : 0 ≤ a) (h : ∀ k, |v k| ≤ a) : ‖v‖ ≤ 2 * a := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 (k : Fin 3) : ‖v k‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  rw [Fin.sum_univ_three]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg a]

private theorem norm_sub_cellPoint_le {R : ℝ} (hR : 0 < R) (z : Site) : ‖siteToSpace z - cellPoint R (cell R z)‖ ≤ R := by
  refine (norm_le_of_coord (a := R / 2) (by positivity) fun k => ?_).trans_eq (by ring)
  have h1 := Int.floor_le (2 * (z k : ℝ) / R)
  have h2 := Int.lt_floor_add_one (2 * (z k : ℝ) / R)
  have h3 : (siteToSpace z - cellPoint R (cell R z)) k = R / 2 * (2 * (z k : ℝ) / R - ⌊2 * (z k : ℝ) / R⌋) := by
    simp only [siteToSpace, cellPoint, cell, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [h3, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- `∑_y (1+|y/M-p|)^{-4} ≤ C M³`. -/
theorem exists_site_power_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ (p : Space) (F : Finset Site), ∑ y ∈ F, ((1 + ‖scaledSite M y - p‖) ^ 4)⁻¹ ≤ C * M ^ 3 := by
  classical
  obtain ⟨S, hS, h⟩ := BackPath.exists_tsum_weight_le
  refine ⟨27 * 81 * S, by positivity, fun M hM p F => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 (x : Site) : ((1 + ‖scaledSite M x - p‖) ^ 4)⁻¹ ≤ 81 * ((1 + ‖siteToSpace (cell M x) - (2 : ℝ) • p‖) ^ 4)⁻¹ := by
    have h2 := norm_sub_cellPoint_le hM0 x
    have h3 : siteToSpace (cell M x) - (2 : ℝ) • p = (2 : ℝ) • (M⁻¹ • (cellPoint M (cell M x) - siteToSpace x) + (scaledSite M x - p)) := by
      rw [scaledSite, cellPoint, smul_sub, smul_smul, show M⁻¹ * (M / 2) = 1 / 2 by field_simp, sub_add_sub_cancel, smul_sub, smul_smul]
      norm_num
    have h4 : ‖siteToSpace (cell M x) - (2 : ℝ) • p‖ ≤ 2 * (1 + ‖scaledSite M x - p‖) := by
      rw [h3, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) (by norm_num)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_iff₀ hM0, mul_one, norm_sub_rev]
      exact h2
    have h5 : 1 + ‖siteToSpace (cell M x) - (2 : ℝ) • p‖ ≤ 3 * (1 + ‖scaledSite M x - p‖) := by linarith [norm_nonneg (scaledSite M x - p)]
    have h6 := pow_le_pow_left₀ (by positivity) h5 4
    rw [mul_pow] at h6
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have h7 (G : Finset Site) : ∑ m ∈ G, ((1 + ‖siteToSpace m - (2 : ℝ) • p‖) ^ 4)⁻¹ ≤ S := by
    have h8 := (ENNReal.sum_le_tsum G).trans (h ((2 : ℝ) • p) 4 le_rfl)
    have h9 (m : Site) : ENNReal.ofReal ((1 + ‖siteToSpace m - (2 : ℝ) • p‖)⁻¹) ^ 4 = ENNReal.ofReal (((1 + ‖siteToSpace m - (2 : ℝ) • p‖) ^ 4)⁻¹) := by
      rw [← ENNReal.ofReal_pow (by positivity), inv_pow]
    simp only [h9] at h8
    rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_le_ofReal_iff hS] at h8
  calc _ ≤ ∑ x ∈ F, 81 * ((1 + ‖siteToSpace (cell M x) - (2 : ℝ) • p‖) ^ 4)⁻¹ := sum_le_sum fun x _ => h1 x
    _ = ∑ m ∈ F.image (cell M), ∑ x ∈ F with cell M x = m, 81 * ((1 + ‖siteToSpace (cell M x) - (2 : ℝ) • p‖) ^ 4)⁻¹ :=
        (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx) _).symm
    _ ≤ ∑ m ∈ F.image (cell M), 27 * M ^ 3 * (81 * ((1 + ‖siteToSpace m - (2 : ℝ) • p‖) ^ 4)⁻¹) := by
        refine sum_le_sum fun m _ => ?_
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Derivatives.card_le_of_ball hM (cellPoint M m) _ fun z hz => ?_) (by positivity)
        rw [← (mem_filter.1 hz).2]
        exact norm_sub_cellPoint_le hM0 z
    _ = 27 * 81 * M ^ 3 * ∑ m ∈ F.image (cell M), ((1 + ‖siteToSpace m - (2 : ℝ) • p‖) ^ 4)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ 27 * 81 * M ^ 3 * S := mul_le_mul_of_nonneg_left (h7 _) (by positivity)
    _ = _ := by ring

private theorem factor_le_one (m : ℕ) (a y : Space) : ((1 + ‖a - y‖) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

private theorem spread_le_factor (m : ℕ) (a : Fin s → Space) (y : Space) (i : Fin s) : spread m a y ≤ ((1 + ‖a i - y‖) ^ m)⁻¹ := by
  rw [spread, ← mul_prod_erase univ _ (mem_univ i)]
  exact mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun _ _ => by positivity) fun j _ => factor_le_one m _ _)

private theorem spread_le_diam (m : ℕ) (a : Fin (s + 1) → Space) (y : Space) : spread m a y ≤ ((1 + configDiam a) ^ m)⁻¹ := by
  obtain ⟨i, j, hij⟩ := Derivatives.exists_configDiam_le a
  have hd := Derivatives.configDiam_nonneg a
  by_cases h : i = j
  · have h0 : configDiam a = 0 := le_antisymm (by simpa [h] using hij) hd
    rw [h0, add_zero, one_pow, inv_one]
    exact prod_le_one₀ (fun _ _ => by positivity) fun j _ => factor_le_one m _ _
  · have h1 : spread m a y ≤ ((1 + ‖a i - y‖) ^ m)⁻¹ * ((1 + ‖a j - y‖) ^ m)⁻¹ := by
      rw [spread, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.2 ⟨fun e => h e.symm, mem_univ j⟩), ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun _ _ => by positivity) fun j _ => factor_le_one m _ _)
    refine h1.trans ?_
    rw [← mul_inv, ← mul_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ m)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (a i) y (a j)
    rw [norm_sub_rev y] at h2
    nlinarith only [h2, hij, norm_nonneg (a i - y), norm_nonneg (a j - y), mul_nonneg (norm_nonneg (a i - y)) (norm_nonneg (a j - y))]

/-- The sum over the site around which the two functions decay. -/
theorem exists_spread_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ {s : ℕ} (a : Fin (s + 1) → Space) (F : Finset Site),
    ∑ y ∈ F, (1 + ‖scaledSite M y - a 0‖) ^ 41 * spread 1000 a (scaledSite M y) ≤ C * M ^ 3 * ((1 + configDiam a) ^ 500)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_site_power_sum
  refine ⟨C, hC, fun M hM s a F => ?_⟩
  have hd := Derivatives.configDiam_nonneg a
  have h1 (y : Space) : (1 + ‖y - a 0‖) ^ 41 * spread 1000 a y ≤ ((1 + ‖y - a 0‖) ^ 4)⁻¹ * ((1 + configDiam a) ^ 500)⁻¹ := by
    have e : spread 1000 a y = spread 500 a y * spread 500 a y := by
      simp only [spread, ← prod_mul_distrib, ← mul_inv, ← pow_add]
    have h2 := spread_le_factor 500 a y 0
    rw [norm_sub_rev] at h2
    have h3 : (1 + ‖y - a 0‖) ^ 41 * ((1 + ‖y - a 0‖) ^ 500)⁻¹ ≤ ((1 + ‖y - a 0‖) ^ 4)⁻¹ := by
      have h4 : (1 : ℝ) ≤ 1 + ‖y - a 0‖ := le_add_of_nonneg_right (norm_nonneg _)
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ h4 (by norm_num)
    have hs0 := (spread_pos 500 a y).le
    rw [e, ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3) (spread_le_diam 500 a y) hs0 (by positivity)
  calc _ ≤ ∑ y ∈ F, ((1 + ‖scaledSite M y - a 0‖) ^ 4)⁻¹ * ((1 + configDiam a) ^ 500)⁻¹ := sum_le_sum fun y _ => h1 _
    _ = (∑ y ∈ F, ((1 + ‖scaledSite M y - a 0‖) ^ 4)⁻¹) * ((1 + configDiam a) ^ 500)⁻¹ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h M hM _ F) (by positivity)

/-! ### Two directions that decay around one site -/

/-- A derivative is linear in its last direction. -/
theorem linear_snoc {W : SourceJet} (hW : IsSourceJet W) {h : Field} (hh : IsSource h) {v : Fin s → Field} (hv : ∀ i, (v i).support.Finite) : IsFiniteLinear fun u => W (s + 1) h (Fin.snoc (α := fun _ => Field) v u) := fun u u' b b' hu hu' => by
  have e (w : Field) : (Fin.snoc (α := fun _ => Field) v w : Fin (s + 1) → Field) = Function.update (Fin.snoc (α := fun _ => Field) v 0) (Fin.last s) w := (Fin.update_snoc_last (α := fun _ : Fin (s + 1) => Field) 0 v w).symm
  have h1 := hW.linear (s + 1) (by omega) h hh (Fin.snoc (α := fun _ => Field) v 0) (Transfer.finite_snoc hv (by rw [Function.support_zero]; exact Set.finite_empty)) (Fin.last s) u u' b b' hu hu'
  rw [← e, ← e, ← e] at h1
  exact h1

/-- A derivative is linear in the last direction but one. -/
theorem linear_second_last {W : SourceJet} (hW : IsSourceJet W) {h : Field} (hh : IsSource h) {v : Fin s → Field} (hv : ∀ i, (v i).support.Finite) {B : Field} (hB : B.support.Finite) :
    IsFiniteLinear fun u => W (s + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v u) B) := fun u u' b b' hu hu' => by
  have e (w : Field) : (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v w) B : Fin (s + 1 + 1) → Field) =
      Function.update (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v 0) B) (Fin.last s).castSucc w := by
    rw [← Fin.snoc_update, Fin.update_snoc_last]
  have h0 : ∀ i, ((Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v 0) B : Fin (s + 1 + 1) → Field) i).support.Finite :=
    Transfer.finite_snoc (Transfer.finite_snoc hv (by rw [Function.support_zero]; exact Set.finite_empty)) hB
  have h1 := hW.linear (s + 1 + 1) (by omega) h hh _ h0 (Fin.last s).castSucc u u' b b' hu hu'
  rw [← e, ← e, ← e] at h1
  exact h1

/-- The term of the trace. -/
theorem exists_two_slots (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K γ ε M : ℝ} {W : SourceJet} {h : Field}, UnitBounds K γ W ε M h → IsSourceJet W → 1 ≤ M → IsSource h → ∀ {a : Fin s → Space} {v : Fin s → Field}, (∀ i, IsUnitProbe ε M (M • a i) (v i)) →
    ∀ {p : Space} {D : ℝ}, 0 ≤ D → (∀ i, ‖a i - p‖ ≤ D) → ∀ (y : Site) {A B : Field}, A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) →
    |W (s + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v A) B)| ≤
      C * (K * γ * (1 + sourceAmplitude ε M (M • p) h) ^ 40 * (1 + D) ^ 40 * ((1 + ‖scaledSite M y - p‖) ^ 41 * spread 1000 a (scaledSite M y))) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_slot (s + 1) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := exists_soft (40 + 1000)
  refine ⟨C₂ * C₁, by positivity, fun {K γ ε M W h} H hW hM hh {a v} hv {p D} hD ha y {A B} hAf hBf hA hB => ?_⟩
  have hM0 : 0 < M := by linarith
  have hA0 : 0 ≤ sourceAmplitude ε M (M • p) h := amplitudeFrom_nonneg hM0 fun _ => norm_nonneg _
  have hK := H.nonneg
  have hγ := H.coupling
  set Y := scaledSite M y
  have hsp := (spread_pos 1000 a Y).le
  let c : ℝ := C₁ * (K * γ * (1 + sourceAmplitude ε M (M • p) h) ^ 40 * (1 + D) ^ 40 * ((1 + ‖Y - p‖) * spread 1000 a Y))
  have hc : 0 ≤ c := by positivity
  have hlin := linear_second_last hW hh (fun i => Derivatives.probe_finite (hv i)) hBf
  have hprobe (b : Space) (u : Field) (hu : IsUnitProbe ε M (M • b) u) : |W (s + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v u) B)| ≤ c * ((1 + ‖b - p‖) ^ 40 * ((1 + ‖Y - b‖) ^ 1000)⁻¹) := by
    have h3 := h1 H hW hM hh (a := Fin.snoc (α := fun _ => Space) a b) (v := Fin.snoc (α := fun _ => Field) v u) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact hu
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hv i) (p := p) (D := D + ‖b - p‖) (by positivity) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        linarith only [hD]
      · rw [Fin.snoc_castSucc]
        linarith only [ha i, norm_nonneg (b - p)]) y hBf hB
    have e1 : slotCoupling γ (s + 1) = γ := ite_eq_left (by omega)
    have e2 : ampPower (s + 1) = 40 := by
      rw [ampPower, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e1, e2, spread_snoc, norm_sub_rev b Y] at h3
    refine h3.trans ?_
    have h4 : (1 + (D + ‖b - p‖)) ^ 40 ≤ (1 + D) ^ 40 * (1 + ‖b - p‖) ^ 40 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [norm_nonneg (b - p), hD, mul_nonneg hD (norm_nonneg (b - p))]) _
    calc _ ≤ C₁ * (K * γ * (1 + sourceAmplitude ε M (M • p) h) ^ 40 * ((1 + D) ^ 40 * (1 + ‖b - p‖) ^ 40) * ((1 + ‖Y - p‖) * (spread 1000 a Y * ((1 + ‖Y - b‖) ^ 1000)⁻¹))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)) hC₁
      _ = _ := by
        change _ = C₁ * (K * γ * (1 + sourceAmplitude ε M (M • p) h) ^ 40 * (1 + D) ^ 40 * ((1 + ‖Y - p‖) * spread 1000 a Y)) * ((1 + ‖b - p‖) ^ 40 * ((1 + ‖Y - b‖) ^ 1000)⁻¹)
        generalize (1 + D) ^ 40 = x
        generalize (1 + sourceAmplitude ε M (M • p) h) ^ 40 = z
        generalize (1 + ‖b - p‖) ^ 40 = t
        generalize ((1 + ‖Y - b‖) ^ 1000)⁻¹ = w
        ring
  have hslow : SlowFn (40 + 1000) fun b => c * ((1 + ‖b - p‖) ^ 40 * ((1 + ‖Y - b‖) ^ 1000)⁻¹) := by
    refine SlowFn.const_mul (SlowFn.mul (n := 40) ?_ (slowFn_inv Y 1000) (fun _ => by positivity) fun _ => by positivity) hc
    simpa only [one_mul] using (slowFn_dist p).pow (fun _ => by positivity) 40
  refine (h2 hM hlin hslow hprobe y hAf hA).trans_eq ?_
  simp only [c, Y, sub_self, norm_zero, add_zero, one_pow, inv_one, mul_one]
  rw [pow_succ (1 + ‖scaledSite M y - p‖) 40]
  generalize (1 + D) ^ 40 = x
  generalize (1 + sourceAmplitude ε M (M • p) h) ^ 40 = z
  generalize (1 + ‖scaledSite M y - p‖) ^ 40 = t
  ring

end Phi44Eps.Proofs.SourceFlow
