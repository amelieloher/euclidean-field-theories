module

public import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.Extension.Main
import Phi44Eps.Proofs.S9.Derivatives.Sites

/-!
# The bound of the values at `δ_x` by the norm

Paper `paper/phi44eps.tex`, line 3104: "The norm bounds single values". A finite norm `[T]_{n,r}` gives `|∂ⁿT(h)[δ_{x₁},…,δ_{x_n}]| ≤ C A^{40n} (1+|x_i|)^{40n} (1+diam x)^{40n-400}` for `|h| ≤ A(1+|·|)`, with one constant for `r` in a compact interval
(`exists_value_bound`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### The bound -/

private theorem growsBy_iterated {A : ℝ} {h : Field} (hh : GrowsBy A h) (l : List (Fin 3)) : GrowsBy (3 ^ l.length * A) (iteratedLatticeDiff l h) := by
  induction l with
  | nil => simpa [iteratedLatticeDiff] using hh
  | cons k l ih =>
    intro x
    have h1 := ih x
    have h2 := ih (x + Pi.single k 1)
    have h3 : siteWeight (x + Pi.single k 1) ≤ 2 * siteWeight x := by
      refine (weight_add_le _ _).trans_eq ?_
      have : siteWeight (Pi.single k 1 : Site) = 2 := by
        have e : siteToSpace (Pi.single k 1 : Site) = EuclideanSpace.single k 1 := by
          ext j
          by_cases hj : j = k
          · subst hj; simp [siteToSpace]
          · simp [siteToSpace, hj]
        rw [siteWeight, siteNorm, e, PiLp.norm_single, norm_one]
        norm_num
      rw [this, mul_comm]
    have hA : 0 ≤ 3 ^ l.length * A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) (siteWeight_pos x)
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    change |iteratedLatticeDiff l h (x + Pi.single k 1) - iteratedLatticeDiff l h x| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [List.length_cons, pow_succ]
    linarith

private theorem differenceAmplitude_le (ε : ℝ) {r A : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) {h : Field} (hh : GrowsBy A h) (x : Site) :
    differenceAmplitude ε r (siteToSpace x) h ≤ r ^ ((3 + alphaExp ε) / 2) * (r ^ 3 * (9 * A)) * siteWeight x := by
  have hr0 := one_pos.trans_le hr
  have hs : 0 ≤ r ^ ((3 + alphaExp ε) / 2) := Real.rpow_nonneg hr0.le _
  have hW := siteWeight_pos x
  refine ciSup_le fun p => ciSup_le fun z => ?_
  have hd : 0 ≤ ‖siteToSpace z - siteToSpace x‖ / r := by positivity
  rw [div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg (pow_nonneg hr0.le _), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  have hp : (p.1 : ℕ) ≤ 2 := by omega
  have h1 := growsBy_iterated hh (List.ofFn p.2) z
  rw [List.length_ofFn] at h1
  have h2 : (3 : ℝ) ^ (p.1 : ℕ) ≤ 9 := (pow_le_pow_right₀ (by norm_num) hp).trans_eq (by norm_num)
  have h3 : siteWeight z ≤ siteWeight x * (r * (1 + ‖siteToSpace z - siteToSpace x‖ / r)) := by
    refine (weight_le_mul_sub z x).trans (mul_le_mul_of_nonneg_left ?_ hW.le)
    rw [siteWeight, siteNorm_sub, mul_add, mul_div_cancel₀ _ hr0.ne', mul_one]
    linarith
  calc r ^ (p.1 : ℕ) * |iteratedLatticeDiff (List.ofFn p.2) h z| ≤ r ^ 2 * (9 * A * (siteWeight x * (r * (1 + ‖siteToSpace z - siteToSpace x‖ / r)))) := by
        refine mul_le_mul (pow_le_pow_right₀ hr hp) (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hA) h3 (siteWeight_pos z).le (by positivity))) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem diam_scaled {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : 1 ≤ R) (x : Fin n → Site) : (1 + siteDiam x) / R ≤ 1 + configDiam fun i => scaledSite r (x i) := by
  have hR0 := one_pos.trans_le hR
  have h0 : 0 ≤ configDiam fun i => scaledSite r (x i) := Metric.diam_nonneg
  have h1 : siteDiam x ≤ R * configDiam fun i => scaledSite r (x i) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hR0.le h0) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have h2 := Derivatives.norm_sub_le_configDiam (fun i => scaledSite r (x i)) i j
    simp only [scaledSite, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr.le] at h2
    rw [inv_mul_le_iff₀ hr] at h2
    rw [dist_eq_norm]
    exact h2.trans (mul_le_mul_of_nonneg_right hrR h0)
  rw [div_le_iff₀ hR0]
  nlinarith

/-- **The values at `δ_x`** (e.src.point): with one constant for the lengths `r ∈ [1,R]` and all families with a norm at most `M`. -/
theorem exists_value_bound {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (hn : 1 ≤ n) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc 1 R, ∀ T : SourceJet, (∀ h, IsSource h → IsLinearAt T n h) → jetNorm ε r T n ≤ ENNReal.ofReal M →
      ∀ A, 1 ≤ A → ∀ h, GrowsBy A h → ∀ (x : Fin n → Site) (i : Fin n),
        |T n h (deltas x)| ≤ C * A ^ (40 * n) * ((siteWeight (x i) * (1 + siteDiam x)) ^ (40 * n) * ((1 + siteDiam x) ^ 400)⁻¹) := by
  obtain ⟨C₁, hC₁, hF⟩ := formPointBound n hn
  obtain ⟨C₂, hE⟩ := latticeExtension
  obtain ⟨κ, hκ, hq⟩ := exists_delta_test hR
  have hR0 := one_pos.trans_le hR
  set s : ℝ := (3 + alphaExp ε) / 2
  have hs : 0 ≤ s := by
    have : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
    simp only [s]; linarith
  set K : ℝ := 1 + |C₂| * (R ^ s * (R ^ 3 * 9))
  have hRs : 0 < R ^ s := Real.rpow_pos_of_pos hR0 _
  have hK : 0 < K := by positivity
  refine ⟨((R ^ (-s) * κ) ^ n)⁻¹ * (C₁ * R ^ 400 * K ^ (40 * n) * |M|), by positivity, fun r hr T hT hM A hA h hh x i => ?_⟩
  have hr0 := one_pos.trans_le hr.1
  have hA0 := one_pos.trans_le hA
  obtain ⟨E, hE1, hE2, -, -⟩ := hE ε hε r hr.1
  choose q hq1 hq2 using hq r hr
  have hsrc := isSource_of_growsBy hh
  obtain ⟨hE3, hE4⟩ := hE2 h hsrc
  have hD : 0 ≤ siteDiam x := Metric.diam_nonneg
  have hWi := one_le_weight (x i)
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr0 _
  have hrsR : r ^ s ≤ R ^ s := Real.rpow_le_rpow hr0.le hr.2 hs
  have hamp (j : Fin n) : c2Amplitude (E h) (scaledSite r (x j)) ≤ |C₂| * (R ^ s * (R ^ 3 * 9)) * (A * (siteWeight (x i) * (1 + siteDiam x))) := by
    have h1 := hE4 (scaledSite r (x j))
    rw [scaledSite, smul_inv_smul₀ hr0.ne'] at h1
    have h2 := differenceAmplitude_le ε hr.1 hA0.le hh (x j)
    have h3 : 0 ≤ differenceAmplitude ε r (siteToSpace (x j)) h :=
      Real.iSup_nonneg fun p => amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _
    calc _ ≤ |C₂| * differenceAmplitude ε r (siteToSpace (x j)) h := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h3)
      _ ≤ |C₂| * (R ^ s * (R ^ 3 * (9 * A)) * (siteWeight (x i) * (1 + siteDiam x))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg _)
        refine mul_le_mul (mul_le_mul hrsR (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr.2 3) (by positivity)) (by positivity) hRs.le) (weight_le_diam x i j) (siteWeight_pos _).le (by positivity)
      _ = _ := by ring
  have hB : 1 ≤ A * (siteWeight (x i) * (1 + siteDiam x)) := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hWi (by linarith))
  have hsup : 1 + ⨆ j, c2Amplitude (E h) (scaledSite r (x j)) ≤ K * (A * (siteWeight (x i) * (1 + siteDiam x))) := by
    have : Nonempty (Fin n) := ⟨i⟩
    have := ciSup_le hamp
    simp only [K]
    rw [add_mul, one_mul]
    linarith
  have hsup0 : 0 ≤ 1 + ⨆ j, c2Amplitude (E h) (scaledSite r (x j)) :=
    add_nonneg zero_le_one (Real.iSup_nonneg fun j => Real.iSup_nonneg fun p => Real.iSup_nonneg fun z => by positivity)
  have hdiam := diam_scaled hr0 hr.2 hR x
  have hdiam0 : 0 < (1 + siteDiam x) / R := by positivity
  have h1 := (hF (jetForm ε r T n) (isMultilinear_jetForm hr.1 hT) (E h) (fun j => scaledSite r (x j)) (fun j => q (x j)) hE3 fun j => hq1 (x j)).trans (mul_le_mul' le_rfl hM)
  have h2 : jetForm ε r T n (E h) (fun j => q (x j)) = (r ^ (-s) * κ) ^ n * T n h (deltas x) := by
    rw [jetForm, hE1]
    simp only [hq2]
    exact jet_smul_deltas (hT h hsrc) _ x
  have hrκ : 0 < r ^ (-s) * κ := mul_pos (Real.rpow_pos_of_pos hr0 _) hκ
  have hRκ : 0 < R ^ (-s) * κ := mul_pos (Real.rpow_pos_of_pos hR0 _) hκ
  have hle : R ^ (-s) * κ ≤ r ^ (-s) * κ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr0 hr.2 (by linarith)) hκ.le
  set G := C₁ / (1 + configDiam fun j => scaledSite r (x j)) ^ 400 * (1 + ⨆ j, c2Amplitude (E h) (scaledSite r (x j))) ^ (40 * n)
  have hG0 : 0 ≤ G := mul_nonneg (div_nonneg hC₁.le (pow_nonneg (hdiam0.le.trans hdiam) _)) (pow_nonneg hsup0 _)
  have hG : G ≤ C₁ * R ^ 400 * ((1 + siteDiam x) ^ 400)⁻¹ * (K * (A * (siteWeight (x i) * (1 + siteDiam x)))) ^ (40 * n) := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ hsup0 hsup _) (pow_nonneg hsup0 _) (by positivity)
    calc _ ≤ C₁ / ((1 + siteDiam x) / R) ^ 400 := div_le_div_of_nonneg_left hC₁.le (pow_pos hdiam0 _) (pow_le_pow_left₀ hdiam0.le hdiam _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
  have h3 : |(r ^ (-s) * κ) ^ n * T n h (deltas x)| ≤ G * |M| := by
    rw [h2] at h1
    have h4 : ENNReal.ofReal |(r ^ (-s) * κ) ^ n * T n h (deltas x)| ≤ ENNReal.ofReal (G * |M|) := by
      rw [ENNReal.ofReal_mul hG0]
      exact h1.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self M)))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  rw [abs_mul, abs_of_pos (pow_pos hrκ n)] at h3
  have h5 : (R ^ (-s) * κ) ^ n * |T n h (deltas x)| ≤ C₁ * R ^ 400 * ((1 + siteDiam x) ^ 400)⁻¹ * (K * (A * (siteWeight (x i) * (1 + siteDiam x)))) ^ (40 * n) * |M| :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRκ.le hle n) (abs_nonneg _)).trans (h3.trans (mul_le_mul_of_nonneg_right hG (abs_nonneg M)))
  rw [← le_inv_mul_iff₀ (pow_pos hRκ n)] at h5
  refine h5.trans_eq ?_
  rw [mul_pow K, mul_pow A]
  generalize ((1 + siteDiam x) ^ 400)⁻¹ = D₁
  generalize (siteWeight (x i) * (1 + siteDiam x)) ^ (40 * n) = D₂
  generalize R ^ 400 = D₃
  ring

/-- The bound in the form of `JetBound`, if the order is not too large. -/
theorem exists_jetBound {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 1 ≤ R) {n N : ℕ} (hn : 1 ≤ n) (hN : N + 40 * n ≤ 400) (M : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Set.Icc 1 R, ∀ T : SourceJet, (∀ h, IsSource h → IsLinearAt T n h) → jetNorm ε r T n ≤ ENNReal.ofReal M → JetBound T n N (40 * n) C := by
  obtain ⟨C, hC, h⟩ := exists_value_bound hε hR hn M
  refine ⟨C, fun r hr T hT hM => ⟨hC, fun A hA k hk x i => (h r hr T hT hM A hA k hk x i).trans ?_⟩⟩
  have hA0 := one_pos.trans_le hA
  have hD : 1 ≤ 1 + siteDiam x := le_add_of_nonneg_right Metric.diam_nonneg
  have hD0 := one_pos.trans_le hD
  have hW := siteWeight_pos (x i)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hD (by omega)

end Phi44Eps.Proofs.Transfer
