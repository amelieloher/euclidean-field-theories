module

public import SigmaModel.Proofs.Drift.Phi.Increment
public import SigmaModel.Proofs.Bg.Lattice.Sums.AbelGeometric
public import SigmaModel.Proofs.Drift.Grid.Scales

/-!
# Remaining stiffness and stopped trajectories
`DriftRegularIncrement`, `DriftGridComparison`, and `DriftNoExit`,
paper L354–L363 and L2638–L2662.
-/

public section

open Real

namespace SigmaModel

namespace DriftPhi

private theorem gamma_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    0 < stiffGamma n L := by
  have hn' := denominator_pos hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog := log_pos (show (1 : ℝ) < L by linarith)
  unfold stiffGamma
  positivity

private theorem stepH_mono {n L : ℕ} {H : ℝ} (hγ : 0 ≤ stiffGamma n L) :
    Monotone (stepH n L H) := by
  intro i j hij
  unfold stepH
  gcongr

private theorem stepH_ge {n L : ℕ} {H : ℝ} {i : ℕ} (hγ : 0 ≤ stiffGamma n L) :
    H ≤ stepH n L H i := by
  simpa [stepH] using stepH_mono (H := H) hγ (Nat.zero_le i)

private theorem relative_grid_error {G H h B : ℝ} (hG : 0 ≤ G) (hH : 0 < H)
    (hh : H ≤ h) (herr : |B - h| ≤ G * (1 + log (h / H))) :
    |B - h| ≤ G * h / H := by
  have hlog := log_le_sub_one_of_pos (div_pos (hH.trans_le hh) hH)
  rw [mul_div_assoc]
  exact herr.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem grid_ratio {G H h B : ℝ} (hG : 0 ≤ G) (hH : 0 < H) (hh : H ≤ h)
    (hlarge : 2 * G ≤ H) (herr : |B - h| ≤ G * (1 + log (h / H))) :
    h / 2 ≤ B ∧ B ≤ 2 * h := by
  have hhalf : G * h / H ≤ h / 2 := by
    apply (div_le_iff₀ hH).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (hH.trans_le hh).le]
  have hb := abs_le.mp ((relative_grid_error hG hH hh herr).trans hhalf)
  constructor <;> linarith

private theorem transfer_log_weight {D h B : ℝ} {m : ℕ} (hD : 0 ≤ D)
    (hh : 1 ≤ h) (hB : 2 ≤ B) (h₁ : h / 2 ≤ B) (h₂ : B ≤ 2 * h) :
    log h ^ D / h ^ m ≤ (2 ^ D * 2 ^ m) * (log B ^ D / B ^ m) := by
  have hh₀ : 0 < h := by linarith
  have hB₀ : 0 < B := by linarith
  have hBlog : 0 ≤ log B := log_nonneg (by linarith)
  have hlog : log h ≤ 2 * log B := by
    calc
      log h ≤ log (2 * B) := log_le_log hh₀ (by linarith)
      _ = log 2 + log B := log_mul (by norm_num) hB₀.ne'
      _ ≤ 2 * log B := by linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hB]
  have hnum : log h ^ D ≤ 2 ^ D * log B ^ D := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (log_nonneg (by linarith))]
    exact rpow_le_rpow (log_nonneg hh) hlog hD
  have hden : B ^ m ≤ 2 ^ m * h ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hB₀.le h₂ _
  have hinv : 1 / h ^ m ≤ 2 ^ m / B ^ m := by
    apply (div_le_div_iff₀ (pow_pos hh₀ _) (pow_pos hB₀ _)).2
    simpa only [one_mul] using hden
  calc
    log h ^ D / h ^ m = log h ^ D * (1 / h ^ m) := div_eq_mul_one_div _ _
    _ ≤ (2 ^ D * log B ^ D) * (2 ^ m / B ^ m) :=
      mul_le_mul hnum hinv (by positivity) (by positivity)
    _ = _ := by ring

end DriftPhi

theorem DriftRegularIncrement.proof : DriftRegularIncrement.Stmt := by
  intro n L hn hL D K hD hK
  obtain ⟨G, T, hG, hT, hgrid⟩ := DriftGridCalculus.proof n L hn hL D hD
  let H₀ := max T (max 2 (2 * G))
  let C := (K + 1) * (2 ^ D * 2 ^ (2 : ℕ))
  refine ⟨H₀, C, hT.trans_le (le_max_left _ _), by dsimp [C]; positivity, ?_⟩
  intro H β hH hβ
  dsimp only
  intro α ζ b hstop hinterval i hi B hB
  have hHT : T ≤ H := (le_max_left _ _).trans hH
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHG : 2 * G ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  obtain ⟨_, hdist, _⟩ := hgrid H β hHT hβ
  have hg := hdist i hi.le B hB
  let h := stepH n L H (gridTop n L H β - i)
  have hh : H ≤ h := DriftPhi.stepH_ge (DriftPhi.gamma_pos hn hL).le
  obtain ⟨h₁, h₂⟩ := DriftPhi.grid_ratio hG.le (by linarith) hh hHG hg.2
  have htr := DriftPhi.transfer_log_weight (m := 2) hD
    (show 1 ≤ h by linarith) (hH₂.trans hg.1) h₁ h₂
  have hB₀ : 0 ≤ log B ^ D / B ^ 2 := by
    have hBlog : 0 ≤ log B := log_nonneg (by linarith [hg.1])
    positivity
  calc
    _ ≤ K * (log h ^ D / h ^ 2) :=
      hstop i hi (fun k hk => hinterval k (hk.trans hi.le))
    _ ≤ K * ((2 ^ D * 2 ^ (2 : ℕ)) * (log B ^ D / B ^ 2)) :=
      mul_le_mul_of_nonneg_left htr hK
    _ ≤ C * (log B ^ D / B ^ 2) := by
      have hp : 0 ≤ (2 : ℝ) ^ D * 2 ^ (2 : ℕ) := by positivity
      have hK' : K ≤ K + 1 := by linarith
      simpa only [C, mul_assoc] using
        mul_le_mul_of_nonneg_right hK' (mul_nonneg hp hB₀)

namespace DriftPhi

private theorem logLength_difference_lower {n : ℕ} {x y : ℝ} (hn : 3 ≤ n)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    y - x ≤ ((n : ℝ) - 2) * (logLength n y - logLength n x) := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hlog := log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  rw [log_div hy₀.ne' hx₀.ne'] at hlog
  have hfrac : y / x - 1 = (y - x) / x := by rw [sub_div, div_self hx₀.ne']
  rw [hfrac] at hlog
  have hlog' := hlog.trans (div_le_self (sub_nonneg.mpr hxy) hx)
  unfold logLength
  rw [← sub_div, mul_div_cancel₀ _ (denominator_pos hn).ne']
  nlinarith [mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
    (sub_nonneg.mpr hxy)]

private theorem logLength_inverse_bound {n : ℕ} {x y : ℝ} (hn : 3 ≤ n)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x - y| ≤ ((n : ℝ) - 2) * |logLength n x - logLength n y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (logLength n x) (logLength n y)]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (logLength_difference_lower hn hy h).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (denominator_pos hn).le)

private theorem reciprocal_drift_bound {a C r h b e η : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hb : h / 2 ≤ b) (hr : |e| + |η| ≤ C * r) :
    |(η - e / (2 * π)) / (a * b)| ≤ (2 * C / a) * (r / h) := by
  have hb₀ : 0 < b := by linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have hπ₀ : 0 < 2 * π := by positivity
  have he : |e / (2 * π)| ≤ |e| := by
    rw [abs_div, abs_of_pos hπ₀]
    exact div_le_self (abs_nonneg _) hπ
  have hn : |η - e / (2 * π)| ≤ C * r :=
    (abs_sub _ _).trans (by linarith)
  have hCr : 0 ≤ C * r := (abs_nonneg _).trans hn
  rw [abs_div, abs_of_pos (mul_pos ha hb₀)]
  calc
    |η - e / (2 * π)| / (a * b) ≤ C * r / (a * b) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ ≤ C * r / (a * (h / 2)) :=
      div_le_div_of_nonneg_left hCr (by positivity) (mul_le_mul_of_nonneg_left hb ha.le)
    _ = _ := by ring

private theorem sum_prefix_errors {n L j : ℕ} {β B a : ℝ} {e b E : ℕ → ℝ}
    (hB : IsRemaining n β ((L : ℝ) ^ j) B) (hb₀ : b 0 = β)
    (hstep : ∀ i < j,
      |logLength n (b (i + 1)) - logLength n (b i) + log L - e i / a| ≤ E i) :
    |logLength n (b j) - logLength n B - (∑ i ∈ Finset.range j, e i) / a| ≤
      ∑ i ∈ Finset.range j, E i := by
  let F := fun k : ℕ =>
    logLength n (b k) - logLength n β + (k : ℝ) * log L -
      (∑ i ∈ Finset.range k, e i) / a
  have hF₀ : F 0 = 0 := by simp [F, hb₀]
  have hinc (i : ℕ) :
      F (i + 1) - F i = logLength n (b (i + 1)) - logLength n (b i) + log L - e i / a := by
    dsimp [F]
    rw [Finset.sum_range_succ, Nat.cast_succ, add_div]
    ring
  rw [hB.2.2.2, log_pow]
  have hFj : logLength n (b j) - (logLength n β - (j : ℝ) * log L) -
      (∑ i ∈ Finset.range j, e i) / a = F j := by
    dsimp [F]
    ring
  rw [hFj]
  rw [← sub_zero (F j), ← hF₀, ← Finset.sum_range_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
    rw [hinc]
    exact hstep i (Finset.mem_range.mp hi))

private theorem prefix_weight_bound {j : ℕ} {ρ D M Q G : ℝ} {h : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hD : 0 ≤ D) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hh : 0 < h j) (hlog : 1 ≤ log (h j)) (hmono : ∀ i < j, h j ≤ h i)
    (hsum : (∑ i ∈ Finset.range j, log (h i) ^ D / h i ^ 2) ≤ G * (log (h j) ^ D / h j)) :
    (∑ i ∈ Finset.range j, (M * (ρ ^ i / h i) + Q * (log (h i) ^ D / h i ^ 2))) ≤
      (M / (1 - ρ) + Q * G) * (log (h j) ^ D / h j) := by
  have hgeom := Bg.GeometricSumComparison.proof ρ (h j) hρ hρ' hh j h hmono
  have hone : 1 / h j ≤ log (h j) ^ D / h j :=
    div_le_div_of_nonneg_right (one_le_rpow hlog hD) hh.le
  have hgeom' : (∑ i ∈ Finset.range j, ρ ^ i / h i) ≤
      (1 / (1 - ρ)) * (log (h j) ^ D / h j) := by
    refine hgeom.trans ?_
    calc
      (h j)⁻¹ / (1 - ρ) = (1 / (1 - ρ)) * (1 / h j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ M * ((1 / (1 - ρ)) * (log (h j) ^ D / h j)) +
        Q * (G * (log (h j) ^ D / h j)) :=
      add_le_add (mul_le_mul_of_nonneg_left hgeom' hM) (mul_le_mul_of_nonneg_left hsum hQ)
    _ = _ := by ring

private theorem leading_sum_bound {j : ℕ} {C₀ ρ a : ℝ} {e : ℕ → ℝ}
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (ha : 0 < a)
    (he : ∀ i < j, |e i| ≤ C₀ * ρ ^ i) :
    |(∑ i ∈ Finset.range j, e i) / a| ≤ C₀ / a / (1 - ρ) := by
  have hgeom := Bg.GeometricSumComparison.proof ρ 1 hρ hρ' zero_lt_one j
    (fun _ => 1) (fun _ _ => le_rfl)
  simp only [div_one, inv_one] at hgeom
  rw [abs_div, abs_of_pos ha, div_right_comm]
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ ∑ i ∈ Finset.range j, C₀ * ρ ^ i :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi => he i (Finset.mem_range.mp hi))
    _ = C₀ * ∑ i ∈ Finset.range j, ρ ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom hC₀
    _ = _ := by ring

private theorem uniform_stopped_log_steps {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {α ζ : ℕ → ℝ} {C₀ ρ : ℝ} (hrate : HasDriftRate n L α ζ C₀ ρ)
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    let a := ((n : ℝ) - 2) / (2 * π)
    ∃ Q T : ℝ, 0 < Q ∧ 1 < T ∧ ∀ H ≥ T, ∀ (N j : ℕ) (b : ℕ → ℝ),
      j ≤ N → HasStoppedDrift n L N α ζ b K D H →
      let h := fun i => stepH n L H (N - i)
      (∀ i < j, h i / 2 ≤ b i ∧ b i ≤ 2 * h i) →
      ∀ i < j, h i / 3 ≤ b (i + 1) ∧
        |logLength n (b (i + 1)) - logLength n (b i) + log L -
          (α i + stiffGamma n L) / a| ≤
          (2 * C₀ / a) * (ρ ^ i / h i) + Q * (log (h i) ^ D / h i ^ 2) := by
  dsimp only
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL
  have hγ' : 0 < γ / (2 * π) := by positivity
  have ha : 0 < ((n : ℝ) - 2) / (2 * π) := div_pos (denominator_pos hn) (by positivity)
  obtain ⟨hC₀, hρ, hρ', hrate⟩ := hrate
  let A := C₀ + γ + γ / (2 * π)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨Q, T, hQ, hT, hstep⟩ := DriftPhiIncrement.proof n L hn hL A D K hA hD hK
  refine ⟨Q, T, hQ, hT, ?_⟩
  intro H hHT N j b hj hstop hprefix i hi
  let h := stepH n L H (N - i)
  have hh : T ≤ h := hHT.trans (stepH_ge hγ.le)
  have hh₀ : 0 < h := by linarith
  have hcoeff : |α i| + |ζ i| ≤ A := by
    have hα := abs_sub (α i + γ) γ
    have hζ := abs_sub (ζ i + γ / (2 * π)) (γ / (2 * π))
    rw [add_sub_cancel_right, abs_of_pos hγ] at hα
    rw [add_sub_cancel_right, abs_of_pos hγ'] at hζ
    have hpow : ρ ^ i ≤ 1 := pow_le_one₀ hρ.le hρ'.le
    have hρi := mul_le_mul_of_nonneg_left hpow hC₀
    dsimp [A]
    linarith [hrate i]
  obtain ⟨hlo, hup⟩ := hprefix i hi
  have hr := hstop i (hi.trans_le hj) fun k hk => hprefix k (hk.trans_lt hi)
  obtain ⟨hout, hφ⟩ := hstep h (b i) (b (i + 1)) (α i) (ζ i) hh hlo hup hcoeff hr
  let a := ((n : ℝ) - 2) / (2 * π)
  let e := α i + γ
  let η := ζ i + γ / (2 * π)
  let δ := logLength n (b (i + 1)) - logLength n (b i) + log L
  let w := (η - e / (2 * π)) / (a * b i)
  change |δ - (e / a + w)| ≤ Q * (log h ^ D / h ^ 2) at hφ
  refine ⟨hout, ?_⟩
  change |δ - e / a| ≤ _
  have hrec := reciprocal_drift_bound ha hh₀ hlo (hrate i)
  calc
    |δ - e / a| = |w + (δ - (e / a + w))| := by ring_nf
    _ ≤ |w| + |δ - (e / a + w)| := abs_add_le _ _
    _ ≤ _ := add_le_add hrec hφ

private theorem finish_prefix {n : ℕ} {G J S H h b B d : ℝ}
    (hn : 3 ≤ n) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hS : 0 ≤ S)
    (hH : 0 < H) (hh : H ≤ h) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hclose : |B - h| ≤ G * (1 + log (h / H))) (hd : |d| ≤ S)
    (hphi : |logLength n b - logLength n B - d| ≤ J)
    (hlarge : 2 * (G + ((n : ℝ) - 2) * (J + S)) ≤ H) :
    |b - B| ≤ ((n : ℝ) - 2) * (J + S) ∧ h / 2 ≤ b ∧ b ≤ 2 * h := by
  let R := ((n : ℝ) - 2) * (J + S)
  have hR : 0 ≤ R := mul_nonneg (denominator_pos hn).le (add_nonneg hJ hS)
  have hφ' : |logLength n b - logLength n B| ≤ J + S := by
    calc
      _ = |(logLength n b - logLength n B - d) + d| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hphi hd)
  have hdist : |b - B| ≤ R := (logLength_inverse_bound hn hb hB).trans
    (mul_le_mul_of_nonneg_left hφ' (denominator_pos hn).le)
  have hrel := relative_grid_error hG hH hh hclose
  have hhR : R ≤ R * h / H := by
    apply (le_div_iff₀ hH).2
    exact mul_le_mul_of_nonneg_left hh hR
  have hhalf : (G + R) * h / H ≤ h / 2 := by
    apply (div_le_iff₀ hH).2
    change 2 * (G + R) ≤ H at hlarge
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (hH.trans_le hh).le]
  have hbclose : |b - h| ≤ h / 2 := by
    calc
      |b - h| = |(b - B) + (B - h)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hdist.trans hhR) hrel)
      _ = (G + R) * h / H := by ring
      _ ≤ _ := hhalf
  have habs := abs_le.mp hbclose
  exact ⟨hdist, by linarith, by linarith⟩

private theorem stopped_prefix_control
    {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {α ζ : ℕ → ℝ} {C₀ ρ : ℝ}
    (hrate : HasDriftRate n L α ζ C₀ ρ) {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ T C : ℝ, 1 < T ∧ 0 < C ∧ ∀ H β : ℝ, T ≤ H → H ≤ β →
      let N := gridTop n L H β
      let h := fun i => stepH n L H (N - i)
      ∀ (b : ℕ → ℝ), b 0 = β → HasStoppedDrift n L N α ζ b K D H →
      ∀ j ≤ N, (∀ i < j, h i / 2 ≤ b i ∧ b i ≤ 2 * h i) →
        (∃ B, IsRemaining n β ((L : ℝ) ^ j) B) ∧
        ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
          |logLength n (b j) - logLength n B -
            2 * π / ((n : ℝ) - 2) * ∑ i ∈ Finset.range j, (α i + stiffGamma n L)| ≤
              C * (log B ^ D / B) ∧
          |b j - B| ≤ C ∧ h j / 2 ≤ b j ∧ b j ≤ 2 * h j := by
  obtain ⟨G, Tgrid, hG, hTgrid, hgrid⟩ := DriftGridCalculus.proof n L hn hL D hD
  obtain ⟨Q, Tstep, hQ, hTstep, hstep⟩ := uniform_stopped_log_steps hn hL hrate hD hK
  obtain ⟨Tw, hTw, hw⟩ := log_weight_le_one (D := D)
  obtain ⟨hC₀, hρ, hρ', hrate'⟩ := hrate
  let a := ((n : ℝ) - 2) / (2 * π)
  have ha : 0 < a := div_pos (denominator_pos hn) (by positivity)
  have hρden : 0 < 1 - ρ := sub_pos.mpr hρ'
  let M := 2 * C₀ / a
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let J := M / (1 - ρ) + Q * G
  let S := C₀ / a / (1 - ρ)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let R := ((n : ℝ) - 2) * (J + S)
  have hR : 0 ≤ R := mul_nonneg (denominator_pos hn).le (add_nonneg hJ hS)
  let T := Tgrid + Tstep + Tw + exp 1 + 3 + 2 * (G + R)
  let C := max (J * (2 ^ D * 2)) (R + 1)
  have hC : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨T, C, by dsimp [T]; linarith [exp_pos 1], hC, ?_⟩
  intro H β hT hβ
  dsimp only
  intro b hb₀ hstop j hj hprefix
  have hT' : Tgrid + Tstep + Tw + exp 1 + 3 + 2 * (G + R) ≤ H := hT
  have hH₃ : 3 ≤ H := by linarith [exp_pos 1]
  have hlarge : 2 * (G + R) ≤ H := by linarith [exp_pos 1]
  obtain ⟨hex, hdist, hsum⟩ := hgrid H β (by linarith [exp_pos 1]) hβ
  let N := gridTop n L H β
  let h := fun i : ℕ => stepH n L H (N - i)
  let e := fun i : ℕ => α i + stiffGamma n L
  have hγ := gamma_pos hn hL
  have hh (i : ℕ) : H ≤ h i := stepH_ge hγ.le
  have hmono (i : ℕ) (hi : i < j) : h j ≤ h i :=
    stepH_mono hγ.le (Nat.sub_le_sub_left hi.le N)
  have hlog : 1 ≤ log (h j) := by
    have hHexp : exp 1 ≤ H := by linarith
    simpa only [log_exp] using log_le_log (exp_pos 1) (hHexp.trans (hh j))
  have hincr := hstep H (by linarith [exp_pos 1]) N j b hj hstop hprefix
  refine ⟨hex j hj, fun B hB => ?_⟩
  have hraw := sum_prefix_errors hB hb₀ (fun i hi => (hincr i hi).2)
  have htail := prefix_weight_bound hρ.le hρ' hD hM hQ.le (show 0 < h j by linarith [hh j])
    hlog hmono (hsum j hj)
  have hraw' := hraw.trans htail
  have hweight : log (h j) ^ D / h j ≤ 1 := hw _ (by linarith [hh j, exp_pos 1])
  have hphi := hraw'.trans (by simpa using mul_le_mul_of_nonneg_left hweight hJ)
  have hd : |(∑ i ∈ Finset.range j, e i) / a| ≤ S :=
    leading_sum_bound hC₀ hρ.le hρ' ha (fun i _ => by
      have hz := abs_nonneg (ζ i + stiffGamma n L / (2 * π))
      change |α i + stiffGamma n L| ≤ C₀ * ρ ^ i
      linarith only [hrate' i, hz])
  have hb₁ : 1 ≤ b j := by
    cases j with
    | zero => rw [hb₀]; linarith
    | succ k =>
      have hp := (hincr k (Nat.lt_succ_self k)).1
      linarith [hh k]
  have hg := hdist j hj B hB
  have hend := finish_prefix hn hG.le hJ hS (by linarith) (hh j) hb₁
    (show 1 ≤ B by linarith [hg.1]) hg.2 hd hphi hlarge
  obtain ⟨h₁, h₂⟩ := grid_ratio hG.le (by linarith) (hh j) (by linarith) hg.2
  have htransfer := transfer_log_weight (m := 1) hD (show 1 ≤ h j by linarith [hh j])
    (show 2 ≤ B by linarith [hg.1]) h₁ h₂
  have hcR : R ≤ C := (by linarith : R ≤ R + 1).trans (le_max_right _ _)
  refine ⟨?_, hend.1.trans hcR, hend.2⟩
  have ha' : (∑ i ∈ Finset.range j, e i) / a =
      2 * π / ((n : ℝ) - 2) * ∑ i ∈ Finset.range j, e i := by
    dsimp [a]
    field_simp
  rw [← ha']
  have hBweight : 0 ≤ log B ^ D / B := by
    have : 0 ≤ log B := log_nonneg (by linarith [hg.1])
    have : 0 < B := by linarith [hg.1]
    positivity
  calc
    _ ≤ J * (log (h j) ^ D / h j) := hraw'
    _ ≤ J * ((2 ^ D * 2) * (log B ^ D / B)) := by
      simpa only [pow_one] using mul_le_mul_of_nonneg_left htransfer hJ
    _ ≤ C * (log B ^ D / B) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBweight

end DriftPhi

theorem DriftNoExit.proof : DriftNoExit.Stmt := by
  intro n L hn hL α ζ C₀ ρ hrate D K hD hK
  obtain ⟨T, _, hT, _, hcontrol⟩ := DriftPhi.stopped_prefix_control hn hL hrate hD hK
  refine ⟨T, hT, ?_⟩
  intro H β hHT hβ
  dsimp only
  intro b hb₀ hstop j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨⟨B, hB⟩, he⟩ := hcontrol H β hHT hβ b hb₀ hstop j hj
      (fun i hi => ih i hi (hi.le.trans hj))
    exact (he B hB).2.2

theorem DriftGridComparison.proof : DriftGridComparison.Stmt := by
  intro n L hn hL α ζ C₀ ρ hrate D K hD hK
  obtain ⟨T, C, hT, hC, hcontrol⟩ := DriftPhi.stopped_prefix_control hn hL hrate hD hK
  refine ⟨T, C, hT, hC, ?_⟩
  intro H β hHT hβ
  dsimp only
  intro b hb₀ hstop hinterval j hj B hB
  have he := (hcontrol H β hHT hβ b hb₀ hstop j hj
    (fun i hi => hinterval i (hi.le.trans hj))).2 B hB
  exact ⟨he.1, he.2.1⟩

end SigmaModel
