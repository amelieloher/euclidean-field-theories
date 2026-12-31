module

public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Pinned

/-!
# The terms of the Taylor series at zero source

Paper `paper/phi44eps.tex`, lines 2879–2890 (proof of Proposition 9.4).

* `WeakData.term_le`: the terms of (e.src.series), by (e.src.moments). If all `q_i(y_i)` are nonzero, then the diameter of the points `x_i` is at most that of the configuration `y` plus `2R`, and
  `|h(y_j)| ≤ 2a R^{-(3+α)/2} (1 + diam(y)/R)`.
* `WeakData.fourth_le`: (e.src.fourth), the fourth cumulant of a multiple of the indicator function of a ball.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem size_moment (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    probeSize ε R ^ (2 * n - 1) * (probeSize ε R * (R ^ 3 * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)))) = 1 := by
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), probeSize, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_add hR]
  convert Real.rpow_zero R using 2
  push_cast
  ring

private theorem size_quartic (hR : 0 < R) : probeSize ε R ^ 4 * (R ^ 3 * R ^ (3 + 2 * alphaExp ε)) = 1 := by
  rw [probeSize, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_add hR]
  convert Real.rpow_zero R using 2
  push_cast
  ring

/-- The pointwise bound of the product of the directions. -/
private theorem weight_le (hR : 0 < R) {l m : ℕ} {a : ℝ} (ha : 0 ≤ a) {x : Fin (l + 1) → Space} {q : Fin (l + 1) → Field} (hq : ∀ i, IsUnitProbe ε R (x i) (q i))
    {k : Field} (hk : ∀ z, |k z| ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x 0‖ / R)) (N : ℕ) (y : Fin (l + 1) ⊕ Fin m → Site) :
    (∏ i, |(Sum.elim q fun _ : Fin m => k) i (y i)|) * (1 + configDiam x / R) ^ N ≤
      3 ^ N * (2 * a) ^ m * probeSize ε R ^ (l + m) * ((1 + siteDiam y / R) ^ (m + N) * |q 0 (y (Sum.inl 0))|) := by
  have hν := probeSize_pos (ε := ε) hR
  have hD : 0 ≤ siteDiam y / R := div_nonneg Metric.diam_nonneg hR.le
  have hT : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) hR.le
  by_cases hz : ∃ i, q i (y (Sum.inl i)) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [prod_eq_zero (mem_univ (Sum.inl i)) (by simp [hi]), zero_mul]
    positivity
  push Not at hz
  have hnear (i : Fin (l + 1)) : ‖siteToSpace (y (Sum.inl i)) - x i‖ ≤ R := by
    by_contra h
    exact hz i ((hq i).2 _ (not_le.1 h))
  have hdiam (i j : Fin (l + 1) ⊕ Fin m) : ‖siteToSpace (y i) - siteToSpace (y j)‖ ≤ siteDiam y := norm_sub_le_configDiam (fun i => siteToSpace (y i)) i j
  have h1 : 1 + configDiam x / R ≤ 3 * (1 + siteDiam y / R) := by
    obtain ⟨i, j, hij⟩ := exists_configDiam_le x
    have h2 : ‖x i - x j‖ ≤ siteDiam y + 2 * R := by
      have e : x i - x j = (siteToSpace (y (Sum.inl i)) - siteToSpace (y (Sum.inl j))) - (siteToSpace (y (Sum.inl i)) - x i) + (siteToSpace (y (Sum.inl j)) - x j) := by abel
      rw [e]
      have h3 := norm_add_le ((siteToSpace (y (Sum.inl i)) - siteToSpace (y (Sum.inl j))) - (siteToSpace (y (Sum.inl i)) - x i)) (siteToSpace (y (Sum.inl j)) - x j)
      have h4 := norm_sub_le (siteToSpace (y (Sum.inl i)) - siteToSpace (y (Sum.inl j))) (siteToSpace (y (Sum.inl i)) - x i)
      linarith [hnear i, hnear j, hdiam (Sum.inl i) (Sum.inl j)]
    have h5 : configDiam x / R ≤ siteDiam y / R + 2 := by
      rw [div_add' _ _ _ hR.ne']
      exact div_le_div_of_nonneg_right (hij.trans h2) hR.le
    linarith
  have h6 (j : Fin m) : |k (y (Sum.inr j))| ≤ 2 * a * probeSize ε R * (1 + siteDiam y / R) := by
    refine (hk _).trans ?_
    have h7 : ‖siteToSpace (y (Sum.inr j)) - x 0‖ / R ≤ siteDiam y / R + 1 := by
      rw [div_add_one hR.ne']
      refine div_le_div_of_nonneg_right ?_ hR.le
      linarith [norm_sub_le_norm_sub_add_norm_sub (siteToSpace (y (Sum.inr j))) (siteToSpace (y (Sum.inl 0))) (x 0), hnear 0, hdiam (Sum.inr j) (Sum.inl 0)]
    calc _ ≤ a * probeSize ε R * (2 * (1 + siteDiam y / R)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h8 : ∏ j : Fin m, |k (y (Sum.inr j))| ≤ (2 * a * probeSize ε R * (1 + siteDiam y / R)) ^ m :=
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => h6 j).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
  have h9 : ∏ i : Fin l, |q i.succ (y (Sum.inl i.succ))| ≤ probeSize ε R ^ l :=
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hq i.succ).1 _).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin]; rfl)
  rw [Fintype.prod_sum_type, Fin.prod_univ_succ]
  simp only [Sum.elim_inl, Sum.elim_inr]
  calc _ ≤ |q 0 (y (Sum.inl 0))| * probeSize ε R ^ l * (2 * a * probeSize ε R * (1 + siteDiam y / R)) ^ m * (3 * (1 + siteDiam y / R)) ^ N :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h9 (abs_nonneg _)) h8 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
          (pow_le_pow_left₀ (by positivity) h1 N) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, mul_pow 3]; ring

/-- **The terms of the series** (lines 2884–2888). -/
theorem WeakData.term_le (H : WeakData c C Cnk ε g lam R) {l m n : ℕ} (hn : l + 1 + m = 2 * n) {a : ℝ} (ha : 0 ≤ a) {x : Fin (l + 1) → Space} {q : Fin (l + 1) → Field}
    (hq : ∀ i, IsUnitProbe ε R (x i) (q i)) {k : Field} (hkf : k.support.Finite) (hk : ∀ z, |k z| ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x 0‖ / R)) (N : ℕ) :
    |logZDeriv (cutLaw ε g lam R 0) (Sum.elim q fun _ : Fin m => k)| * (1 + configDiam x / R) ^ N ≤
      3 ^ N * (2 * a) ^ m * (27 * |Cnk n (m + N)|) * runningCoupling ε g lam R ^ (n - 1) := by
  classical
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hg := H.coupling_pos
  have hcard : Fintype.card (Fin (l + 1) ⊕ Fin m) = 2 * n := by simp [hn]
  have hT : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) hR.le
  set s : Finset Site := hkf.toFinset ∪ univ.biUnion fun i => (probe_finite (hq i)).toFinset with hs
  have hsupp (i : Fin (l + 1) ⊕ Fin m) (z : Site) (hz : z ∉ s) : (Sum.elim q fun _ : Fin m => k) i z = 0 := by
    by_contra hne
    rcases i with i | j
    · exact hz (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, by simpa using hne⟩))
    · exact hz (mem_union_left _ (by simpa using hne))
  have h1 := H.toDecaying.abs_logZDeriv_le_sum (by simp [hcard]) (by omega) hsupp
  have h2 := H.sum_moment_le (ι := Fin (l + 1) ⊕ Fin m) (by omega) (m + N) hcard (Sum.inl 0) (u := fun z => |q 0 z|) (fun _ => abs_nonneg _) s
  have hP : 0 ≤ R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)) := Real.rpow_nonneg hR.le _
  set A := 3 ^ N * (2 * a) ^ m * probeSize ε R ^ (l + m) with hA
  have hA0 : 0 ≤ A := by positivity
  calc _ ≤ (∑ y : Fin (l + 1) ⊕ Fin m → s, signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * ∏ i, |(Sum.elim q fun _ : Fin m => k) i (y i)|) *
          (1 + configDiam x / R) ^ N := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ∑ y : Fin (l + 1) ⊕ Fin m → s, A * ((1 + siteDiam (fun i => (y i : Site)) / R) ^ (m + N) * signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) *
          |q 0 (y (Sum.inl 0))|) := by
        rw [sum_mul]
        refine sum_le_sum fun y _ => ?_
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left (weight_le hR ha hq hk N fun i => (y i : Site)) (H.cumulant_nonneg (by simp [hcard]) (by omega) _)).trans_eq ?_
        ring
    _ ≤ A * ((∑ z ∈ s, |q 0 z|) * (Cnk n (m + N) * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h2 hA0
    _ ≤ A * (27 * R ^ 3 * probeSize ε R * (|Cnk n (m + N)| * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)))) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (probe_sum_le H.one_le (hq 0) s) (by positivity))) hA0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hP
    _ = 3 ^ N * (2 * a) ^ m * (27 * |Cnk n (m + N)|) * runningCoupling ε g lam R ^ (n - 1) *
          (probeSize ε R ^ (2 * n - 1) * (probeSize ε R * (R ^ 3 * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))))) := by
        rw [hA, show 2 * n - 1 = l + m by omega]
        ring
    _ = _ := by rw [size_moment hR (by omega), mul_one]

/-- The multiple `M R^{-(3+α)/2}` of the indicator function of the ball of radius `ρ R` around `x`. -/
noncomputable def ballSource (ε R : ℝ) (x : Space) (ρ M : ℝ) : Field := fun z => if ‖siteToSpace z - x‖ ≤ ρ * R then M * probeSize ε R else 0

theorem ballSource_eq {x : Space} {ρ M : ℝ} {z : Site} (hz : ‖siteToSpace z - x‖ ≤ ρ * R) : ballSource ε R x ρ M z = M * probeSize ε R := ite_eq_left hz

theorem ballSource_nonneg (hR : 0 < R) (x : Space) (ρ : ℝ) {M : ℝ} (hM : 0 ≤ M) (z : Site) : 0 ≤ ballSource ε R x ρ M z := by
  unfold ballSource
  split_ifs
  · exact mul_nonneg hM (probeSize_pos hR).le
  · rfl

theorem ballSource_finite (hR : 0 < R) (x : Space) {ρ : ℝ} (hρ : 1 ≤ ρ) (M : ℝ) : (ballSource ε R x ρ M).support.Finite := by
  -- up to a factor it is a unit probe at the length `ρ R`
  have h : IsUnitProbe ε (ρ * R) x fun z => if ‖siteToSpace z - x‖ ≤ ρ * R then (ρ * R) ^ (-((3 + alphaExp ε) / 2)) else 0 := by
    have hp : 0 < (ρ * R) ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨fun z => ?_, fun z hz => ite_eq_right (not_le.2 hz)⟩
    beta_reduce
    split_ifs
    · exact (abs_of_pos hp).le
    · rw [abs_zero]
      exact hp.le
  refine (probe_finite h).subset fun z hz => ?_
  have hz' : ‖siteToSpace z - x‖ ≤ ρ * R := by
    by_contra hne
    exact hz (ite_eq_right hne)
  rw [Function.mem_support, ite_eq_left hz']
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- **(e.src.fourth)**, line 2880: the fourth cumulant of `⟨f,φ⟩` for a multiple `f` of the indicator function of a ball. -/
theorem WeakData.fourth_le (H : WeakData c C Cnk ε g lam R) (hc : 0 ≤ c) (x : Space) {ρ M : ℝ} (hρ : 1 ≤ ρ) (hM : 0 ≤ M) :
    |logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => ballSource ε R x ρ M)| ≤ 27 * C * M ^ 4 * ρ ^ 3 * runningCoupling ε g lam R := by
  classical
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hg := H.coupling_pos
  have hC := H.const_nonneg
  have hf0 := ballSource_nonneg (ε := ε) hR x ρ hM
  set f := ballSource ε R x ρ M with hf
  have hfin : f.support.Finite := ballSource_finite hR x hρ M
  set s : Finset Site := hfin.toFinset.filter fun z => ‖siteToSpace z - x‖ ≤ ρ * R with hs
  have hsupp (z : Site) (hz : z ∉ s) : f z = 0 := by
    by_contra hne
    refine hz (mem_filter.2 ⟨by simpa using hne, ?_⟩)
    by_contra h
    exact hne (ite_eq_right h)
  have hle (z : Site) : f z ≤ M * probeSize ε R := by
    rw [hf]
    unfold ballSource
    split_ifs
    · rfl
    · positivity
  have h1 := H.toDecaying.abs_logZDeriv_le_sum (ι := Fin 4) (by decide) (by decide) (s := s) (k := fun _ => f) fun _ => hsupp
  have h2 := H.sum_quartic_le hc hf0 s
  have h3 : ∑ z ∈ s, f z ≤ 27 * (ρ * R) ^ 3 * (M * probeSize ε R) := by
    calc _ ≤ ∑ _z ∈ s, M * probeSize ε R := sum_le_sum fun z _ => hle z
      _ = #s * (M * probeSize ε R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_of_ball (one_le_mul_of_one_le_of_one_le hρ H.one_le) x s fun z hz => (mem_filter.1 hz).2) (by positivity)
  have hP : 0 ≤ R ^ (3 + 2 * alphaExp ε) := Real.rpow_nonneg hR.le _
  calc _ ≤ ∑ y : Fin 4 → s, signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * ∏ i, |f (y i)| := h1
    _ ≤ ∑ y : Fin 4 → s, (M * probeSize ε R) ^ 3 * (signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * f (y 0)) := by
        refine sum_le_sum fun y _ => ?_
        have h4 : ∏ i, |f (y i)| ≤ f (y 0) * (M * probeSize ε R) ^ 3 := by
          simp only [abs_of_nonneg (hf0 _)]
          rw [Fin.prod_univ_succ]
          refine mul_le_mul_of_nonneg_left ?_ (hf0 _)
          exact (prod_le_prod₀ (fun _ _ => hf0 _) fun i _ => hle _).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
        refine (mul_le_mul_of_nonneg_left h4 (H.cumulant_nonneg (by decide) (by decide) _)).trans_eq ?_
        ring
    _ ≤ (M * probeSize ε R) ^ 3 * (27 * (ρ * R) ^ 3 * (M * probeSize ε R) * (C * runningCoupling ε g lam R * R ^ (3 + 2 * alphaExp ε))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))) (by positivity)
    _ = 27 * C * M ^ 4 * ρ ^ 3 * runningCoupling ε g lam R * (probeSize ε R ^ 4 * (R ^ 3 * R ^ (3 + 2 * alphaExp ε))) := by ring
    _ = _ := by rw [size_quartic hR, mul_one]

end Phi44Eps.Proofs.Derivatives
