module

public import Phi44Eps.Proofs.S9.Covariance.Quadratic
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Pinned
public import Phi44Eps.Proofs.S9.Derivatives.Terms
import Phi44Eps.Proofs.S9.TaylorSeries.Main
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing

/-!
# The terms of the Taylor series of the covariance

Paper `paper/phi44eps.tex`, lines 2938–2949 (proof of Proposition 9.6, Step 3). `pairFamily x y k` is the family `φ(x), φ(y), ⟨k,φ⟩, …, ⟨k,φ⟩`.

* `WeakData.pair_term_le`: the terms of a fixed order, by (e.src.moments).
* `Decaying.pair_tail_le`: the terms of any order. An average over the translations by vectors of length at most `s R` replaces the fixed point `x` by a point in a ball, and (e.src.LY) applies.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives Present

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The directions `δ_x, δ_y, k, …, k`. -/
@[expose] noncomputable def pairFamily (x y : Site) (k : Field) (m : ℕ) : Fin 2 ⊕ Fin m → Field := Sum.elim ![Pi.single x 1, Pi.single y 1] fun _ => k

private theorem abs_single (x z : Site) : |(Pi.single x 1 : Field) z| = if z = x then 1 else 0 := by
  by_cases h : z = x
  · rw [h, Pi.single_eq_same, abs_one, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h, abs_zero, ite_eq_right h]

/-- The weight of a configuration `(v₁,v₂,v₃,…)`: `v₁ = x`, `v₂ ∈ F`. -/
private noncomputable def weight (x : Site) (F : Finset Site) (b : Site → ℝ) (k : Field) {m : ℕ} (v : Fin 2 ⊕ Fin m → Site) : ℝ :=
  (if v (Sum.inl 0) = x then 1 else 0) * (if v (Sum.inl 1) ∈ F then b (v (Sum.inl 1)) else 0) * ∏ j, |k (v (Sum.inr j))|

/-- The sum over `y` of the cumulants, as a sum over configurations. -/
private theorem sum_term_le (H : Decaying c C ε g lam R) {m n : ℕ} (hm : 2 + m = 2 * n) (x : Site) {F T : Finset Site} (hx : x ∈ T) (hF : F ⊆ T) {k : Field}
    (hk : ∀ z, z ∉ T → k z = 0) {b : Site → ℝ} (hb : ∀ y, 0 ≤ b y) :
    ∑ y ∈ F, b y * |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k m)| ≤
      ∑ v : Fin 2 ⊕ Fin m → T, signedCumulant (cutLaw ε g lam R 0) (fun i => (v i : Site)) * weight x F b k fun i => (v i : Site) := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = 2 * n := by simp [hm]
  have h1 (y : Site) (hy : y ∈ F) := H.abs_logZDeriv_le_sum (ι := Fin 2 ⊕ Fin m) (by simp [hcard]) (by omega) (s := T) (k := pairFamily x y k m) (by
    rintro (i | j) z hz
    · fin_cases i
      · exact Pi.single_eq_of_ne (fun h => hz (by rw [h]; exact hx)) _
      · exact Pi.single_eq_of_ne (fun h => hz (by rw [h]; exact hF hy)) _
    · exact hk z hz)
  refine (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h1 y hy) (hb y)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have h2 (y : Site) : ∏ i, |pairFamily x y k m i (v i)| =
      (if (v (Sum.inl 0) : Site) = x then 1 else 0) * (if (v (Sum.inl 1) : Site) = y then 1 else 0) * ∏ j, |k (v (Sum.inr j))| := by
    rw [Fintype.prod_sum_type, Fin.prod_univ_two, ← abs_single, ← abs_single]
    rfl
  have h3 : ∑ y ∈ F, b y * (if (v (Sum.inl 1) : Site) = y then 1 else 0) = if (v (Sum.inl 1) : Site) ∈ F then b (v (Sum.inl 1)) else 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq]
  rw [weight, ← h3, mul_sum, sum_mul, mul_sum]
  exact sum_congr rfl fun y _ => by rw [h2]; ring

/-- `R^{-(3+α)(n-1)} R^{α+(n-1)(3+α)} = R^α`. -/
private theorem size_eq (hR : 0 < R) {m n : ℕ} (hm : 2 + m = 2 * n) : probeSize ε R ^ m * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)) = R ^ alphaExp ε := by
  have h : (m : ℝ) = 2 * (n : ℝ) - 2 := by
    have : ((2 + m : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by rw [hm]
    push_cast at this
    linarith
  rw [probeSize, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR, h]
  congr 1
  ring

/-- **The terms of a fixed order** (lines 2946–2949). -/
theorem WeakData.pair_term_le (H : WeakData c C Cnk ε g lam R) {m n : ℕ} (hm : 2 + m = 2 * n) (x : Site) (F : Finset Site) {k : Field} (hkf : k.support.Finite) {a : ℝ}
    (ha : 0 ≤ a) (hk : ∀ z, |k z| ≤ a * probeSize ε R * wt R x z) (j : ℕ) :
    ∑ y ∈ F, wt R x y ^ j * |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k m)| ≤ |Cnk n (j + m)| * a ^ m * runningCoupling ε g lam R ^ (n - 1) * R ^ alphaExp ε := by
  classical
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = 2 * n := by simp [hm]
  set T : Finset Site := insert x (F ∪ hkf.toFinset) with hT
  have hkT (z : Site) (hz : z ∉ T) : k z = 0 := by
    by_contra h
    exact hz (mem_insert_of_mem (mem_union_right _ (by simpa using h)))
  have h1 := sum_term_le H.toDecaying hm x (mem_insert_self x _) (subset_union_left.trans (subset_insert _ _)) hkT (F := F) (T := T) (b := fun y => wt R x y ^ j)
    fun y => pow_nonneg (wt_pos hR x y).le j
  have h2 := H.sum_moment_le (ι := Fin 2 ⊕ Fin m) (by omega) (j + m) hcard (Sum.inl 0) (u := fun z => if z = x then 1 else 0) (fun z => by split_ifs <;> norm_num) T
  rw [sum_ite_eq' T x, ite_eq_left (mem_insert_self x _), one_mul] at h2
  have key (v : Fin 2 ⊕ Fin m → Site) : weight x F (fun y => wt R x y ^ j) k v ≤
      (a * probeSize ε R) ^ m * ((1 + siteDiam v / R) ^ (j + m) * if v (Sum.inl 0) = x then 1 else 0) := by
    have hD : 0 ≤ siteDiam v / R := div_nonneg Metric.diam_nonneg hR.le
    rw [weight]
    split_ifs with h0 h3
    · have h4 (i : Fin 2 ⊕ Fin m) : wt R x (v i) ≤ 1 + siteDiam v / R := by
        rw [wt_eq, ← h0]
        exact add_le_add_right (div_le_div_of_nonneg_right (norm_sub_le_configDiam (fun i => siteToSpace (v i)) i (Sum.inl 0)) hR.le) 1
      have h5 : ∏ i : Fin m, |k (v (Sum.inr i))| ≤ (a * probeSize ε R * (1 + siteDiam v / R)) ^ m :=
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hk _).trans (mul_le_mul_of_nonneg_left (h4 _) (by positivity))).trans_eq
          (by rw [prod_const, card_univ, Fintype.card_fin])
      calc _ ≤ 1 * (1 + siteDiam v / R) ^ j * (a * probeSize ε R * (1 + siteDiam v / R)) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hR _ _).le (h4 _) j) zero_le_one) h5 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow _ (1 + siteDiam v / R), pow_add]; ring
    · rw [mul_zero, zero_mul]
      positivity
    · rw [zero_mul, zero_mul, mul_zero, mul_zero]
    · rw [zero_mul, zero_mul, mul_zero, mul_zero]
  refine h1.trans ?_
  calc _ ≤ ∑ v : Fin 2 ⊕ Fin m → T, (a * probeSize ε R) ^ m * ((1 + siteDiam (fun i => (v i : Site)) / R) ^ (j + m) * signedCumulant (cutLaw ε g lam R 0) (fun i => (v i : Site)) *
          if (v (Sum.inl 0) : Site) = x then 1 else 0) := sum_le_sum fun v _ =>
        (mul_le_mul_of_nonneg_left (key fun i => (v i : Site)) (H.toDecaying.cumulant_nonneg (by simp [hcard]) (by omega) _)).trans_eq (by ring)
    _ ≤ (a * probeSize ε R) ^ m * (|Cnk n (j + m)| * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        have := H.coupling_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.rpow_nonneg hR.le _)
    _ = |Cnk n (j + m)| * a ^ m * runningCoupling ε g lam R ^ (n - 1) * (probeSize ε R ^ m * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))) := by rw [mul_pow]; ring
    _ = _ := by rw [size_eq hR hm]

/-- There are at least `(ρ/2)³` sites in a ball of radius `ρ` around the origin. -/
private theorem exists_translations {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ A : Finset Site, (∀ u ∈ A, ‖siteToSpace u‖ ≤ ρ) ∧ (ρ / 2) ^ 3 ≤ #A := by
  have hf : 0 ≤ ⌊ρ / 2⌋ := Int.floor_nonneg.2 (by positivity)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc 0 ⌊ρ / 2⌋, fun u hu => ?_, ?_⟩
  · have h1 (k : Fin 3) : ‖siteToSpace u k‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
      obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hu k)
      have h4 : (0 : ℝ) ≤ u k := by exact_mod_cast h2
      rw [show siteToSpace u k = (u k : ℝ) from rfl, Real.norm_of_nonneg h4]
      exact pow_le_pow_left₀ h4 (Int.le_floor.1 h3) 2
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨hρ, ?_⟩
    rw [Fin.sum_univ_three]
    nlinarith [h1 0, h1 1, h1 2, sq_nonneg ρ]
  · have h1 : ρ / 2 ≤ (#(Finset.Icc 0 ⌊ρ / 2⌋) : ℝ) := by
      rw [Int.card_Icc, sub_zero]
      have h2 : (((⌊ρ / 2⌋ + 1).toNat : ℤ) : ℝ) = ((⌊ρ / 2⌋ + 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      rw [← Int.cast_natCast, h2]
      push_cast
      exact (Int.lt_floor_add_one _).le
    rw [Fintype.card_piFinset]
    push_cast
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) h1 3

/-- **The terms of all orders** (lines 2940–2945), by an average over translations and (e.src.LY). -/
theorem Decaying.pair_tail_le (H : Decaying c C ε g lam R) {m n : ℕ} (hm : 2 + m = 2 * n) (hn : 2 ≤ n) (x : Site) {s M : ℝ} (hs : 1 ≤ s) (hM : 0 < M) {F : Finset Site}
    (hF : ∀ y ∈ F, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) {k : Field} (hk : ∀ z, |k z| ≤ M * probeSize ε R) (hk0 : ∀ z, s * R < ‖siteToSpace z - siteToSpace x‖ → k z = 0)
    (hX : -logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => ballSource ε R (siteToSpace x) (2 * s) M) < 12) :
    (s * R / 2) ^ 3 * ((∑ y ∈ F, |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k m)|) * (M * probeSize ε R) ^ 2) ≤
      (2 * n).factorial / n * (-logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => ballSource ε R (siteToSpace x) (2 * s) M) / 12) ^ ((n : ℝ) / 2) := by
  classical
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hsR : 0 < s * R := by positivity
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = 2 * n := by simp [hm]
  have hμ := (H.facts (isSource_of_finite (q := 0) (by simp))).2.1
  set f := ballSource ε R (siteToSpace x) (2 * s) M with hf
  have hf0 : ∀ z, 0 ≤ f z := ballSource_nonneg hR _ _ hM.le
  have hff : f.support.Finite := ballSource_finite hR _ (by linarith) _
  have hfeq (z : Site) (hz : ‖siteToSpace z - siteToSpace x‖ ≤ 2 * (s * R)) : f z = M * probeSize ε R := ballSource_eq (by linarith)
  have hMν : 0 < M * probeSize ε R := by positivity
  set T := hff.toFinset with hT
  have hTmem (z : Site) (hz : ‖siteToSpace z - siteToSpace x‖ ≤ s * R) : z ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Function.mem_support, hfeq z (by linarith)]
    exact hMν.ne'
  have hfT (z : Site) (hz : z ∉ T) : f z = 0 := by simpa [hT] using hz
  have hkT (z : Site) (hz : z ∉ T) : k z = 0 := hk0 z (by
    by_contra h
    exact hz (hTmem z (not_lt.1 h)))
  have hV (v : Fin 2 ⊕ Fin m → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) v := H.cumulant_nonneg (by simp [hcard]) (by omega) v
  -- the sum over all configurations
  let Φ : (Fin 2 ⊕ Fin m → Site) → ℝ := fun v => signedCumulant (cutLaw ε g lam R 0) v * ∏ i, f (v i)
  have hΦ0 (v : Fin 2 ⊕ Fin m → Site) : 0 ≤ Φ v := mul_nonneg (hV v) (prod_nonneg fun _ _ => hf0 _)
  have hΦs : Summable Φ := summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => T) fun v hv => by
    obtain ⟨i, hi⟩ : ∃ i, v i ∉ T := by
      by_contra h
      push Not at h
      exact hv (Fintype.mem_piFinset.2 h)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (hfT _ hi))
  have hLY : ∑' v, Φ v ≤ (2 * n).factorial / n * (-logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) / 12) ^ ((n : ℝ) / 2) := by
    have h2 : logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 2 ⊕ Fin m => f) = logZDeriv (cutLaw ε g lam R 0) fun _ : Fin (2 * n) => f :=
      LogLaplace.jointCumulant_equiv (cutLaw ε g lam R 0) (Fintype.equivFinOfCardEq hcard) fun (_ : Fin (2 * n)) φ => fieldPairing f φ
    have h3 := (taylorSeriesAtZero ε H.eps5 g lam R H.param H.pos H.chi f hf0 hff hX).2.1 n hn
    rw [TaylorSeries.tsum_signedCumulant_eq hμ hfT, Fintype.card_fin, ← h2, ← hcard, ← TaylorSeries.tsum_signedCumulant_eq hμ hfT, hcard] at h3
    exact h3
  -- one translation
  let δ : Site → ℝ := fun z => if z = x then 1 else 0
  have hδ0 (z : Site) : 0 ≤ δ z := by simp only [δ]; split_ifs <;> norm_num
  have hδ1 (z : Site) : δ z ≤ 1 := by simp only [δ]; split_ifs <;> norm_num
  have hsum (u : Site) : Summable fun v => Φ v * δ (v (Sum.inl 0) - u) :=
    .of_nonneg_of_le (fun v => mul_nonneg (hΦ0 v) (hδ0 _)) (fun v => mul_le_of_le_one_right (hΦ0 v) (hδ1 _)) hΦs
  have htrans (u : Site) (hu : ‖siteToSpace u‖ ≤ s * R) :
      (∑ y ∈ F, |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k m)|) * (M * probeSize ε R) ^ 2 ≤ ∑' v, Φ v * δ (v (Sum.inl 0) - u) := by
    let e : (Fin 2 ⊕ Fin m → Site) ≃ (Fin 2 ⊕ Fin m → Site) := Equiv.addRight fun _ => u
    have h1 := sum_term_le H hm x (hTmem x (by simpa using hsR.le)) (fun y hy => hTmem y (hF y hy)) hkT (b := fun _ => 1) fun _ => zero_le_one
    simp only [one_mul] at h1
    have h2 : Summable fun v => Φ (e v) * δ (v (Sum.inl 0)) := (e.summable_iff.2 (hsum u)).congr fun v => by simp [e]
    have h3 : ∑' v, Φ (e v) * δ (v (Sum.inl 0)) = ∑' v, Φ v * δ (v (Sum.inl 0) - u) :=
      (tsum_congr fun v => by simp [e]).trans (e.tsum_eq fun v => Φ v * δ (v (Sum.inl 0) - u))
    have hinj : Function.Injective fun (v : Fin 2 ⊕ Fin m → T) i => (v i : Site) := fun v v' h => funext fun i => Subtype.ext (congrFun h i)
    have h4 := tsum_comp_le_tsum_of_inj h2 (fun v => mul_nonneg (hΦ0 _) (hδ0 _)) hinj
    rw [tsum_fintype, h3] at h4
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_trans ?_ h4)
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    have h5 : signedCumulant (cutLaw ε g lam R 0) (e fun i => (v i : Site)) = signedCumulant (cutLaw ε g lam R 0) fun i => (v i : Site) := H.cumulant_shift (fun i => (v i : Site)) u
    simp only [Function.comp_apply, Φ, h5]
    have h6 : weight x F (fun _ => 1) k (fun i => (v i : Site)) * (M * probeSize ε R) ^ 2 ≤ (∏ i, f (e (fun i => (v i : Site)) i)) * δ (v (Sum.inl 0)) := by
      have h0 : 0 ≤ (∏ i, f (e (fun i => (v i : Site)) i)) * δ (v (Sum.inl 0)) := mul_nonneg (prod_nonneg fun _ _ => hf0 _) (hδ0 _)
      have hnear (z : Site) (hz : ‖siteToSpace z - siteToSpace x‖ ≤ s * R) : f (z + u) = M * probeSize ε R := hfeq _ (by
        have h7 : siteToSpace (z + u) - siteToSpace x = (siteToSpace z - siteToSpace x) + siteToSpace u := by
          ext i
          simp [siteToSpace]
          ring
        rw [h7]
        linarith [norm_add_le (siteToSpace z - siteToSpace x) (siteToSpace u)])
      rw [weight]
      split_ifs with h7 h8
      · by_cases h9 : ∃ j, k (v (Sum.inr j)) = 0
        · obtain ⟨j, hj⟩ := h9
          rw [prod_eq_zero (mem_univ j) (by rw [hj, abs_zero]), mul_zero, zero_mul]
          exact h0
        push Not at h9
        have h10 (j : Fin m) : f (e (fun i => (v i : Site)) (Sum.inr j)) = M * probeSize ε R := hnear _ (by
          by_contra h
          exact h9 j (hk0 _ (not_le.1 h)))
        have h11 : f (e (fun i => (v i : Site)) (Sum.inl 0)) = M * probeSize ε R := hnear _ (by beta_reduce; rw [h7, sub_self, norm_zero]; exact hsR.le)
        have h12 : f (e (fun i => (v i : Site)) (Sum.inl 1)) = M * probeSize ε R := hnear _ (hF _ h8)
        rw [Fintype.prod_sum_type, Fin.prod_univ_two, h11, h12, prod_congr rfl fun j _ => h10 j, show δ (v (Sum.inl 0)) = 1 from ite_eq_left h7, mul_one, mul_one, one_mul, mul_comm, sq]
        exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hk _) (by positivity)
      · simpa using h0
      · simpa using h0
      · simpa using h0
    calc _ = signedCumulant (cutLaw ε g lam R 0) (fun i => (v i : Site)) * (weight x F (fun _ => 1) k (fun i => (v i : Site)) * (M * probeSize ε R) ^ 2) := by ring
      _ ≤ signedCumulant (cutLaw ε g lam R 0) (fun i => (v i : Site)) * ((∏ i, f (e (fun i => (v i : Site)) i)) * δ (v (Sum.inl 0))) := mul_le_mul_of_nonneg_left h6 (hV _)
      _ = _ := by ring
  -- the average
  obtain ⟨A, hA, hAc⟩ := exists_translations hsR.le
  have h0 : 0 ≤ (∑ y ∈ F, |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k m)|) * (M * probeSize ε R) ^ 2 :=
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hAc h0).trans (le_trans ?_ hLY)
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum A _ _ fun u hu => htrans u (hA u hu)).trans ?_
  rw [← Summable.tsum_finsetSum fun u _ => hsum u]
  refine (summable_sum fun u _ => hsum u).tsum_le_tsum (fun v => ?_) hΦs
  rw [← mul_sum]
  refine mul_le_of_le_one_right (hΦ0 v) ?_
  have h1 (u : Site) : δ (v (Sum.inl 0) - u) = if u = v (Sum.inl 0) - x then 1 else 0 := by
    simp only [δ, sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm x, @eq_comm _ (v (Sum.inl 0))]
  simp only [h1, sum_ite_eq']
  split_ifs <;> norm_num

end Phi44Eps.Proofs.SourceCov
