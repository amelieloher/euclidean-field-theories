module

public import Phi44Eps.Proofs.S1314.Sources.PairJet
import Phi44Eps.Proofs.S1314.Sources.JetDecay
import Phi44Eps.Proofs.S9.Transfer.DriftControl
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The convergence of the series in the linear equation, for every order

Paper `paper/phi44eps.tex`, lines 5160–5165. If all norms of the derivatives of `T` are finite, then the series in `tr(Q ∂²T)` and in `⟨∂W, Q ∂T⟩`, `W = log Z_R`, converge absolutely for the derivatives of every order `ℓ ≥ 1`, at every source.
(The bound of the values by the norms gives this for `ℓ ≤ 7` only; see `JetDecay`.)
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε R : ℝ} {T W : SourceJet} {n : ℕ} {h : Field} {Q : Site → ℝ} {u : ℕ}

private theorem ofFn_snoc_perm (x : Fin n → Site) (y : Site) : (List.ofFn (Fin.snoc (α := fun _ => Site) x y)).Perm (y :: List.ofFn x) := by
  have h3 : List.ofFn (Fin.snoc (α := fun _ => Site) x y) = List.ofFn x ++ [y] := by
    rw [List.ofFn_succ_last]
    simp
  rw [h3]
  exact List.perm_append_singleton _ _

private theorem value_snoc (hT : IsSourceJet T) (hh : IsSource h) (x : Fin n → Site) (y : Site) : T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) x y)) = listValue T h (y :: List.ofFn x) := by
  rw [← listValue_ofFn T h]
  exact listValue_perm hT hh (by simp) (ofFn_snoc_perm x y)

private theorem ofFn_ne_nil (hn : 1 ≤ n) (x : Fin n → Site) : List.ofFn x ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  rw [List.length_ofFn, List.length_nil] at h1
  omega

private theorem summable_weights : Summable fun y : Site × Site => (siteWeight y.1 ^ 4)⁻¹ * (siteWeight y.2 ^ 4)⁻¹ :=
  summable_weight.mul_of_nonneg summable_weight (fun x => inv_nonneg.2 (pow_nonneg (siteWeight_pos x).le _)) fun x => inv_nonneg.2 (pow_nonneg (siteWeight_pos x).le _)

private theorem rpow_neg_le {t : ℝ} (ht : 1 ≤ t) {e : ℝ} {m : ℕ} (he : e ≤ -m) : t ^ e ≤ (t ^ m)⁻¹ := by
  refine (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq ?_
  rw [Real.rpow_neg (zero_le_one.trans ht), Real.rpow_natCast]

private theorem weights_aux {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a ≤ b * c) : (c ^ 50)⁻¹ * (a * (b ^ 50)⁻¹) ≤ (a ^ 4)⁻¹ * (b ^ 4)⁻¹ := by
  have ha0 := one_pos.trans_le ha
  have hb0 := one_pos.trans_le hb
  have hc0 := one_pos.trans_le hc
  have h1 : a ^ 5 ≤ b ^ 5 * c ^ 5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha0.le h 5
  have h2 : a ^ 5 * b ^ 4 ≤ c ^ 50 * b ^ 50 := by
    calc _ ≤ b ^ 5 * c ^ 5 * b ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ 5 * b ^ 9 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hc (by norm_num)) (pow_le_pow_right₀ hb (by norm_num)) (by positivity) (by positivity)
  calc _ = a / (c ^ 50 * b ^ 50) := by field_simp
    _ ≤ a / (a ^ 5 * b ^ 4) := div_le_div_of_nonneg_left ha0.le (by positivity) h2
    _ = _ := by field_simp

private theorem weights_aux' {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : b ≤ a * c) : (c ^ 50)⁻¹ * ((a ^ 50)⁻¹ * b ^ 40) ≤ (a ^ 4)⁻¹ * (b ^ 4)⁻¹ := by
  have ha0 := one_pos.trans_le ha
  have hb0 := one_pos.trans_le hb
  have hc0 := one_pos.trans_le hc
  have h1 : b ^ 44 ≤ a ^ 44 * c ^ 44 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb0.le h 44
  have h2 : b ^ 44 * a ^ 4 ≤ c ^ 50 * a ^ 50 := by
    calc _ ≤ a ^ 44 * c ^ 44 * a ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ 44 * a ^ 48 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hc (by norm_num)) (pow_le_pow_right₀ ha (by norm_num)) (by positivity) (by positivity)
  calc _ = b ^ 40 / (c ^ 50 * a ^ 50) := by field_simp
    _ ≤ b ^ 40 / (b ^ 44 * a ^ 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = _ := by field_simp

private theorem siteWeight_sub_comm (x y : Site) : siteWeight (x - y) = siteWeight (y - x) := by
  rw [siteWeight, siteWeight, siteNorm, siteNorm, siteToSpace_sub, siteToSpace_sub, norm_sub_rev]

section

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) (hT : IsSourceJet T) (hfin : ∀ n, 1 ≤ n → jetNorm ε R T n < ⊤)
include hε hR hT hfin

/-- The first derivative at `δ_y`. -/
private theorem exists_one_bound {m : ℕ} (hm : 1 ≤ m) (A : ℝ) (hA : 1 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y h, GrowsBy A h → |T m h (deltas fun _ => y)| ≤ C * siteWeight y ^ (40 * m) := by
  obtain ⟨C, hC, h1⟩ := exists_value_bound hε hR hm (jetNorm ε R T m).toReal
  refine ⟨C * A ^ (40 * m), by positivity, fun y h hh => ?_⟩
  have h2 := h1 R ⟨hR, le_rfl⟩ T (fun h hh => hT.linear _ hm h hh) (ENNReal.ofReal_toReal (hfin _ hm).ne).ge A hA h hh (fun _ => y) ⟨0, by omega⟩
  have : siteDiam (fun _ : Fin m => y) = 0 := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    simp [siteDiam, configDiam]
  rw [this] at h2
  simpa using h2

/-- **The trace** converges absolutely, for every order. -/
theorem summable_trace_of_norms (hQ : ∃ κ : ℝ, ∀ y, |Q y| ≤ κ) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Summable fun y => traceTerm Q T y n h q := by
  obtain ⟨κ, hκ⟩ := hQ
  obtain ⟨A, hA, hhA⟩ := exists_growsBy hh
  refine (linear_tsum (fun y => linear_traceTerm Q (hT.linear _ (by omega) h hh) y) fun x => ?_).1 q hq
  obtain ⟨C, hC, h1⟩ := decay_two hε hR hT hfin (ofFn_ne_nil hn x) A hA
  refine Summable.of_norm_bounded (summable_weights.mul_left (|κ| * C)) fun y => ?_
  have e : traceTerm Q T y n h (deltas x) = Q (y.1 - y.2) * listValue T h (y.1 :: y.2 :: List.ofFn x) := by
    change Q (y.1 - y.2) * T (n + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) (deltas x) (Pi.single y.1 1)) (Pi.single y.2 1)) = _
    have e1 := deltas_snoc x y.1
    have e2 := deltas_snoc (Fin.snoc (α := fun _ => Site) x y.1) y.2
    simp only [snoc] at e1 e2
    rw [← e1, ← e2, value_snoc hT hh]
    refine congrArg _ (listValue_perm hT hh (by simp) ?_)
    exact ((ofFn_snoc_perm x y.1).cons y.2).trans (List.Perm.swap _ _ _)
  have h2 := h1 y h hhA
  have hw1 := one_le_weight y.1
  have hw2 := one_le_weight y.2
  have h3 : (siteWeight y.1 * siteWeight y.2) ^ (-130 : ℝ) ≤ (siteWeight y.1 ^ 4)⁻¹ * (siteWeight y.2 ^ 4)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact rpow_neg_le (one_le_mul_of_one_le_of_one_le hw1 hw2) (by norm_num)
  rw [Real.norm_eq_abs, e, abs_mul, mul_assoc]
  exact mul_le_mul ((hκ _).trans (le_abs_self κ)) (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) (abs_nonneg _) (abs_nonneg _)

/-- **The drift** converges absolutely, for every order. -/
theorem summable_drift_of_norms (hQ : ∀ M : ℕ, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ y, |Q y| ≤ κ * (siteWeight y ^ M)⁻¹) (hW : ∀ m, 1 ≤ m → ∀ N, ∃ C, JetBound W m N 1 C) (hlW : ∀ m, IsLinearAt W (m + 1) h) (hn : 1 ≤ n) (hh : IsSource h)
    (I : Finset (Fin n)) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Summable (driftTerm Q W T I h q) := by
  obtain ⟨A, hA, hhA⟩ := exists_growsBy hh
  obtain ⟨κ, hκ, hQ⟩ := hQ 50
  refine (linear_tsum (fun y => linear_driftTerm Q (fun m _ => hlW m) (fun m _ => hT.linear (m + 1) (by omega) h hh) I y) fun x => ?_).1 q hq
  obtain ⟨CW, hCW⟩ := hW (I.card + 1) (by omega) 50
  have hCW0 := hCW.nonneg
  have hA0 : 0 ≤ A := by linarith
  -- the values of the two factors
  have key : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ y : Site × Site, |W (I.card + 1) h (deltas (subSites x I y.1))| * |T (Iᶜ.card + 1) h (deltas (subSites x Iᶜ y.2))| ≤ a * b * (siteWeight y.1 * (siteWeight y.2 ^ 50)⁻¹) ∨
      |W (I.card + 1) h (deltas (subSites x I y.1))| * |T (Iᶜ.card + 1) h (deltas (subSites x Iᶜ y.2))| ≤ a * b * ((siteWeight y.1 ^ 50)⁻¹ * siteWeight y.2 ^ 40) := by
    have hdiam {m : ℕ} (z : Fin m → Site) : ((1 + siteDiam z) ^ 50)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg))
    by_cases hI : Iᶜ.card = 0
    · have hI0 : 0 < I.card := by
        have := card_add_card_compl I
        rw [Fintype.card_fin] at this
        omega
      have hx (y : Site) : subSites x Iᶜ y = fun _ => y := by
        funext i
        have : i = Fin.last _ := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        rw [this, subSites_last]
      obtain ⟨CT, hCT, h1⟩ := exists_one_bound hε hR hT hfin (m := Iᶜ.card + 1) (by omega) A hA
      have hm40 : 40 * (Iᶜ.card + 1) = 40 := by omega
      rw [hm40] at h1
      refine ⟨CW * A * siteWeight (x (I.orderEmbOfFin rfl ⟨0, hI0⟩)) ^ 51, CT, mul_nonneg (mul_nonneg hCW0 hA0) (pow_nonneg (siteWeight_pos _).le _), hCT, fun y => Or.inr ?_⟩
      set w₀ := siteWeight (x (I.orderEmbOfFin rfl ⟨0, hI0⟩))
      have hw0 : 0 < w₀ := siteWeight_pos _
      have h2 := hCW.bound A hA h hhA (subSites x I y.1) (Fin.castSucc ⟨0, hI0⟩)
      rw [subSites_index, pow_one, pow_one] at h2
      have h3 := weight_le_diam (subSites x I y.1) (Fin.castSucc ⟨0, hI0⟩) (Fin.last _)
      rw [subSites_index, subSites_last] at h3
      have hw1 := siteWeight_pos y.1
      have hD : 0 < 1 + siteDiam (subSites x I y.1) := add_pos_of_pos_of_nonneg one_pos Metric.diam_nonneg
      have h4 : ((1 + siteDiam (subSites x I y.1)) ^ 50)⁻¹ ≤ w₀ ^ 50 * (siteWeight y.1 ^ 50)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm (_ ^ 50), ← mul_pow]
        exact pow_le_pow_left₀ hw1.le h3 _
      have h5 : |W (I.card + 1) h (deltas (subSites x I y.1))| ≤ CW * A * w₀ ^ 51 * (siteWeight y.1 ^ 50)⁻¹ := by
        refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hw0.le) (mul_nonneg hCW0 hA0)).trans_eq ?_)
        rw [pow_succ w₀ 50]
        ring
      have h6 := h1 y.2 h hhA
      rw [← hx] at h6
      refine (mul_le_mul h5 h6 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    · obtain ⟨CT, hCT, h1⟩ := decay_one hε hR hT hfin (ofFn_ne_nil (by omega) fun j => x (Iᶜ.orderEmbOfFin rfl j)) A hA
      refine ⟨CW * A, CT, mul_nonneg hCW0 hA0, hCT, fun y => Or.inl ?_⟩
      have h2 := hCW.bound A hA h hhA (subSites x I y.1) (Fin.last _)
      rw [subSites_last, pow_one, pow_one] at h2
      have hw1 := siteWeight_pos y.1
      have h3 : |W (I.card + 1) h (deltas (subSites x I y.1))| ≤ CW * A * siteWeight y.1 := h2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw1.le (hdiam _)) (mul_nonneg hCW0 hA0))
      have h4 := h1 y.2 h hhA
      have e : T (Iᶜ.card + 1) h (deltas (subSites x Iᶜ y.2)) = listValue T h (y.2 :: List.ofFn fun j => x (Iᶜ.orderEmbOfFin rfl j)) := value_snoc hT hh _ _
      rw [e]
      have h5 := h4.trans (mul_le_mul_of_nonneg_left (rpow_neg_le (one_le_weight y.2) (m := 50) (by norm_num)) hCT)
      refine (mul_le_mul h3 h5 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
  obtain ⟨a, b, ha, hb, h1⟩ := key
  refine Summable.of_norm_bounded (summable_weights.mul_left (κ * (a * b))) fun y => ?_
  rw [Real.norm_eq_abs, driftTerm, subfamilySnoc_deltas, subfamilySnoc_deltas, abs_mul, abs_mul, mul_assoc, mul_assoc κ]
  have hw1 := one_le_weight y.1
  have hw2 := one_le_weight y.2
  have hw3 := one_le_weight (y.1 - y.2)
  have h2 := weight_le_mul_sub y.1 y.2
  have h3 : siteWeight y.2 ≤ siteWeight y.1 * siteWeight (y.1 - y.2) := by
    have := weight_le_mul_sub y.2 y.1
    rwa [siteWeight_sub_comm] at this
  have p1 : 0 < siteWeight y.1 := siteWeight_pos _
  have p2 : 0 < siteWeight y.2 := siteWeight_pos _
  have p3 : 0 < siteWeight (y.1 - y.2) := siteWeight_pos _
  rcases h1 y with h4 | h4
  · refine (mul_le_mul (hQ _) h4 (by positivity) (by positivity)).trans ?_
    have h5 : (siteWeight (y.1 - y.2) ^ 50)⁻¹ * (siteWeight y.1 * (siteWeight y.2 ^ 50)⁻¹) ≤ (siteWeight y.1 ^ 4)⁻¹ * (siteWeight y.2 ^ 4)⁻¹ := weights_aux hw1 hw2 hw3 h2
    calc _ = κ * (a * b) * ((siteWeight (y.1 - y.2) ^ 50)⁻¹ * (siteWeight y.1 * (siteWeight y.2 ^ 50)⁻¹)) := by ring
      _ ≤ κ * (a * b) * _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  · refine (mul_le_mul (hQ _) h4 (by positivity) (by positivity)).trans ?_
    have h5 := weights_aux' hw1 hw2 hw3 h3
    calc _ = κ * (a * b) * ((siteWeight (y.1 - y.2) ^ 50)⁻¹ * ((siteWeight y.1 ^ 50)⁻¹ * siteWeight y.2 ^ 40)) := by ring
      _ ≤ κ * (a * b) * _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring

end

end Phi44Eps.Proofs.SourceFlow
