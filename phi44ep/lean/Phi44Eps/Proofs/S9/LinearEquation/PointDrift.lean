module

public import Phi44Eps.Proofs.S9.LinearEquation.PointData
import Phi44Eps.Proofs.S9.Transfer.DriftControl
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The error of the drift, at a fixed source

Paper `paper/phi44eps.tex`, line 3282: the bound of `⟨∂W, (Q^{(i)}-Q) ∂W⟩` on unit probes (`exists_drift_error`). In the product rule at most one of the two factors is a first derivative, which grows like the amplitude of the source. The other one decays.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm Transfer

variable {ε M K c : ℝ} {T : SourceJet} {h : Field} {amp : Space → ℝ} {l : ℕ}

/-- The series of the drift converge, for every source: this needs the decay in `JetBound` only. -/
private theorem summable_of_bound (hM : 1 ≤ M) (hh : IsSource h) (hlin : ∀ n, 1 ≤ n → IsLinearAt T n h) (hb : ∀ m, 1 ≤ m → ∀ N, ∃ C, JetBound T m N 1 C) (hl : 1 ≤ l) (I : Finset (Fin l)) {q : Fin l → Field}
    (hq : ∀ i, (q i).support.Finite) : Summable (driftTerm (heatError M) T T I h q) := by
  obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
  obtain ⟨C, hC⟩ := JetBound.common (n := l) (T := fun _ => T) (D := {0}) (N := 1 + 0 + 4) (p := 1) fun m _ => (hb (m + 1) (by omega) (1 + 0 + 4)).imp fun C hC _ _ => hC
  obtain ⟨κ, -, hκ⟩ := heatError_fast hM (1 + 1 + 0 + 4)
  have hlin' (m : ℕ) (_ : m ≤ l) := hlin (m + 1) (Nat.le_add_left 1 m)
  exact (linear_tsum (F := fun y q => driftTerm (heatError M) T T I h q y) (fun y => linear_driftTerm (heatError M) hlin' hlin' I y)
    (summable_driftTerm (N := 0) (u := 1) (p := 1) (fun m hm => hC m hm 0 rfl) (fun m hm => hC m hm 0 rfl) le_rfl le_rfl hκ hA hh' hl I)).1 q hq

theorem PointData.summable_drift (H : PointData ε M K c T h amp) (hl : 1 ≤ l) (I : Finset (Fin l)) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) : Summable (driftTerm (heatError M) T T I h q) :=
  summable_of_bound H.one_le H.source H.linear H.bound hl I hq

private theorem linear_term (Q : Site → ℝ) (hlin : ∀ m, IsLinearAt T (m + 1) h) (hs : ∀ I (q : Fin l → Field), (∀ i, (q i).support.Finite) → Summable (driftTerm Q T T I h q)) : IsLinearAt (jetDrift Q T T) l h := by
  intro q hq i u v a b hu hv
  have h1 (I : Finset (Fin l)) := (linear_tsum (F := fun y q => driftTerm Q T T I h q y) (fun y => linear_driftTerm Q (fun m _ => hlin m) (fun m _ => hlin m) I y) fun x => hs I _ fun i => finite_support_single _).2 q hq i u v a b hu hv
  rw [jetDrift_eq, jetDrift_eq, jetDrift_eq, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun I _ => h1 I

/-- The derivatives of the two parts of the error are linear, for every source. -/
theorem linear_error (hM : 1 ≤ M) (hh : IsSource h) (hlin : ∀ n, 1 ≤ n → IsLinearAt T n h) (hb : ∀ m, 1 ≤ m → ∀ N, ∃ C, JetBound T m N 1 C) (hl : 1 ≤ l) :
    IsLinearAt (jetTrace (heatError M) T) l h ∧ IsLinearAt (jetDrift (heatError M) T T) l h := by
  refine ⟨?_, linear_term _ (fun m => hlin (m + 1) (Nat.le_add_left 1 m)) fun I _ hq => summable_of_bound hM hh hlin hb hl I hq⟩
  obtain ⟨C, hC⟩ := hb (l + 1 + 1) (by omega) (0 + 8)
  obtain ⟨κ, -, hκ⟩ := heatError_fast hM 0
  exact linear_wTrace (n := l) (N := 0) hC hh (hlin _ (by omega)) (K := fun p => heatError M (p.1 - p.2)) (κ := κ) (fun p => (hκ _).trans_eq (by simp)) hl

/-- The points of `I` and of `I^c`, joined through a point. -/
private theorem diam_split (x : Fin l → Space) (I : Finset (Fin l)) (u : Space) (i₀ : Fin l) :
    configDiam x ≤ configDiam (join (on I x) u) + configDiam (join (on Iᶜ x) u) ∧ ‖u - x i₀‖ ≤ configDiam (join (on I x) u) + configDiam (join (on Iᶜ x) u) := by
  have h1 := configDiam_nonneg (join (on I x) u)
  have h2 := configDiam_nonneg (join (on Iᶜ x) u)
  have h3 (J : Finset (Fin l)) (i : Fin l) (hi : i ∈ J) : ‖u - x i‖ ≤ configDiam (join (on J x) u) := by
    obtain ⟨j, rfl⟩ := exists_index hi
    exact dist_le_join (on J x) u j
  have h4 (i : Fin l) : ‖u - x i‖ ≤ configDiam (join (on I x) u) ∨ ‖u - x i‖ ≤ configDiam (join (on Iᶜ x) u) := by
    by_cases hi : i ∈ I
    · exact .inl (h3 I i hi)
    · exact .inr (h3 Iᶜ i (mem_compl.2 hi))
  have h5 (J : Finset (Fin l)) (i j : Fin l) (hi : i ∈ J) (hj : j ∈ J) : ‖x i - x j‖ ≤ configDiam (join (on J x) u) := by
    obtain ⟨i', rfl⟩ := exists_index hi
    obtain ⟨j', rfl⟩ := exists_index hj
    exact (dist_le_configDiam (on J x) i' j').trans (diam_le_join _ u)
  refine ⟨configDiam_le (add_nonneg h1 h2) fun i j => ?_, by rcases h4 i₀ with h | h <;> linarith⟩
  have h6 := norm_sub_le_norm_sub_add_norm_sub (x i) u (x j)
  rw [norm_sub_rev (x i) u] at h6
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · linarith [h5 I i j hi hj]
  · linarith [h3 I i hi, h3 Iᶜ j (mem_compl.2 hj)]
  · linarith [h3 Iᶜ i (mem_compl.2 hi), h3 I j hj]
  · linarith [h5 Iᶜ i j (mem_compl.2 hi) (mem_compl.2 hj)]

private theorem exp_split {c d d' D t : ℝ} (hc : 0 < c) (h1 : D ≤ d + d') (h2 : t ≤ d + d') : Real.exp (-(c * d)) * Real.exp (-(c * d')) ≤ Real.exp (-(c / 2 * D)) * (Real.exp (-(c / 4 * t)) * Real.exp (-(c / 4 * t))) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- **The error of the drift.** -/
theorem exists_drift_error {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M K : ℝ} {T : SourceJet} {h : Field} {amp : Space → ℝ}, PointData ε M K c T h amp → ∀ {l : ℕ} (hl : 1 ≤ l), l ≤ 8 → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ j, IsUnitProbe ε M (M • x j) (q j)) →
    (∀ j, (q j).support.Finite) → |jetDrift (heatError M) T T l h q| ≤ C * K ^ 2 * M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) * (1 + amp (x ⟨0, hl⟩)) ^ 2 * Real.exp (-(c / 2 * configDiam x)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_soft_probe (D := 4) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := exists_pairing_le
  obtain ⟨C₃, hC₃, h3⟩ := exists_site_sum (c := c / 4) (by positivity)
  obtain ⟨P, hP0, hP⟩ := Derivatives.exists_pow_mul_exp_le (κ := c / 4) (by positivity) 2
  refine ⟨2 ^ 8 * (C₂ * (C₁ ^ 2 * P * C₃)), by positivity, fun {ε M K T h amp} H {l} hl hl8 x q hq hfin => ?_⟩
  have hM0 : 0 < M := by linarith [H.one_le]
  have hMp : 0 < M ^ (3 + alphaExp ε) := Real.rpow_pos_of_pos hM0 _
  have hK := H.nonneg
  set a := 1 + amp (x ⟨0, hl⟩) with ha
  have ha0 : 0 ≤ a := by linarith [H.amp_nonneg (x ⟨0, hl⟩)]
  have hE := Real.exp_pos (-(c / 2 * configDiam x))
  have hcard (J : Finset (Fin l)) : J.card ≤ l := by simpa using Finset.card_le_univ J
  have hsub (J : Finset (Fin l)) (i) : ((fun j => q (J.orderEmbOfFin rfl j)) i).support.Finite := hfin _
  -- one factor
  let L (J : Finset (Fin l)) (u : Space) : ℝ := K * (1 + amp u) * Real.exp (-(c * configDiam (join (on J x) u)))
  have hval (J : Finset (Fin l)) (u : Space) (p : Field) (hp : IsUnitProbe ε M (M • u) p) : |T (J.card + 1) h (subfamilySnoc q J p)| ≤ L J u := by
    have := H.value (J.card + 1) (by have := hcard J; omega) (join (on J x) u) _ (probe_snoc (x := on J x) (q := fun j => q (J.orderEmbOfFin rfl j)) (fun j => hq _) hp) (Fin.last _)
    rwa [join_last] at this
  have hslow (J : Finset (Fin l)) (u v : Space) : L J u ≤ 4 * Real.exp (‖u - v‖ / 2) * L J v := by
    have k1 := exp_diam_slow hc.le (a := join (on J x) u) (b := join (on J x) v) (Fin.last _) fun i hi => join_ne_last _ u v i hi
    rw [join_last, join_last] at k1
    have k2 := H.amp_shift u v
    set t := ‖u - v‖
    have ht : 0 ≤ t := norm_nonneg _
    have k3 : 1 + t ≤ 4 * Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have k4 : Real.exp (c * t) ≤ Real.exp (t / 4) := Real.exp_le_exp.2 (by nlinarith [H.le])
    have k5 : Real.exp (t / 4) * Real.exp (t / 4) = Real.exp (t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hv : 0 ≤ 1 + amp v := by linarith [H.amp_nonneg v]
    calc L J u ≤ K * (4 * Real.exp (t / 4) * (1 + amp v)) * (Real.exp (t / 4) * Real.exp (-(c * configDiam (join (on J x) v)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (k2.trans (mul_le_mul_of_nonneg_right k3 hv)) hK) (k1.trans (mul_le_mul_of_nonneg_right k4 (Real.exp_pos _).le)) (Real.exp_pos _).le (by positivity)
      _ = 4 * (Real.exp (t / 4) * Real.exp (t / 4)) * L J v := by
          simp only [L]
          ring
      _ = _ := by rw [k5]
  -- one term
  have hterm (I : Finset (Fin l)) : |∑' y, driftTerm (heatError M) T T I h q y| ≤ C₂ * (C₁ ^ 2 * P * C₃) * K ^ 2 * M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) * a ^ 2 * Real.exp (-(c / 2 * configDiam x)) := by
    let Ψ : Field → Field → ℝ := fun u v => T (I.card + 1) h (subfamilySnoc q I u) * T (Iᶜ.card + 1) h (subfamilySnoc q Iᶜ v)
    have hlin (J : Finset (Fin l)) : IsFiniteLinear fun u => T (J.card + 1) h (subfamilySnoc q J u) := snoc_linear H (hsub J)
    have hΨ : IsFiniteBilinear Ψ := ⟨fun v _ u u' b b' hu hu' => by
      have := hlin I u u' b b' hu hu'
      simp only [Ψ] at this ⊢
      rw [this]
      ring, fun u _ v v' b b' hv hv' => by
      have := hlin Iᶜ v v' b b' hv hv'
      simp only [Ψ] at this ⊢
      rw [this]
      ring⟩
    have hPy (y : Site) (A B : Field) (hA : A.support.Finite) (hB : B.support.Finite) (hA' : ∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) (hB' : ∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) :
        |Ψ A B| ≤ C₁ ^ 2 * K ^ 2 * a ^ 2 * P * Real.exp (-(c / 2 * configDiam x)) * Real.exp (-(c / 4 * ‖scaledSite M y - x ⟨0, hl⟩‖)) := by
      simp only [siteDecay_eq hM0] at hA' hB'
      set u := scaledSite M y
      have k1 := h1 H.one_le (hlin I) (hval I) (hslow I) u hA hA'
      have k2 := h1 H.one_le (hlin Iᶜ) (hval Iᶜ) (hslow Iᶜ) u hB hB'
      obtain ⟨k3, k4⟩ := diam_split x I u ⟨0, hl⟩
      set t := ‖u - x ⟨0, hl⟩‖
      have ht : 0 ≤ t := norm_nonneg _
      have hu : 0 ≤ 1 + amp u := by linarith [H.amp_nonneg u]
      have hL (J : Finset (Fin l)) : 0 ≤ L J u := mul_nonneg (mul_nonneg hK hu) (Real.exp_pos _).le
      have k5 : (1 + amp u) ^ 2 ≤ (1 + t) ^ 2 * a ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hu (H.amp_shift _ _) 2
      have k6 := hP t ht
      have k7 := exp_split hc k3 k4
      have he := Real.exp_pos (-(c / 4 * t))
      rw [show |Ψ A B| = _ from abs_mul _ _]
      calc _ ≤ C₁ * L I u * (C₁ * L Iᶜ u) := mul_le_mul k1 k2 (abs_nonneg _) (mul_nonneg hC₁ (hL _))
        _ = C₁ ^ 2 * K ^ 2 * ((1 + amp u) ^ 2 * (Real.exp (-(c * configDiam (join (on I x) u))) * Real.exp (-(c * configDiam (join (on Iᶜ x) u))))) := by
          simp only [L]
          ring
        _ ≤ C₁ ^ 2 * K ^ 2 * ((1 + t) ^ 2 * a ^ 2 * (Real.exp (-(c / 2 * configDiam x)) * (Real.exp (-(c / 4 * t)) * Real.exp (-(c / 4 * t))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul k5 k7 (by positivity) (by positivity)) (by positivity)
        _ = C₁ ^ 2 * K ^ 2 * a ^ 2 * Real.exp (-(c / 2 * configDiam x)) * Real.exp (-(c / 4 * t)) * ((1 + t) ^ 2 * Real.exp (-(c / 4 * t))) := by ring
        _ ≤ C₁ ^ 2 * K ^ 2 * a ^ 2 * Real.exp (-(c / 2 * configDiam x)) * Real.exp (-(c / 4 * t)) * P := mul_le_mul_of_nonneg_left k6 (by positivity)
        _ = _ := by ring
    have h5 := h2 H.one_le hΨ hPy (Q := C₁ ^ 2 * K ^ 2 * a ^ 2 * P * Real.exp (-(c / 2 * configDiam x)) * (C₃ * M ^ 3)) (fun F => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h3 M H.one_le _ F) (by positivity)) ((H.summable_drift hl I hfin).congr fun p => mul_assoc _ _ _)
    have h7 : ∑' y, driftTerm (heatError M) T T I h q y = ∑' p : Site × Site, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1) := tsum_congr fun p => mul_assoc _ _ _
    rw [h7]
    refine h5.trans_eq ?_
    have h6 : M⁻¹ ^ 8 * M ^ 3 = M⁻¹ ^ 5 := by field_simp
    calc _ = C₂ * (C₁ ^ 2 * P * C₃) * K ^ 2 * (M⁻¹ ^ 8 * M ^ 3) * M ^ (3 + alphaExp ε) * a ^ 2 * Real.exp (-(c / 2 * configDiam x)) := by ring
      _ = _ := by rw [h6]
  rw [jetDrift_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun I _ => hterm I).trans ?_)
  have h8 : ((univ : Finset (Finset (Fin l))).card : ℝ) ≤ 2 ^ 8 := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hl8
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq ?_
  ring

end Phi44Eps.Proofs.LinearEq
