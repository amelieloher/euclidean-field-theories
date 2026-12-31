module

public import SigmaModel.Statements.Moves.Count
public import SigmaModel.Proofs.Moves.Potential.Origins
public import SigmaModel.Proofs.Moves.Potential.Weights

/-! # CompactReflectionPotential (P2:L1241–1249)

Use the reflected isolation estimate for interior origins, the strip estimate
for the remaining origins, and then a small exponential weight.
-/

public section

namespace SigmaModel

open Compact MovePotential CostTuples

namespace MovePotential

private theorem choose_margin (k s₀ : ℕ) {D rate c₀ : ℝ}
    (hD : 0 < D) (hrate : 0 < rate) (hc₀ : 0 < c₀) :
    ∃ s : ℕ, s₀ ≤ s ∧ D * ((2 * k + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-rate * s) ≤ c₀ / 4 := by
  let A := D * ((2 * k + 1 : ℕ) : ℝ) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨s, hs⟩ := exists_nat_gt (4 * A / (c₀ * rate))
  refine ⟨max s s₀, le_max_right _ _, ?_⟩
  have hss : (s : ℝ) ≤ (max s s₀ : ℕ) := by exact_mod_cast le_max_left s s₀
  have h := (div_lt_iff₀ (mul_pos hc₀ hrate)).mp hs
  have hbig : 4 * A ≤ c₀ * (rate * (max s s₀ : ℕ)) := by
    calc
      _ ≤ c₀ * rate * s := by linarith
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have he : rate * (max s s₀ : ℕ) ≤ Real.exp (rate * (max s s₀ : ℕ)) := by
    linarith [Real.add_one_le_exp (rate * (max s s₀ : ℕ))]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have hm := mul_le_mul_of_nonneg_left he hc₀.le
  linarith

private theorem choose_side (k w : ℕ) {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) :
    ∃ t : ℕ, 32 * (k + w + 1) ≤ t ∧
      D * (((t + 4 * k + 2 * w + 1 : ℕ) : ℝ) ^ 2 - ((t + 1 : ℕ) : ℝ) ^ 2) ≤
        c₀ / 8 * (t : ℝ) ^ 2 ∧
      ((t + 2 * (k + w) : ℕ) : ℝ) ^ 2 ≤ 5 / 4 * (t : ℝ) ^ 2 := by
  let b : ℝ := 4 * k + 2 * w
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (32 * (k + w + 1 : ℕ) + 24 * b * D / c₀)
  have ht₁ : (32 * (k + w + 1 : ℕ) : ℝ) ≤ t := by
    have : 0 ≤ 24 * b * D / c₀ := by positivity
    linarith
  refine ⟨t, by exact_mod_cast ht₁, ?_, ?_⟩
  · have ht₂ : 24 * b * D ≤ c₀ * t := by
      rw [mul_comm c₀]
      apply (div_le_iff₀ hc₀).1
      linarith [show 0 ≤ (32 * (k + w + 1 : ℕ) : ℝ) by positivity]
    have hb₂ : b + 2 ≤ t := by
      push_cast at ht₁
      dsimp [b]
      linarith
    push_cast
    have hdiff : ((t : ℝ) + 4 * k + 2 * w + 1) ^ 2 - ((t : ℝ) + 1) ^ 2 ≤
        b * (3 * t) := by
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (t : ℝ) + b + 2 ≤ 3 * t by
        linarith) hb
      dsimp [b] at hmul ⊢
      nlinarith
    calc
      _ ≤ D * (b * (3 * t)) := mul_le_mul_of_nonneg_left hdiff hD.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg t : 0 ≤ (t : ℝ))]
  · push_cast at ht₁ ⊢
    have ht₃ : (t : ℝ) + 2 * (k + w : ℝ) ≤ (17 / 16 : ℝ) * t := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) + 2 * (k + w : ℝ)) ht₃ 2
    nlinarith

private theorem reflection_sum_drop {R : ℕ} [NeZero R] (y : Site R R)
    (k w t : ℕ) (f : Site R R → ℝ) {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hR : 100 * (t + 2 * (k + w)) ≤ R)
    (ht : 32 * (k + w + 1) ≤ t)
    (hbudget : D * (((t + 4 * k + 2 * w + 1 : ℕ) : ℝ) ^ 2 -
      ((t + 1 : ℕ) : ℝ) ^ 2) ≤ c₀ / 8 * (t : ℝ) ^ 2)
    (hsize : ((t + 2 * (k + w) : ℕ) : ℝ) ^ 2 ≤ 5 / 4 * (t : ℝ) ^ 2)
    (hzero : ∀ z ∉ outerOrigins y k (t + 2 * (k + w)), f z = 0)
    (hcore : ∀ z, ball y k ⊆ squareCore z (t + 2 * (k + w)) w → f z ≤ -(3 * c₀ / 4))
    (hedge : ∀ z, ¬ ball y k ⊆ squareCore z (t + 2 * (k + w)) w → f z ≤ D) :
    ∑ z, f z ≤ -(c₀ / 2) * ((t + 2 * (k + w) : ℕ) : ℝ) ^ 2 := by
  classical
  let m := t + 2 * (k + w)
  let A := outerOrigins y k m
  let I := A.filter fun z => ball y k ⊆ squareCore z m w
  have hIA : I ⊆ A := Finset.filter_subset _ _
  have hinner : innerOrigins y k w t ⊆ I := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨innerOrigins_subset y k w t hz, innerOrigins_core hz⟩
  have hI : (t + 1) ^ 2 ≤ I.card := by
    have h := Finset.card_le_card hinner
    rwa [innerOrigins_card y k w t (by omega)] at h
  have hA : A.card = (t + 4 * k + 2 * w + 1) ^ 2 := by
    dsimp [A, m]
    rw [outerOrigins_card _ _ _ (by omega)]
    congr 1
    omega
  have hbad : (A \ I).card + I.card = A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIA]
    exact Nat.sub_add_cancel (Finset.card_le_card hIA)
  have hI' : ((t + 1 : ℕ) : ℝ) ^ 2 ≤ I.card := by exact_mod_cast hI
  have hA' : (A.card : ℝ) = ((t + 4 * k + 2 * w + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hA
  have hbad' : ((A \ I).card : ℝ) + I.card = A.card := by exact_mod_cast hbad
  have hg : ∑ z ∈ I, f z ≤ (I.card : ℝ) * (-(3 * c₀ / 4)) := by
    calc
      _ ≤ ∑ _z ∈ I, -(3 * c₀ / 4) := by
        exact Finset.sum_le_sum fun z hz => hcore z (Finset.mem_filter.mp hz).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hb : ∑ z ∈ A \ I, f z ≤ ((A \ I).card : ℝ) * D := by
    calc
      _ ≤ ∑ _z ∈ A \ I, D := by
        apply Finset.sum_le_sum
        intro z hz
        apply hedge
        intro h
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, h⟩)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun z _ hz => hzero z hz),
    ← Finset.sum_sdiff hIA]
  have hb₁ : ((A \ I).card : ℝ) ≤
      ((t + 4 * k + 2 * w + 1 : ℕ) : ℝ) ^ 2 - ((t + 1 : ℕ) : ℝ) ^ 2 := by linarith
  have hb₂ := (mul_le_mul_of_nonneg_left hb₁ hD.le).trans hbudget
  have hg₁ : (t : ℝ) ^ 2 ≤ I.card := by
    push_cast at hI'
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hg₂ := mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ 3 * c₀ / 4 by positivity)
  have hm := mul_le_mul_of_nonneg_left hsize (show 0 ≤ c₀ / 2 by positivity)
  nlinarith

private noncomputable def reflectionPotential {R n : ℕ} [NeZero R]
    (G : Config (Site R R) n → ℝ) (m : ℕ) (v : ℝ) (x : Site R R)
    (q : Config (Site R R) n) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * ∑ z, Real.exp (-v * siteDist z x) * centeredReflection G q z m

private theorem reflectionPotential_bound {R n : ℕ} [NeZero R]
    (G : Config (Site R R) n → ℝ) (m : ℕ) (v B J : ℝ) (x : Site R R)
    (q : Config (Site R R) n) (hJ : 0 ≤ J)
    (hm : 0 < m) (hB : ∑ z, Real.exp (-v * siteDist z x) ≤ B)
    (hb : ∀ z, |centeredReflection G q z m| ≤ J * (m : ℝ) ^ 3) :
    |reflectionPotential G m v x q| ≤ J * m * B := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold reflectionPotential
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹)]
  calc
    _ ≤ ((m : ℝ) ^ 2)⁻¹ *
        (∑ z, |Real.exp (-v * siteDist z x) * centeredReflection G q z m|) := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((m : ℝ) ^ 2)⁻¹ * (∑ z, Real.exp (-v * siteDist z x) * (J * (m : ℝ) ^ 3)) := by
      gcongr with z
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      gcongr
      exact hb z
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ ((m : ℝ) ^ 2)⁻¹ * (B * (J * (m : ℝ) ^ 3)) := by gcongr
        _ = _ := by field_simp

private theorem reflectionPotential_drop {R n : ℕ} [NeZero R]
    (G : Config (Site R R) n → ℝ) (m k : ℕ) (x y : Site R R)
    (q q' : Config (Site R R) n) {v ε M c₀ : ℝ}
    (hm : 0 < m) (hv : 0 ≤ v) (hR : m + 2 * k + 1 ≤ R)
    (he : Real.exp (v * (2 * (m + k) : ℕ)) - 1 ≤ ε)
    (hbudget : ((m + 2 * k + 1 : ℕ) : ℝ) ^ 2 * (ε * M) ≤ c₀ / 4 * (m : ℝ) ^ 2)
    (hsupp : ∀ z ∉ ball y k, q z = q' z)
    (habs : ∀ z, |centeredReflection G q' z m - centeredReflection G q z m| ≤ M)
    (hdrop : ∑ z, (centeredReflection G q' z m - centeredReflection G q z m) ≤
      -(c₀ / 2) * (m : ℝ) ^ 2) :
    reflectionPotential G m v x q' - reflectionPotential G m v x q ≤
      -(c₀ / 4) * Real.exp (-v * siteDist y x) := by
  let A := outerOrigins y k m
  let f := fun z => centeredReflection G q' z m - centeredReflection G q z m
  have hzero (z : Site R R) (hz : z ∉ A) : f z = 0 := by
    apply sub_eq_zero.mpr
    apply centeredReflection_agree
    intro a ha
    exact (hsupp a (fun hb => hz (outerOrigins_of_intersection hb ha))).symm
  have hw := weighted_increment x y (2 * (m + k)) A f hv he
    (fun _ hz => outerOrigins_dist hz) hzero (fun z _ => habs z)
  have hcard : (A.card : ℝ) = ((m + 2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast outerOrigins_card y k m hR
  rw [hcard] at hw
  have ht : Real.exp (v * siteDist y x) *
      (∑ z, Real.exp (-v * siteDist z x) * f z) ≤ -(c₀ / 4) * (m : ℝ) ^ 2 := by
    dsimp [f] at hw
    linarith
  have hp := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (-v * siteDist y x))
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hp
  have hmp := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((m : ℝ) ^ 2)⁻¹ by positivity)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcancel : ((m : ℝ) ^ 2)⁻¹ * (Real.exp (-(v * siteDist y x)) *
      (-(c₀ / 4) * (m : ℝ) ^ 2)) = -(c₀ / 4) * Real.exp (-v * siteDist y x) := by
    rw [neg_mul]
    field_simp
  rw [hcancel] at hmp
  simpa only [reflectionPotential, f, mul_sub, Finset.sum_sub_distrib] using hmp

end MovePotential

theorem CompactReflectionPotential.proof_of
    (hisolate : CompactReflectedIsolate.Stmt)
    (hmagnitude : CompactReflectedMagnitude.Stmt)
    (hboundary : CompactReflectedBoundary.Stmt) : CompactReflectionPotential.Stmt := by
  intro n hn C c agr hC hc hagr k s₀ c₀ hc₀
  obtain ⟨Dᵢ, hDᵢ, hi⟩ := hisolate n hn C agr hC hagr
  obtain ⟨s, hs₀, hs⟩ := choose_margin k s₀ hDᵢ hagr hc₀
  let w := s + 3
  obtain ⟨Dₑ, hDₑ, hb⟩ := hboundary n hn C c agr hC hc hagr k w s₀
  obtain ⟨Dₘ, hDₘ, hmag⟩ := hmagnitude n hn C c hC hc
  obtain ⟨t, ht, hbudget, hsize⟩ := choose_side k w hDₑ hc₀
  let m := t + 2 * (k + w)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm₄ : 4 * (k + w + 1) ≤ m := by dsimp [m]; omega
  let M : ℝ := 2 * Dₘ * (m : ℝ) ^ 3
  let K : ℝ := ((m + 2 * k + 1 : ℕ) : ℝ) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := c₀ * (m : ℝ) ^ 2 / (4 * K * M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨v, hv, he⟩ := exists_small_rate (2 * (m + k)) hε
  obtain ⟨B, hB₀, hB⟩ := exponential_mass hv
  have hweight : K * (ε * M) ≤ c₀ / 4 * (m : ℝ) ^ 2 := by
    dsimp [ε]
    have hMne := hM.ne'
    have hKne := hK.ne'
    rw [show K * (c₀ * (m : ℝ) ^ 2 / (4 * K * M) * M) =
      c₀ / 4 * (m : ℝ) ^ 2 by field_simp]
  refine ⟨m, v, Dₘ * m * B, hm, hv, by positivity, ?_⟩
  intro R _ hR τ hτ hτ₁ G hG hmatch x
  dsimp only
  have hmag' (q : Config (Site R R) n) (hq : q ∈ chart (τ / 8)) (a : Site R R) :
      |centeredReflection G q a m| ≤ Dₘ * (m : ℝ) ^ 3 :=
    (hmag R m hm hR τ hτ hτ₁ G hG a q hq).2
  refine ⟨fun q hq => reflectionPotential_bound G m v B Dₘ x q hDₘ.le (by omega)
    (hB R x) (hmag' q hq), ?_⟩
  intro y q q' hq hq' hsupp hdrop
  let f := fun z => centeredReflection G q' z m - centeredReflection G q z m
  have hzero : ∀ z ∉ outerOrigins y k m, f z = 0 := by
    intro z hz
    apply sub_eq_zero.mpr
    apply centeredReflection_agree
    intro a ha
    exact (hsupp a (fun hb => hz (outerOrigins_of_intersection hb ha))).symm
  have hcore (z : Site R R) (hz : ball y k ⊆ squareCore z m w) :
      f z ≤ -(3 * c₀ / 4) := by
    have hq₁ : q ∈ chart τ := fun e => (hq e).trans (by linarith)
    have hq₂ : q' ∈ chart τ := fun e => (hq' e).trans (by linarith)
    have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
    have hRsmall : (2 * m + 1 : ℝ) ≤ R := by
      exact_mod_cast (show 2 * m + 1 ≤ R by omega)
    have hcenter₀ : 0 ≤ 1 - (2 * m + 1 : ℝ) / R :=
      sub_nonneg.mpr ((div_le_one hRpos).2 hRsmall)
    have hcenter₁ : 1 - (2 * m + 1 : ℝ) / R ≤ 1 := by
      have : 0 ≤ (2 * m + 1 : ℝ) / R := by positivity
      linarith
    have h := hi R m s s₀ hm hR hs₀ τ hτ G hmatch z (ball y k) q q' hz
      hq₁ hq₂ hsupp _ hcenter₀ hcenter₁
    have hcard : ((ball y k).card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast ball_card_bound y k
    have hh : Dᵢ * ((ball y k).card : ℝ) * Real.exp (-agr * s) ≤ c₀ / 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hDᵢ.le)
        (Real.exp_nonneg _)).trans hs
    have h := (abs_le.mp (h.trans hh)).2
    dsimp [f, centeredReflection]
    linarith
  have hedge (z : Site R R) (hz : ¬ ball y k ⊆ squareCore z m w) : f z ≤ Dₑ :=
    (le_abs_self _).trans (hb R m hm₄ hR τ hτ hτ₁ G hG hmatch z y q q' hq hq' hsupp hz)
  have hunweighted := reflection_sum_drop y k w t f hDₑ hc₀ hR ht hbudget hsize
    hzero hcore hedge
  have habs (z : Site R R) : |f z| ≤ M := by
    dsimp [f, M]
    calc
      _ ≤ |centeredReflection G q' z m| + |centeredReflection G q z m| := abs_sub _ _
      _ ≤ _ := by linarith [hmag' q hq z, hmag' q' hq' z]
  exact reflectionPotential_drop G m k x y q q' (by omega) hv.le
    (by omega) he hweight hsupp habs hunweighted

end SigmaModel
