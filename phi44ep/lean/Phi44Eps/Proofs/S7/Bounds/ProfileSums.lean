module

public import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.KernelMoments

/-!
# Moments of sums of independent displacements

Paper `paper/phi44eps.tex`, lines 2181–2193. `siteMoment p k = ∑ₓ p(x)|x|^k`, in `[0,∞]`. The moments of `p * K_R` and of `p * K_R * p` for a law `p`.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.Present

/-- `∑ₓ p(x)|x|^k`, in lattice units. -/
@[expose] noncomputable def siteMoment (p : Site → ℝ) (k : ℕ) : ℝ≥0∞ := ∑' x : Site, ENNReal.ofReal (p x) * ENNReal.ofReal (siteNorm x ^ k)

theorem siteNorm_nonneg (x : Site) : 0 ≤ siteNorm x := norm_nonneg _

theorem siteToSpace_add (x y : Site) : siteToSpace (x + y) = siteToSpace x + siteToSpace y := by
  ext i; simp [siteToSpace]

theorem siteToSpace_sub (x y : Site) : siteToSpace (x - y) = siteToSpace x - siteToSpace y := by
  ext i; simp [siteToSpace]

theorem siteNorm_add (x y : Site) : siteNorm (x + y) ≤ siteNorm x + siteNorm y := by
  rw [siteNorm, siteToSpace_add]; exact norm_add_le _ _

theorem siteNorm_neg (x : Site) : siteNorm (-x) = siteNorm x := by
  have h : siteToSpace (-x) = -siteToSpace x := by ext i; simp [siteToSpace]
  rw [siteNorm, h, norm_neg, siteNorm]

theorem siteMoment_zero {p : Site → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : HasSum p 1) : siteMoment p 0 = 1 := by
  simp only [siteMoment, pow_zero, ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp h1.summable, h1.tsum_eq, ENNReal.ofReal_one]

/-- Young's inequality for the norms of sites, in `[0,∞]`. -/
theorem ofReal_young {k : ℕ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ k ≤ A * s ^ k + C * t ^ k) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ a + b) :
    ENNReal.ofReal (c ^ k) ≤ ENNReal.ofReal A * ENNReal.ofReal (a ^ k) + ENNReal.ofReal C * ENNReal.ofReal (b ^ k) := by
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hc0 hc k).trans (h a b ha hb))

private theorem tsum_two {A B : Site → ℝ≥0∞} (hB : ∑' x, B x = 1) (hA : ∑' x, A x = 1) (F G : Site → ℝ≥0∞) :
    ∑' x, ∑' y, A x * B y * (F x + G y) = ∑' x, A x * F x + ∑' y, B y * G y := by
  have h (x : Site) : ∑' y, A x * B y * (F x + G y) = A x * F x + A x * ∑' y, B y * G y := by
    simp only [mul_add, ENNReal.tsum_add]
    congr 1
    · rw [← mul_one (A x * F x), ← hB, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by ring
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by ring
  simp only [h, ENNReal.tsum_add, ENNReal.tsum_mul_right, hA, one_mul]

section

variable {p q : Site → ℝ}

/-- The moment of a sum, with a constant close to one for the first term. -/
theorem siteMoment_conv_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : HasSum p 1) (hq1 : HasSum q 1) {k : ℕ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ k ≤ A * s ^ k + C * t ^ k) :
    siteMoment (siteConv p q) k ≤ ENNReal.ofReal A * siteMoment p k + ENNReal.ofReal C * siteMoment q k := by
  have hP : ∑' x, ENNReal.ofReal (p x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hp hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one]
  have hQ : ∑' x, ENNReal.ofReal (q x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one]
  calc _ ≤ ∑' x, (∑' y, ENNReal.ofReal (p y) * ENNReal.ofReal (q (x - y))) * ENNReal.ofReal (siteNorm x ^ k) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul' (ofReal_siteConv_le hp hq x) le_rfl
    _ = ∑' y, ∑' z, ENNReal.ofReal (p y) * ENNReal.ofReal (q z) * ENNReal.ofReal (siteNorm (y + z) ^ k) :=
        tsum_conv (fun y => ENNReal.ofReal (p y)) (fun y => ENNReal.ofReal (q y)) fun x => ENNReal.ofReal (siteNorm x ^ k)
    _ ≤ ∑' y, ∑' z, ENNReal.ofReal (p y) * ENNReal.ofReal (q z) * (ENNReal.ofReal A * ENNReal.ofReal (siteNorm y ^ k) + ENNReal.ofReal C * ENNReal.ofReal (siteNorm z ^ k)) :=
        ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun z =>
          mul_le_mul' le_rfl (ofReal_young hA hC h (siteNorm_nonneg _) (siteNorm_nonneg _) (siteNorm_nonneg _) (siteNorm_add y z))
    _ = _ := by
        rw [tsum_two hQ hP]
        simp only [mul_left_comm _ (ENNReal.ofReal A), mul_left_comm _ (ENNReal.ofReal C), ENNReal.tsum_mul_left, siteMoment]

theorem hasSum_siteConv (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : HasSum p 1) (hq1 : HasSum q 1) : HasSum (siteConv p q) 1 := by
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun t => (t.2, t.1 - t.2)
      invFun := fun t => (t.1 + t.2, t.1)
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  have h := hp1.mul hq1 (hp1.summable.mul_of_nonneg hq1.summable hp hq)
  rw [one_mul] at h
  have h1 : HasSum (fun t : Site × Site => p t.2 * q (t.1 - t.2)) 1 := e.hasSum_iff.2 h
  exact h1.prod_fiberwise fun x => (h1.summable.prod_factor x).hasSum

theorem siteConv_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : Site) : 0 ≤ siteConv p q x := tsum_nonneg fun _ => mul_nonneg (hp _) (hq _)

/-- The moment of the sum of two independent vectors with the law `p`. -/
private noncomputable def doubleMoment (p : Site → ℝ) (k : ℕ) : ℝ≥0∞ := ∑' x, ∑' y, ENNReal.ofReal (p x) * ENNReal.ofReal (p y) * ENNReal.ofReal (siteNorm (x + y) ^ k)

/-- For a symmetric law the second moment of the sum of two vectors is twice the second moment. -/
private theorem doubleMoment_two (hp : ∀ x, 0 ≤ p x) (hp1 : HasSum p 1) (hs : ∀ x, p (-x) = p x) : doubleMoment p 2 = 2 * siteMoment p 2 := by
  have hP : ∑' x, ENNReal.ofReal (p x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hp hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one]
  have h1 : doubleMoment p 2 = ∑' x, ∑' y, ENNReal.ofReal (p x) * ENNReal.ofReal (p y) * ENNReal.ofReal (siteNorm (x - y) ^ 2) := by
    refine tsum_congr fun x => ?_
    rw [← (Equiv.neg Site).tsum_eq]
    exact tsum_congr fun y => by simp only [Equiv.neg_apply, hs, sub_eq_add_neg]
  have h2 : doubleMoment p 2 + doubleMoment p 2 = 2 * siteMoment p 2 + 2 * siteMoment p 2 := by
    nth_rewrite 2 [h1]
    simp only [doubleMoment, ← ENNReal.tsum_add, ← mul_add]
    rw [mul_add, show 2 * siteMoment p 2 + 2 * siteMoment p 2 = ∑' x, ENNReal.ofReal (p x) * (2 * ENNReal.ofReal (siteNorm x ^ 2)) + ∑' x, ENNReal.ofReal (p x) * (2 * ENNReal.ofReal (siteNorm x ^ 2)) by
      simp only [mul_left_comm _ (2 : ℝ≥0∞), ENNReal.tsum_mul_left, siteMoment], ← tsum_two hP hP]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    congr 1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have h := parallelogram_law_with_norm ℝ (siteToSpace x) (siteToSpace y)
    simp only [siteNorm, siteToSpace_add, siteToSpace_sub]
    linarith
  rw [← two_mul, ← two_mul (2 * siteMoment p 2)] at h2
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2

private theorem doubleMoment_le (hp : ∀ x, 0 ≤ p x) (hp1 : HasSum p 1) (k : ℕ) :
    doubleMoment p (k + 2) ≤ 2 * siteMoment p (k + 2) + 2 * ENNReal.ofReal (3 ^ (k + 2)) * (siteMoment p (k + 1) * siteMoment p 1) := by
  have hP : ∑' x, ENNReal.ofReal (p x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hp hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one]
  let P (x : Site) := ENNReal.ofReal (p x)
  let N (j : ℕ) (x : Site) := ENNReal.ofReal (siteNorm x ^ j)
  have h (x y : Site) : P x * P y * ENNReal.ofReal (siteNorm (x + y) ^ (k + 2)) ≤
      P x * P y * (N (k + 2) x + N (k + 2) y) + (ENNReal.ofReal (3 ^ (k + 2)) * (P x * N (k + 1) x * (P y * N 1 y)) + ENNReal.ofReal (3 ^ (k + 2)) * (P x * N 1 x * (P y * N (k + 1) y))) := by
    have hx := siteNorm_nonneg x
    have hy := siteNorm_nonneg y
    have h1 := (pow_le_pow_left₀ (siteNorm_nonneg _) (siteNorm_add x y) (k + 2)).trans (add_pow_le_mixed k hx hy)
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx] at h2
    refine (mul_le_mul' le_rfl h2).trans_eq ?_
    simp only [P, N, pow_one]
    ring
  refine (ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => h x y).trans_eq ?_
  simp only [ENNReal.tsum_add]
  rw [tsum_two hP hP]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change siteMoment p (k + 2) + siteMoment p (k + 2) + (ENNReal.ofReal (3 ^ (k + 2)) * (siteMoment p (k + 1) * siteMoment p 1) + ENNReal.ofReal (3 ^ (k + 2)) * (siteMoment p 1 * siteMoment p (k + 1))) = _
  ring

private theorem tsum_triple_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : HasSum p 1) (hq1 : HasSum q 1) {k : ℕ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ k ≤ A * s ^ k + C * t ^ k) :
    siteMoment (siteConv (siteConv p q) p) k ≤ ENNReal.ofReal A * doubleMoment p k + ENNReal.ofReal C * siteMoment q k := by
  have hP : ∑' x, ENNReal.ofReal (p x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hp hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one]
  have hQ : ∑' x, ENNReal.ofReal (q x) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one]
  let P (x : Site) := ENNReal.ofReal (p x)
  let Q (x : Site) := ENNReal.ofReal (q x)
  let N (x : Site) := ENNReal.ofReal (siteNorm x ^ k)
  have h1 : siteMoment (siteConv (siteConv p q) p) k ≤ ∑' z, P z * ∑' a, ∑' v, P a * Q v * N (a + v + z) := by
    calc _ ≤ ∑' x, (∑' y, ENNReal.ofReal (siteConv p q y) * P (x - y)) * N x :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul' (ofReal_siteConv_le (siteConv_nonneg hp hq) hp x) le_rfl
      _ = ∑' y, ∑' z, ENNReal.ofReal (siteConv p q y) * P z * N (y + z) := tsum_conv (fun y => ENNReal.ofReal (siteConv p q y)) P N
      _ = ∑' z, P z * ∑' y, ENNReal.ofReal (siteConv p q y) * N (y + z) := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun z => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => by ring
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl ?_
          refine (ENNReal.tsum_le_tsum fun y => mul_le_mul' (ofReal_siteConv_le hp hq y) le_rfl).trans_eq ?_
          exact tsum_conv P Q fun y => N (y + z)
  have h2 (z a v : Site) : N (a + v + z) ≤ ENNReal.ofReal A * N (z + a) + ENNReal.ofReal C * N v := by
    refine ofReal_young hA hC h (siteNorm_nonneg _) (siteNorm_nonneg _) (siteNorm_nonneg _) ?_
    rw [show a + v + z = z + a + v by abel]
    exact siteNorm_add _ _
  refine h1.trans ?_
  calc _ ≤ ∑' z, P z * ∑' a, ∑' v, P a * Q v * (ENNReal.ofReal A * N (z + a) + ENNReal.ofReal C * N v) :=
        ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun v => mul_le_mul' le_rfl (h2 z a v))
    _ = ∑' z, P z * (ENNReal.ofReal A * ∑' a, P a * N (z + a) + ENNReal.ofReal C * siteMoment q k) := by
        refine tsum_congr fun z => ?_
        congr 1
        refine (tsum_two hQ hP (fun a => ENNReal.ofReal A * N (z + a)) fun v => ENNReal.ofReal C * N v).trans ?_
        simp only [mul_left_comm _ (ENNReal.ofReal A), mul_left_comm _ (ENNReal.ofReal C), ENNReal.tsum_mul_left]
        rfl
    _ = _ := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
        rw [show ∑' z, P z = 1 from hP, one_mul]
        congr 1
        rw [doubleMoment, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [mul_left_comm, ← ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun a => (mul_assoc _ _ _).symm

/-- The second moment of `p * q * p`. -/
theorem triple_two_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hs : ∀ x, p (-x) = p x) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ 2 ≤ A * s ^ 2 + C * t ^ 2) :
    siteMoment (siteConv (siteConv p q) p) 2 ≤ ENNReal.ofReal A * (2 * siteMoment p 2) + ENNReal.ofReal C * siteMoment q 2 :=
  (tsum_triple_le hp hq hp1 hq1 hA hC h).trans_eq (by rw [doubleMoment_two hp hp1 hs])

/-- The higher moments of `p * q * p`. -/
theorem triple_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : HasSum p 1) (hq1 : HasSum q 1) (k : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ (k + 2) ≤ A * s ^ (k + 2) + C * t ^ (k + 2)) :
    siteMoment (siteConv (siteConv p q) p) (k + 2) ≤
      ENNReal.ofReal A * (2 * siteMoment p (k + 2) + 2 * ENNReal.ofReal (3 ^ (k + 2)) * (siteMoment p (k + 1) * siteMoment p 1)) + ENNReal.ofReal C * siteMoment q (k + 2) :=
  (tsum_triple_le hp hq hp1 hq1 hA hC h).trans (add_le_add (mul_le_mul' le_rfl (doubleMoment_le hp hp1 k)) le_rfl)

end

end Phi44Eps.Proofs.Present
