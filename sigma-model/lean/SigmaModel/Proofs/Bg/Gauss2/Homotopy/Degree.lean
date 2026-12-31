module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.ProductAngle
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.WeightedPolynomial
public import Mathlib.Data.Finsupp.Multiset

/-!
# GaussianHomotopyDegree

The degree drop and dimension-independent weighted coefficient estimate at
L4026 and L4032–4042. The estimate uses a labelled-factor argument,
with Gaussian integration by parts contracting one pair
at a time.
-/

public section

open MeasureTheory Finset Matrix MvPolynomial
open Set (Ioc)
open scoped Matrix

namespace SigmaModel.Bg
namespace Homotopy

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq α]

private noncomputable def meanPolynomial (B : Matrix ι κ ℝ) (i : ι) :
    MvPolynomial (ι ⊕ κ) ℝ := ∑ k, C (B i k) * X (.inr k)

omit [Fintype ι] [DecidableEq ι] in
private theorem meanPolynomial_eval (B : Matrix ι κ ℝ) (i : ι) (z : ι → ℝ) (w : κ → ℝ) :
    (meanPolynomial B i).eval (Sum.elim z w) = (B *ᵥ w) i := by
  simp [meanPolynomial, mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
private theorem meanPolynomial_degree (B : Matrix ι κ ℝ) (i : ι) :
    (meanPolynomial B i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_C_mul_le _ _).trans (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem meanPolynomial_mul_bound (B : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (K : ℝ) (hW : ∀ a : ι ⊕ κ, 0 ≤ Sum.elim u v a)
    (hB : ∀ i, ∑ k, |B i k| * v k ≤ K * u i) (i : ι) (q : MvPolynomial (ι ⊕ κ) ℝ) :
    coefficientSum (Sum.elim u v) (meanPolynomial B i * q) ≤
      K * u i * coefficientSum (Sum.elim u v) q := by
  unfold meanPolynomial
  rw [sum_mul]
  refine (coefficientSum_sum_le hW _ _).trans ?_
  simp_rw [mul_assoc, mul_comm (X _) q, coefficientSum_C_mul, coefficientSum_mul_X, Sum.elim_inr,
    ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hB i) (coefficientSum_nonneg hW q)

omit [DecidableEq ι] in
private theorem covariance_entry_bound {P : Matrix ι ι ℝ} {u : ι → ℝ} {K : ℝ}
    (hu : ∀ i, 1 ≤ u i) (hP : ∀ j, ∑ i, u i * |P i j| ≤ K * u j) (i j : ι) :
    |P i j| ≤ K * u i * u j := by
  have h1 : |P i j| ≤ u i * |P i j| := le_mul_of_one_le_left (abs_nonneg _) (hu i)
  have h2 : u i * |P i j| ≤ ∑ l, u l * |P l j| :=
    single_le_sum (f := fun l => u l * |P l j|)
      (fun l _ => mul_nonneg (zero_le_one.trans (hu l)) (abs_nonneg _)) (mem_univ i)
  have h3 := (h1.trans h2).trans (hP j)
  calc
    _ ≤ (K * u j) * u i := h3.trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans h3) (hu i))
    _ = _ := by ring

omit [DecidableEq ι] [Fintype κ] in
private theorem covariance_weight_sum {P : Matrix ι ι ℝ} {u : ι → ℝ} {v : κ → ℝ} {K : ℝ}
    (hP : ∀ j, ∑ i, u i * |P i j| ≤ K * u j) (hK : 0 ≤ K) (hv : ∀ j, 0 ≤ v j)
    (b : ι ⊕ κ) :
    ∑ i, u i * |Sum.elim (P i) (fun _ => 0) b| ≤ K * Sum.elim u v b := by
  cases b with
  | inl j => exact hP j
  | inr k => simpa using mul_nonneg hK (hv k)

private theorem polynomialMoment_witness (P : Matrix ι ι ℝ) (hP : P.PosDef) (B : Matrix ι κ ℝ)
    (a : α → ι ⊕ κ) (s : Finset α) {h : ℝ → ℝ} (hh : Continuous h)
    (q : α → MvPolynomial (ι ⊕ κ) ℝ)
    (hq : ∀ l ∈ s, ∀ z w, productMean P B a (s.erase l) (fun θ => h θ * Real.sin θ) z w =
      (q l).eval (Sum.elim z w)) (i : ι) (z : ι → ℝ) (w : κ → ℝ) :
    productMoment P B a s h i z w =
      (∑ l ∈ s, C (Sum.elim (P i) (fun _ => 0) (a l)) * q l).eval (Sum.elim z w) := by
  rw [productMoment_eq P hP B a s hh]
  simp only [map_sum, map_mul, eval_C]
  exact sum_congr rfl fun l hl => by rw [hq l hl]

private theorem norm_one_sub_cos (θ : ℝ) : ‖1 - Real.cos θ‖ ≤ 2 := by
  have h := norm_sub_le (1 : ℝ) (Real.cos θ)
  simp only [norm_one, Real.norm_eq_abs] at h
  exact h.trans (by linarith [Real.abs_cos_le_one θ])

private theorem bound_angle_weight {h g : ℝ → ℝ} {H G : ℝ}
    (hh : ∀ θ, ‖h θ‖ ≤ H) (hg : ∀ θ, ‖g θ‖ ≤ G) (θ : ℝ) :
    ‖h θ * g θ‖ ≤ H * G := by
  rw [norm_mul]
  exact mul_le_mul (hh θ) (hg θ) (norm_nonneg _) ((norm_nonneg _).trans (hh θ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem labelWeight_split (u : ι → ℝ) (v : κ → ℝ) (a : α → ι ⊕ κ)
    {s : Finset α} {l : α} (hl : l ∈ s) :
    (∏ b ∈ s, Sum.elim u v (a b)) =
      Sum.elim u v (a l) * ∏ b ∈ s.erase l, Sum.elim u v (a b) :=
  (mul_prod_erase _ _ hl).symm


private noncomputable def labelWeight (u : ι → ℝ) (v : κ → ℝ) (a : α → ι ⊕ κ)
    (s : Finset α) : ℝ := ∏ l ∈ s, Sum.elim u v (a l)

private noncomputable def meanBound (R : ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  (Real.pi / 2) * R ^ n * H

private theorem meanBound_nonneg {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (n : ℕ) :
    0 ≤ meanBound R n H := by unfold meanBound; positivity

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq α] in
private theorem labelWeight_nonneg {u : ι → ℝ} {v : κ → ℝ} (hW : ∀ b, 0 ≤ Sum.elim u v b)
    (a : α → ι ⊕ κ) (s : Finset α) : 0 ≤ labelWeight u v a s :=
  prod_nonneg fun l _ => hW (a l)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem momentPolynomial_bound (P : Matrix ι ι ℝ) (u : ι → ℝ) (v : κ → ℝ)
    {K R H : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hW : ∀ b, 0 ≤ Sum.elim u v b) (a : α → ι ⊕ κ) (s : Finset α)
    (q : α → MvPolynomial (ι ⊕ κ) ℝ)
    (hq : ∀ l ∈ s, coefficientSum (Sum.elim u v) (q l) ≤
      meanBound R (s.erase l).card H * labelWeight u v a (s.erase l))
    (i : ι) (hu : 0 ≤ u i)
    (hP : ∀ b : ι ⊕ κ, |Sum.elim (P i) (fun _ => 0) b| ≤ K * u i * Sum.elim u v b) :
    coefficientSum (Sum.elim u v) (∑ l ∈ s, C (Sum.elim (P i) (fun _ => 0) (a l)) * q l) ≤
      (s.card : ℝ) * (K * u i * (meanBound R s.card H * labelWeight u v a s)) := by
  refine (coefficientSum_sum_le hW _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => ?_
  rw [coefficientSum_C_mul]
  have hbound : meanBound R (s.erase l).card H ≤ meanBound R s.card H := by
    unfold meanBound
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Finset.card_le_card (erase_subset _ _)))
        (by positivity)) hH
  calc
    _ ≤ (K * u i * Sum.elim u v (a l)) *
          (meanBound R s.card H * labelWeight u v a (s.erase l)) :=
      mul_le_mul (hP _) ((hq l hl).trans
        (mul_le_mul_of_nonneg_right hbound (labelWeight_nonneg hW a _)))
        (coefficientSum_nonneg hW _) (mul_nonneg (mul_nonneg hK hu) (hW _))
    _ = _ := by
      rw [show labelWeight u v a s =
        Sum.elim u v (a l) * labelWeight u v a (s.erase l) from labelWeight_split u v a hl]
      ring

private theorem meanBound_step (D : ℕ) {K : ℝ} (hK : 1 ≤ K)
    {n : ℕ} (hn : n ≤ D) {H : ℝ} (hH : 0 ≤ H) {W u : ℝ} (hW : 0 ≤ W) (hu : 0 ≤ u) :
    let R := 1 + 2 * K + (D : ℝ) * K
    u * (meanBound R n H * W) + K * u * (meanBound R n (H * 2) * W) +
      (n : ℝ) * (K * u * (meanBound R n H * W)) ≤
      meanBound R (n + 1) H * (u * W) := by
  dsimp only
  let R := 1 + 2 * K + (D : ℝ) * K
  change _ ≤ meanBound R (n + 1) H * (u * W)
  have hR : 0 ≤ R := by dsimp [R]; positivity [zero_le_one.trans hK]
  calc
    _ = (1 + 2 * K + (n : ℝ) * K) * (meanBound R n H * (u * W)) := by
      unfold meanBound
      ring
    _ ≤ R * (meanBound R n H * (u * W)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (meanBound_nonneg hR hH _) (mul_nonneg hu hW))
      dsimp [R]
      have hcast : (n : ℝ) ≤ D := by exact_mod_cast hn
      gcongr
    _ = _ := by unfold meanBound; rw [pow_succ]; ring

private theorem meanBound_single_step (D : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (n : ℕ) {H : ℝ} (hH : 0 ≤ H) {W u : ℝ} (hW : 0 ≤ W) (hu : 0 ≤ u) :
    let R := 1 + 2 * K + (D : ℝ) * K
    u * (meanBound R n H * W) ≤ meanBound R (n + 1) H * (u * W) := by
  let R := 1 + 2 * K + (D : ℝ) * K
  have hR : 1 ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (zero_le_one.trans hK)]
  have h := mul_le_mul_of_nonneg_right hR
    (mul_nonneg (meanBound_nonneg (zero_le_one.trans hR) hH n) (mul_nonneg hu hW))
  change u * (meanBound R n H * W) ≤ meanBound R (n + 1) H * (u * W)
  simpa only [one_mul, meanBound, pow_succ, mul_left_comm, mul_comm, mul_assoc] using h

private theorem productMean_polynomial (D : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (B : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 1 ≤ u i) (hv : ∀ j, 1 ≤ v j)
    (hcol : ∀ j, ∑ i, u i * |P i j| ≤ K * u j) (hrow : ∀ i, ∑ k, |B i k| * v k ≤ K * u i)
    (a : α → ι ⊕ κ) (s : Finset α) (hs : s.card ≤ D)
    {h : ℝ → ℝ} (hh : Continuous h) {H : ℝ} (hb : ∀ θ, ‖h θ‖ ≤ H) :
    let R := 1 + 2 * K + (D : ℝ) * K
    ∃ q : MvPolynomial (ι ⊕ κ) ℝ,
      q.totalDegree ≤ s.card ∧
      (∀ z w, productMean P B a s h z w = q.eval (Sum.elim z w)) ∧
      coefficientSum (Sum.elim u v) q ≤ meanBound R s.card H * labelWeight u v a s := by
  classical
  let R := 1 + 2 * K + (D : ℝ) * K
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hK0]
  have hW : ∀ b, 0 ≤ Sum.elim u v b :=
    Sum.rec (fun i => zero_le_one.trans (hu i)) (fun k => zero_le_one.trans (hv k))
  induction s using Finset.strongInductionOn generalizing h H with
  | _ s ih =>
    have hH : 0 ≤ H := (norm_nonneg _).trans (hb 0)
    by_cases hse : s = ∅
    · subst s
      let J := ∫ θ in Ioc 0 (Real.pi / 2), h θ
      refine ⟨C J, by simp, fun z w => by rw [productMean_empty, eval_C], ?_⟩
      rw [coefficientSum_C, Finset.card_empty, meanBound]
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (μ := volume) (s := Ioc 0 (Real.pi / 2))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun θ _ => hb θ)
      have hπ : 0 ≤ Real.pi / 2 := by positivity
      simpa [J, labelWeight, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hπ,
        Real.norm_eq_abs, mul_comm] using hnorm
    obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.mpr hse
    let t := s.erase l
    have ht : t ⊂ s := erase_ssubset hl
    have htD : t.card ≤ D := (Finset.card_le_card ht.le).trans hs
    have hcard : s.card = t.card + 1 := by
      have hpos := card_pos.mpr ⟨l, hl⟩
      rw [show t.card = s.card - 1 from card_erase_of_mem hl]
      omega
    have hsplit : labelWeight u v a s = Sum.elim u v (a l) * labelWeight u v a t :=
      labelWeight_split u v a hl
    cases ha : a l with
    | inr k =>
      obtain ⟨q, hd, he, hn⟩ := ih t ht htD hh hb
      refine ⟨q * X (.inr k), ?_, fun z w => ?_, ?_⟩
      · exact (totalDegree_mul _ _).trans (by simpa [hcard] using hd)
      · rw [productMean_erase_inr P B hl ha, he, map_mul, eval_X, Sum.elim_inr, mul_comm]
      · rw [coefficientSum_mul_X, hsplit, ha, Sum.elim_inr, hcard]
        exact (mul_le_mul_of_nonneg_left hn (hW (.inr k))).trans
          (meanBound_single_step D hK t.card hH (labelWeight_nonneg hW a t) (hW (.inr k)))
    | inl i =>
      have hcos (θ : ℝ) : ‖Real.cos θ‖ ≤ 1 := Real.abs_cos_le_one θ
      have hsin (θ : ℝ) : ‖Real.sin θ‖ ≤ 1 := Real.abs_sin_le_one θ
      obtain ⟨qz, hdz, hez, hnz⟩ := ih t ht htD (h := fun θ => h θ * Real.cos θ)
        (hh.mul Real.continuous_cos)
        (fun θ => by simpa only [mul_one] using bound_angle_weight hb hcos θ)
      obtain ⟨qm, hdm, hem, hnm⟩ := ih t ht htD (h := fun θ => h θ * (1 - Real.cos θ))
        (hh.mul (continuous_const.sub Real.continuous_cos)) (bound_angle_weight hb norm_one_sub_cos)
      have hss (θ : ℝ) : ‖h θ * Real.sin θ * Real.sin θ‖ ≤ H := by
        simpa only [mul_one] using bound_angle_weight
          (fun θ => by simpa only [mul_one] using bound_angle_weight hb hsin θ) hsin θ
      have hi (b : α) (hbt : b ∈ t) := ih (t.erase b) ((erase_ssubset hbt).trans ht)
        ((Finset.card_le_card (erase_subset _ _)).trans htD)
        ((hh.mul Real.continuous_sin).mul Real.continuous_sin) hss
      have hex : ∀ b : t, ∃ q : MvPolynomial (ι ⊕ κ) ℝ,
          q.totalDegree ≤ (t.erase b).card ∧
          (∀ z w, productMean P B a (t.erase b) (fun θ => h θ * Real.sin θ * Real.sin θ)
            z w = q.eval (Sum.elim z w)) ∧
          coefficientSum (Sum.elim u v) q ≤
            meanBound R (t.erase b).card H * labelWeight u v a (t.erase b) :=
        fun b => hi b b.property
      choose q hdq heq hnq using hex
      let Q (b : α) := if hb : b ∈ t then q ⟨b, hb⟩ else 0
      let T := ∑ b ∈ t, C (Sum.elim (P i) (fun _ => 0) (a b)) * Q b
      have hT : T.totalDegree ≤ t.card := totalDegree_finsetSum_le fun b hb =>
        (totalDegree_C_mul_le _ _).trans ((by simpa [Q, hb] using hdq ⟨b, hb⟩ :
          (Q b).totalDegree ≤ (t.erase b).card).trans (Finset.card_le_card (erase_subset _ _)))
      have hTe (z : ι → ℝ) (w : κ → ℝ) :
          productMoment P B a t (fun θ => h θ * Real.sin θ) i z w = T.eval (Sum.elim z w) :=
        polynomialMoment_witness P hP B a t (hh.mul Real.continuous_sin) Q
          (fun b hb z w => by simpa [Q, hb] using heq ⟨b, hb⟩ z w) i z w
      have hTn : coefficientSum (Sum.elim u v) T ≤
          (t.card : ℝ) * (K * u i * (meanBound R t.card H * labelWeight u v a t)) :=
        momentPolynomial_bound P u v hK0 hR hH hW a t Q
          (fun b hb => by simpa [Q, hb] using hnq ⟨b, hb⟩) i (hW (.inl i)) (by
            intro b
            cases b with
            | inl j => exact covariance_entry_bound hu hcol i j
            | inr k => simpa using mul_nonneg (mul_nonneg hK0 (hW (.inl i))) (hW (.inr k)))
      refine ⟨qz * X (.inl i) + meanPolynomial B i * qm + T, ?_, fun z w => ?_, ?_⟩
      · rw [hcard]
        refine (totalDegree_add _ _).trans (max_le ?_ (hT.trans (Nat.le_succ _)))
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_mul _ _).trans (by simpa using hdz)
        · exact (totalDegree_mul _ _).trans
            (by simpa [add_comm] using Nat.add_le_add (meanPolynomial_degree B i) hdm)
      · rw [productMean_erase_inl P B hl ha hh]
        change z i * productMean P B a t _ z w + (B *ᵥ w) i * productMean P B a t _ z w +
          productMoment P B a t _ i z w = _
        rw [hez z w, hem z w, hTe z w, map_add, map_add, map_mul, map_mul,
          eval_X, Sum.elim_inl, meanPolynomial_eval, mul_comm (z i)]
      · refine (coefficientSum_add_le hW _ _).trans ?_
        refine (add_le_add (coefficientSum_add_le hW _ _) le_rfl).trans ?_
        rw [coefficientSum_mul_X, hsplit, ha, Sum.elim_inl, hcard]
        refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hnz (hW (.inl i))) ?_) hTn).trans
          (meanBound_step D hK htD hH (labelWeight_nonneg hW a t) (hW (.inl i)))
        exact (meanPolynomial_mul_bound B u v K hW hrow i qm).trans
          (mul_le_mul_of_nonneg_left hnm (mul_nonneg hK0 (hW (.inl i))))

private theorem productMoment_polynomial (D : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (B : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 1 ≤ u i) (hv : ∀ j, 1 ≤ v j)
    (hcol : ∀ j, ∑ i, u i * |P i j| ≤ K * u j) (hrow : ∀ i, ∑ k, |B i k| * v k ≤ K * u i)
    (a : α → ι ⊕ κ) (s : Finset α) (hs : s.card ≤ D) :
    let R := 1 + 2 * K + (D : ℝ) * K
    ∃ q : ι → MvPolynomial (ι ⊕ κ) ℝ,
      (∀ i, (q i).totalDegree ≤ s.card - 1 ∧ (s = ∅ → q i = 0)) ∧
      (∀ i z w, productMoment P B a s (fun _ => 1) i z w = (q i).eval (Sum.elim z w)) ∧
      ∑ i, u i * coefficientSum (Sum.elim u v) (q i) ≤
        ((D : ℝ) + 1) * K * meanBound R D 1 * labelWeight u v a s := by
  classical
  let R := 1 + 2 * K + (D : ℝ) * K
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hK0]
  have hW : ∀ b, 0 ≤ Sum.elim u v b :=
    Sum.rec (fun i => zero_le_one.trans (hu i)) (fun k => zero_le_one.trans (hv k))
  have hex (l : s) := productMean_polynomial D hK P hP B u v hu hv hcol hrow a
    (s.erase l) ((Finset.card_le_card (erase_subset _ _)).trans hs) Real.continuous_sin
    (fun θ => (Real.abs_sin_le_one θ : ‖Real.sin θ‖ ≤ 1))
  choose p hp he hn using hex
  let Q (l : α) := if hl : l ∈ s then p ⟨l, hl⟩ else 0
  let q (i : ι) := ∑ l ∈ s, C (Sum.elim (P i) (fun _ => 0) (a l)) * Q l
  refine ⟨q, fun i => ⟨?_, fun h => by simp [q, h]⟩, fun i z w => ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun l hl => (totalDegree_C_mul_le _ _).trans ?_
    simpa [Q, hl, card_erase_of_mem hl] using hp ⟨l, hl⟩
  · apply polynomialMoment_witness P hP B a s continuous_const Q ?_ i z w
    intro l hl z w
    simpa [one_mul, Q, hl] using he ⟨l, hl⟩ z w
  · have hcoef (l : α) (hl : l ∈ s) : coefficientSum (Sum.elim u v) (Q l) ≤
        meanBound R D 1 * labelWeight u v a (s.erase l) := by
      refine (show coefficientSum (Sum.elim u v) (Q l) ≤
        meanBound R (s.erase l).card 1 * labelWeight u v a (s.erase l) from by
          simpa [Q, hl] using hn ⟨l, hl⟩).trans ?_
      unfold meanBound
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hR ((Finset.card_le_card (erase_subset _ _)).trans hs))
            (by positivity)) zero_le_one) (labelWeight_nonneg hW a _)
    calc
      _ ≤ ∑ i, u i * ∑ l ∈ s, |Sum.elim (P i) (fun _ => 0) (a l)| *
          coefficientSum (Sum.elim u v) (Q l) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hW (.inl i))
        refine (coefficientSum_sum_le hW s
          (fun l => C (Sum.elim (P i) (fun _ => 0) (a l)) * Q l)).trans_eq ?_
        exact sum_congr rfl fun l _ => coefficientSum_C_mul _ _ _
      _ = ∑ l ∈ s, (∑ i, u i * |Sum.elim (P i) (fun _ => 0) (a l)|) *
          coefficientSum (Sum.elim u v) (Q l) := by
        simp_rw [mul_sum, ← mul_assoc, sum_mul]
        exact sum_comm
      _ ≤ ∑ _l ∈ s, K * meanBound R D 1 * labelWeight u v a s := by
        refine sum_le_sum fun l hl => ?_
        refine (mul_le_mul (covariance_weight_sum (v := v) hcol hK0 (fun k => hW (.inr k)) (a l))
          (hcoef l hl) (coefficientSum_nonneg hW _) (mul_nonneg hK0 (hW _))).trans_eq ?_
        rw [show labelWeight u v a s =
          Sum.elim u v (a l) * labelWeight u v a (s.erase l) from labelWeight_split u v a hl]
        ring
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← mul_assoc, ← mul_assoc]
        have hc : (s.card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hs.trans (Nat.le_succ D)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hK0)
            (meanBound_nonneg (zero_le_one.trans hR) zero_le_one D))
          (labelWeight_nonneg hW a s)

private theorem weight_labels_of_exponent {β : Type*} (e : β →₀ ℕ) (w : β → ℝ) :
    let l := e.toMultiset.toList
    (∏ i : Fin l.length, w (l.get i)) = coefficientWeight w e := by
  let l := e.toMultiset.toList
  change (∏ i : Fin l.length, w (l.get i)) = _
  rw [← List.prod_ofFn]
  change (List.ofFn (w ∘ l.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (h := fun a n => a ^ n) (by simp) (by simp [pow_add])]
  rfl

private theorem monomial_polynomial (D : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (B : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 1 ≤ u i) (hv : ∀ j, 1 ≤ v j)
    (hcol : ∀ j, ∑ i, u i * |P i j| ≤ K * u j) (hrow : ∀ i, ∑ k, |B i k| * v k ≤ K * u i)
    (e : (ι ⊕ κ) →₀ ℕ) (he : e.sum (fun _ n => n) ≤ D) :
    let R := 1 + 2 * K + (D : ℝ) * K
    let A := ((D : ℝ) + 1) * K * meanBound R D 1
    ∃ q : ι → MvPolynomial (ι ⊕ κ) ℝ,
      (∀ i, (q i).totalDegree ≤ e.sum (fun _ n => n) - 1 ∧
        (e.sum (fun _ n => n) = 0 → q i = 0)) ∧
      (∀ i z w, gaussianG0 P (B *ᵥ w) (fun x => coefficientWeight (Sum.elim x w) e) z i =
        (q i).eval (Sum.elim z w)) ∧
      ∑ i, u i * coefficientSum (Sum.elim u v) (q i) ≤ A * coefficientWeight (Sum.elim u v) e := by
  classical
  let l := e.toMultiset.toList
  let a : Fin l.length → ι ⊕ κ := l.get
  have hcard : (univ : Finset (Fin l.length)).card = e.sum (fun _ n => n) := by
    simp [l, Function.id_def]
  obtain ⟨q, hd, hg, hb⟩ :=
    productMoment_polynomial D hK P hP B u v hu hv hcol hrow a univ (hcard.trans_le he)
  refine ⟨q, fun i => ⟨hcard ▸ (hd i).1, fun h => (hd i).2 (card_eq_zero.mp (hcard.trans h))⟩,
    fun i z w => ?_, ?_⟩
  · have hp : labelledProduct a univ w = fun x => coefficientWeight (Sum.elim x w) e :=
      funext fun x => weight_labels_of_exponent e (Sum.elim x w)
    rw [← hp, ← hg]
    simp [productMoment, angleMoment, gaussianG0]
  · have hW : labelWeight u v a univ = coefficientWeight (Sum.elim u v) e :=
      weight_labels_of_exponent e (Sum.elim u v)
    simpa only [hW] using hb

omit [DecidableEq ι] [Fintype κ] in
private theorem jets_coordinate_monomial (e : (ι ⊕ κ) →₀ ℕ) (w : κ → ℝ) :
    HasPolynomialJets (fun x => coefficientWeight (Sum.elim x w) e) := by
  let l := e.toMultiset.toList
  let a : Fin l.length → ι ⊕ κ := l.get
  have hp : labelledProduct a univ w = fun x => coefficientWeight (Sum.elim x w) e :=
    funext fun x => weight_labels_of_exponent e (Sum.elim x w)
  rw [← hp]
  exact jets_labelledProduct a univ w

private theorem gaussianG0_polynomial_sum (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (p : MvPolynomial (ι ⊕ κ) ℝ) (z : ι → ℝ) (w : κ → ℝ) (i : ι) :
    gaussianG0 P (B *ᵥ w) (fun x => p.eval (Sum.elim x w)) z i =
      ∑ e ∈ p.support, p.coeff e *
        gaussianG0 P (B *ᵥ w) (fun x => coefficientWeight (Sum.elim x w) e) z i := by
  have hp (x : ι → ℝ) : p.eval (Sum.elim x w) =
      ∑ e ∈ p.support, p.coeff e * coefficientWeight (Sum.elim x w) e :=
    MvPolynomial.eval_eq _ _
  have hi (e : (ι ⊕ κ) →₀ ℕ) (θ : ℝ) :=
    angle_avg_integrable P (B *ᵥ w) z (jets_coordinate_monomial e w)
      (coordinateWeight_continuous i) (fun _ ζ => angle_coord_weight_bound i ζ) θ
  have ho (e : (ι ⊕ κ) →₀ ℕ) :
      IntegrableOn (fun θ => p.coeff e * angleMoment P (B *ᵥ w) z
        (fun x => coefficientWeight (Sum.elim x w) e) i θ) (Ioc 0 (Real.pi / 2)) :=
    ((angleMoment_continuous P (B *ᵥ w) z (jets_coordinate_monomial e w) i).const_mul
      _).integrableOn_Ioc
  let J (e : (ι ⊕ κ) →₀ ℕ) (θ : ℝ) :=
    angleMoment P (B *ᵥ w) z (fun x => coefficientWeight (Sum.elim x w) e) i θ
  calc
    _ = ∫ θ in Ioc 0 (Real.pi / 2), ∑ e ∈ p.support, p.coeff e * J e θ := by
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      change (∫ ζ, ζ i * p.eval (Sum.elim (gaussianAngle (B *ᵥ w) z ζ θ) w)
        ∂gaussianCoords 0 P) = _
      have hl (ζ : ι → ℝ) :
          ζ i * p.eval (Sum.elim (gaussianAngle (B *ᵥ w) z ζ θ) w) =
          ∑ e ∈ p.support, p.coeff e *
            (ζ i * coefficientWeight (Sum.elim (gaussianAngle (B *ᵥ w) z ζ θ) w) e) := by
        rw [hp, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      simp_rw [hl]
      rw [integral_finsetSum _ (fun e _ => (hi e θ).const_mul _)]
      exact sum_congr rfl fun e _ => integral_const_mul _ _
    _ = ∑ e ∈ p.support, ∫ θ in Ioc 0 (Real.pi / 2), p.coeff e * J e θ :=
      integral_finsetSum _ (fun e _ => ho e)
    _ = _ := sum_congr rfl fun e _ => integral_const_mul _ _

end Homotopy

open Homotopy in
theorem GaussianHomotopyDegree.proof : GaussianHomotopyDegree.Stmt := by
  intro D K hK
  let R := 1 + 2 * K + (D : ℝ) * K
  let A := ((D : ℝ) + 1) * K * meanBound R D 1
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨A, by unfold A meanBound; positivity [Real.pi_pos], ?_⟩
  intro ι κ _ _ _ P B u v p hP hu hv hcol hrow hp N
  classical
  have hW : ∀ b : ι ⊕ κ, 0 ≤ Sum.elim u v b :=
    Sum.rec (fun i => zero_le_one.trans (hu i)) (fun k => zero_le_one.trans (hv k))
  have hex (e : p.support) := monomial_polynomial D hK P hP B u v hu hv hcol hrow e
    ((le_totalDegree e.property).trans hp)
  choose q hq he hn using hex
  let Q (e : (ι ⊕ κ) →₀ ℕ) (i : ι) := if he : e ∈ p.support then q ⟨e, he⟩ i else 0
  have hQ (e : (ι ⊕ κ) →₀ ℕ) (hem : e ∈ p.support) (i : ι) : Q e i = q ⟨e, hem⟩ i :=
    dite_eq_left hem
  let out (i : ι) := ∑ e ∈ p.support, C (p.coeff e) * Q e i
  refine ⟨out, fun i => ⟨?_, fun h0 => ?_⟩, fun i z w => ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun e he => (totalDegree_C_mul_le _ _).trans ?_
    exact (show (Q e i).totalDegree ≤ e.sum (fun _ n => n) - 1 by simpa only [hQ e he] using
      (hq ⟨e, he⟩ i).1).trans (Nat.sub_le_sub_right (le_totalDegree he) 1)
  · refine sum_eq_zero fun e he => ?_
    have he0 : e.sum (fun _ n => n) = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_totalDegree he)
    rw [hQ e he, (hq ⟨e, he⟩ i).2 he0, mul_zero]
  · rw [gaussianG0_polynomial_sum]
    simp only [out, map_sum, map_mul, eval_C]
    exact sum_congr rfl fun e hem => by rw [hQ e hem i, he ⟨e, hem⟩ i z w]
  · change ∑ i, u i * coefficientSum (Sum.elim u v) (out i) ≤
      A * coefficientSum (Sum.elim u v) p
    calc
      _ ≤ ∑ i, u i * ∑ e ∈ p.support, |p.coeff e| * coefficientSum (Sum.elim u v) (Q e i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hW (.inl i))
        refine (coefficientSum_sum_le hW p.support
          (fun e => C (p.coeff e) * Q e i)).trans_eq ?_
        exact sum_congr rfl fun e _ => coefficientSum_C_mul _ _ _
      _ = ∑ e ∈ p.support, |p.coeff e| * ∑ i, u i * coefficientSum (Sum.elim u v) (Q e i) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ e ∈ p.support, |p.coeff e| * (A * coefficientWeight (Sum.elim u v) e) :=
        sum_le_sum fun e hem => mul_le_mul_of_nonneg_left
          (by simpa only [hQ e hem] using hn ⟨e, hem⟩) (abs_nonneg _)
      _ = _ := by simp_rw [coefficientSum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

end SigmaModel.Bg


