module

public import SigmaModel.Statements.Bg.Kernels.LatticeLogSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Square and rectangular lattice logarithmic sums

The inverse-square sum in L919–L924 and L2578–L2584 can be compared to its integral
one square shell at a time. A right and a left endpoint sum for one half-edge
give a summable error, and the arctangent gives the exact coefficient.
The square-grid estimates sandwich the centered representatives between radii
`(m - 1) / 2` and `m / 2`, so they apply to both even and odd periods.
The rectangular bound used at L3159–L3167 follows from comparison with a square.
-/

public section

open scoped BigOperators Interval

namespace SigmaModel.Bg.LogSum

private noncomputable def edgeWeight (r x : ℝ) : ℝ := (r ^ 2 + x ^ 2)⁻¹

private lemma edgeIntegral {r : ℝ} (hr : 0 < r) :
    (∫ x in (0 : ℝ)..r, edgeWeight r x) = Real.pi / (4 * r) := by
  have he : edgeWeight r = fun x => (r ^ 2)⁻¹ * (1 / (1 + (x / r) ^ 2)) := by
    funext x
    unfold edgeWeight
    have h₁ : 0 < r ^ 2 + x ^ 2 := by positivity
    have h₂ : 0 < 1 + (x / r) ^ 2 := by positivity
    field_simp [hr.ne', h₁.ne', h₂.ne']
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y : ℝ => 1 / (1 + y ^ 2)) hr.ne']
  rw [zero_div, div_self hr.ne', integral_one_div_one_add_sq, Real.arctan_zero,
    Real.arctan_one, sub_zero, smul_eq_mul]
  field_simp [hr.ne']

/-- The two endpoint sums on a half-edge together approximate twice its integral. -/
private lemma edgeSum_error (n : ℕ) (hn : 0 < n) :
    |((∑ i ∈ Finset.range n, edgeWeight n i) +
        (∑ i ∈ Finset.range n, edgeWeight n (↑(i + 1 : ℕ)))) -
        Real.pi / (2 * n)| ≤ ((n : ℝ) ^ 2)⁻¹ := by
  let f := edgeWeight (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : AntitoneOn f (Set.Icc 0 (0 + (n : ℝ))) := by
    intro x hx y _ hxy
    unfold f edgeWeight
    apply inv_anti₀ (by positivity)
    have hx' : 0 ≤ x := hx.1
    nlinarith [mul_nonneg hx' (sub_nonneg.mpr hxy), sq_nonneg (y - x)]
  have hlo := ha.integral_le_sum
  have hhi := ha.sum_le_integral
  simp only [zero_add, f, edgeIntegral hn'] at hlo hhi
  have hd :
      (∑ i ∈ Finset.range n, f i) + f n =
        (∑ i ∈ Finset.range n, f (↑(i + 1 : ℕ))) + f 0 := by
    rw [← Finset.sum_range_succ (fun i : ℕ => f i), Finset.sum_range_succ']
    simp only [Nat.cast_zero]
  have h0 : f 0 = ((n : ℝ) ^ 2)⁻¹ := by simp [f, edgeWeight]
  have hn0 : 0 ≤ f n := by unfold f edgeWeight; positivity
  rw [show Real.pi / (2 * (n : ℝ)) = 2 * (Real.pi / (4 * n)) by ring, abs_le]
  exact ⟨by linarith, by linarith⟩

open Finset

private def square (n : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n

private lemma mem_square {n : ℕ} {p : ℤ × ℤ} :
    p ∈ square n ↔ (-(n : ℤ) ≤ p.1 ∧ p.1 ≤ n) ∧ (-(n : ℤ) ≤ p.2 ∧ p.2 ≤ n) := by
  simp [square]

private lemma square_mono {n N : ℕ} (h : n ≤ N) : square n ⊆ square N := by
  intro p hp
  rw [mem_square] at *
  omega

private def edgePoint (r : ℤ) (d : Fin 4) (i : ℤ) : ℤ × ℤ :=
  match d.val with
  | 0 => (r, i)
  | 1 => (-i, r)
  | 2 => (-r, -i)
  | _ => (i, -r)

private lemma edgePoint_mem {n : ℕ} (d : Fin 4) {i : ℤ}
    (hi : i ∈ Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ)) :
    edgePoint (n + 1 : ℕ) d i ∈ square (n + 1) \ square n := by
  simp only [mem_Ico, Nat.cast_add, Nat.cast_one] at hi
  fin_cases d <;>
    simp only [edgePoint, mem_sdiff, mem_square, Nat.cast_add, Nat.cast_one] <;> omega

private lemma edgePoint_inj {n : ℕ} {d e : Fin 4} {i j : ℤ}
    (hi : i ∈ Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ))
    (hj : j ∈ Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ))
    (h : edgePoint (n + 1 : ℕ) d i = edgePoint (n + 1 : ℕ) e j) :
    (d, i) = (e, j) := by
  simp only [mem_Ico, Nat.cast_add, Nat.cast_one] at hi hj
  fin_cases d <;> fin_cases e <;>
    simp only [edgePoint, Nat.cast_add, Nat.cast_one, Prod.mk.injEq] at h <;>
    first | exact Prod.ext rfl (by omega) | exfalso; omega

private lemma edgePoint_surj {n : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ square (n + 1) \ square n) :
    ∃ d : Fin 4, ∃ i ∈ Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
      edgePoint (n + 1 : ℕ) d i = p := by
  obtain ⟨x, y⟩ := p
  let r : ℤ := ↑(n + 1 : ℕ)
  simp only [mem_sdiff, mem_square] at hp
  change ((-r ≤ x ∧ x ≤ r) ∧ (-r ≤ y ∧ y ≤ r)) ∧
    ¬ ((-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n)) at hp
  have hr : r = (n : ℤ) + 1 := by simp [r]
  change ∃ d : Fin 4, ∃ i ∈ Ico (-r) r, edgePoint r d i = (x, y)
  by_cases h₁ : x = r ∧ y < r
  · exact ⟨0, y, mem_Ico.mpr ⟨hp.1.2.1, h₁.2⟩, Prod.ext h₁.1.symm rfl⟩
  by_cases h₂ : y = r ∧ -r < x
  · exact ⟨1, -x, mem_Ico.mpr ⟨by omega, by omega⟩, Prod.ext (neg_neg x) h₂.1.symm⟩
  by_cases h₃ : x = -r ∧ -r < y
  · exact ⟨2, -y, mem_Ico.mpr ⟨by omega, by omega⟩, Prod.ext h₃.1.symm (neg_neg y)⟩
  have h₄ : y = -r := by omega
  exact ⟨3, x, mem_Ico.mpr ⟨by omega, by omega⟩, Prod.ext rfl h₄.symm⟩

private def signedIndex (d : Fin 2) (i : ℕ) : ℤ :=
  match d.val with
  | 0 => i
  | _ => -(↑i + 1)

private lemma sum_edgeWeight (n : ℕ) :
    ∑ i ∈ Ico (-(n : ℤ)) (n : ℤ), edgeWeight n (i : ℝ) =
      (∑ i ∈ range n, edgeWeight n i) +
        (∑ i ∈ range n, edgeWeight n (↑(i + 1 : ℕ))) := by
  let s := (univ : Finset (Fin 2)) ×ˢ range n
  calc
    _ = ∑ a ∈ s, edgeWeight n (signedIndex a.1 a.2 : ℝ) := by
      symm
      apply sum_bij (fun a _ => signedIndex a.1 a.2)
      · rintro ⟨d, i⟩ ha
        have hi := mem_range.mp (mem_product.mp ha).2
        fin_cases d <;> simp only [signedIndex, mem_Ico] <;> omega
      · rintro ⟨d, i⟩ ha ⟨e, j⟩ hb he
        fin_cases d <;> fin_cases e <;> simp only [signedIndex] at he <;>
          first | exact Prod.ext rfl (by omega) | exfalso; omega
      · intro i hi
        rw [mem_Ico] at hi
        by_cases h : 0 ≤ i
        · exact ⟨(0, i.toNat), mem_product.mpr ⟨mem_univ _, mem_range.mpr (by omega)⟩,
            by change (i.toNat : ℤ) = i; omega⟩
        · exact ⟨(1, (-i - 1).toNat),
            mem_product.mpr ⟨mem_univ _, mem_range.mpr (by omega)⟩,
            by simp only [signedIndex]; omega⟩
      · intro _ _
        rfl
    _ = _ := by
      rw [show s = univ ×ˢ range n from rfl, sum_product, Fin.sum_univ_two]
      simp only [signedIndex, Fin.val_zero, Int.cast_natCast, Int.cast_neg, Int.cast_add,
        Int.cast_one, Nat.cast_add, Nat.cast_one, edgeWeight, neg_sq]

private noncomputable def latticeWeight (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹

private lemma latticeWeight_nonneg (p : ℤ × ℤ) : 0 ≤ latticeWeight p := by
  unfold latticeWeight
  positivity

private lemma latticeWeight_edgePoint (n : ℕ) (d : Fin 4) (i : ℤ) :
    latticeWeight (edgePoint (n : ℤ) d i) = edgeWeight n i := by
  fin_cases d <;> simp [edgePoint, latticeWeight, edgeWeight, add_comm]

private lemma shell_sum (n : ℕ) :
    ∑ p ∈ square (n + 1) \ square n, latticeWeight p =
      4 * ∑ i ∈ Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ), edgeWeight (n + 1 : ℕ) i := by
  let t := Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ)
  calc
    _ = ∑ a ∈ (univ : Finset (Fin 4)) ×ˢ t, edgeWeight (n + 1 : ℕ) a.2 := by
      symm
      apply sum_bij (fun a _ => edgePoint (n + 1 : ℕ) a.1 a.2)
      · intro a ha
        exact edgePoint_mem a.1 (mem_product.mp ha).2
      · intro a ha b hb he
        exact edgePoint_inj (mem_product.mp ha).2 (mem_product.mp hb).2 he
      · intro p hp
        obtain ⟨d, i, hi, he⟩ := edgePoint_surj hp
        exact ⟨(d, i), mem_product.mpr ⟨mem_univ _, hi⟩, he⟩
      · intro a _
        exact (latticeWeight_edgePoint (n + 1) a.1 a.2).symm
    _ = _ := by simp [sum_product, nsmul_eq_mul, t]

private noncomputable def squareSum (n : ℕ) : ℝ :=
  ∑ p ∈ (square n).erase 0, latticeWeight p

private lemma squareSum_succ (n : ℕ) :
    squareSum (n + 1) =
      squareSum n + ∑ p ∈ square (n + 1) \ square n, latticeWeight p := by
  have hz : (0 : ℤ × ℤ) ∈ square n := by simp [mem_square]
  have he : (square (n + 1)).erase 0 \ (square n).erase 0 =
      square (n + 1) \ square n := by
    ext p
    by_cases hp : p = 0
    · subst p
      simp [hz]
    · simp [hp]
  have hs := sum_sdiff (f := latticeWeight)
    (erase_subset_erase 0 (square_mono (Nat.le_succ n)))
  rw [he, add_comm] at hs
  exact hs.symm

private lemma squareSum_harmonic (n : ℕ) :
    |squareSum n - 2 * Real.pi * (harmonic n : ℝ)| ≤ 8 * (1 - ((n : ℝ) + 1)⁻¹) := by
  induction n with
  | zero =>
      have hs : square 0 = {0} := by ext p; simp [square, Prod.ext_iff]
      simp [squareSum, hs]
  | succ n ih =>
      rw [squareSum_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      let r : ℝ := (n + 1 : ℕ)
      have hr : 1 ≤ r := by
        dsimp [r]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hnr : (n : ℝ) + 1 = r := by simp [r]
      have hs := edgeSum_error (n + 1) (Nat.succ_pos n)
      have he : |(∑ p ∈ square (n + 1) \ square n, latticeWeight p) -
          2 * Real.pi * r⁻¹| ≤ 4 * (r ^ 2)⁻¹ := by
        rw [shell_sum, sum_edgeWeight]
        rw [show 2 * Real.pi * r⁻¹ = 4 * (Real.pi / (2 * r)) by ring, ← mul_sub,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul_of_nonneg_left hs (by norm_num)
      have htel : 4 * (r ^ 2)⁻¹ ≤ 8 * (r⁻¹ - (r + 1)⁻¹) := by
        have hr₀ : 0 < r := by linarith
        have hr₁ : 0 < r + 1 := by positivity
        field_simp [hr₀.ne', hr₁.ne']
        nlinarith
      change |squareSum n + _ - 2 * Real.pi * ((harmonic n : ℝ) + r⁻¹)| ≤
        8 * (1 - (r + 1)⁻¹)
      rw [mul_add, add_sub_add_comm]
      exact (abs_add_le _ _).trans (by rw [hnr] at ih; linarith)

private lemma squareSum_lower (n : ℕ) :
    2 * Real.pi * Real.log (↑(n + 1 : ℕ)) - 8 ≤ squareSum n := by
  have he := (abs_le.mp (squareSum_harmonic n)).1
  have hh := mul_le_mul_of_nonneg_left (log_add_one_le_harmonic n)
    (by positivity : 0 ≤ 2 * Real.pi)
  have ht : 0 ≤ 8 * (((n : ℝ) + 1)⁻¹) := by positivity
  linarith

private lemma squareSum_upper (n : ℕ) :
    squareSum n ≤ 2 * Real.pi * Real.log (↑(n + 1 : ℕ)) + (8 + 2 * Real.pi) := by
  have he := (abs_le.mp (squareSum_harmonic n)).2
  have hlog : Real.log n ≤ Real.log (↑(n + 1 : ℕ)) := by
    by_cases hn : n = 0
    · simp [hn]
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn)
      exact_mod_cast Nat.le_succ n
  have hh := mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log n).trans
    (add_le_add_right hlog 1)) (by positivity : 0 ≤ 2 * Real.pi)
  have ht : 0 ≤ 8 * (((n : ℝ) + 1)⁻¹) := by positivity
  linarith

private def centered {m₁ m₂ : ℕ} (k : RectTorus m₁ m₂) : ℤ × ℤ :=
  (k.1.valMinAbs, k.2.valMinAbs)

private lemma centered_injective (m₁ m₂ : ℕ) :
    Function.Injective (centered (m₁ := m₁) (m₂ := m₂)) := by
  intro a b hab
  exact Prod.ext (ZMod.injective_valMinAbs (congrArg Prod.fst hab))
    (ZMod.injective_valMinAbs (congrArg Prod.snd hab))

private lemma centered_zero (m₁ m₂ : ℕ) : centered (0 : RectTorus m₁ m₂) = 0 := by
  simp [centered, Prod.ext_iff]

private noncomputable def centeredSum (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] : ℝ :=
  ∑ k ∈ univ.erase (0 : RectTorus m₁ m₂), latticeWeight (centered k)

private lemma centeredSum_upper (m₁ m₂ n : ℕ) [NeZero m₁] [NeZero m₂]
    (h₁ : m₁ / 2 ≤ n) (h₂ : m₂ / 2 ≤ n) :
    centeredSum m₁ m₂ ≤ squareSum n := by
  unfold centeredSum squareSum
  apply sum_le_sum_of_injOn centered (centered_injective m₁ m₂).injOn
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    have hk₀ := (mem_erase.mp hk).1
    have ha := k.1.valMinAbs_mem_Ioc
    have hb := k.2.valMinAbs_mem_Ioc
    refine mem_erase.mpr ⟨fun he => hk₀ (centered_injective m₁ m₂
      (he.trans (centered_zero m₁ m₂).symm)), ?_⟩
    simp only [mem_square, centered]
    change -(m₁ : ℤ) < k.1.valMinAbs * 2 ∧ k.1.valMinAbs * 2 ≤ m₁ at ha
    change -(m₂ : ℤ) < k.2.valMinAbs * 2 ∧ k.2.valMinAbs * 2 ≤ m₂ at hb
    omega
  · intro _ _
    exact le_rfl
  · intro p _ _
    exact latticeWeight_nonneg p

private lemma centeredSum_lower (m : ℕ) [NeZero m] :
    squareSum ((m - 1) / 2) ≤ centeredSum m m := by
  let e : ℤ × ℤ → RectTorus m m := fun p => (p.1, p.2)
  have hrep (p : ℤ × ℤ) (hp : p ∈ square ((m - 1) / 2)) : centered (e p) = p := by
    rw [mem_square] at hp
    have hm := NeZero.pos m
    refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
      ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩)
    · change -(m : ℤ) < p.1 * 2 ∧ p.1 * 2 ≤ m
      omega
    · change -(m : ℤ) < p.2 * 2 ∧ p.2 * 2 ≤ m
      omega
  unfold squareSum centeredSum
  apply sum_le_sum_of_injOn e
  · intro p hp q hq he
    have ep := hrep p (mem_erase.mp hp).2
    have eq := hrep q (mem_erase.mp hq).2
    rw [← ep, ← eq, he]
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨hp₀, hp⟩ := mem_erase.mp hp
    refine mem_erase.mpr ⟨fun he => hp₀ ?_, mem_univ _⟩
    rw [← hrep p hp, he, centered_zero]
  · intro p hp
    rw [hrep p (mem_erase.mp hp).2]
  · intro k _ _
    exact latticeWeight_nonneg (centered k)

private noncomputable def momentumSum (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] : ℝ :=
  ∑ k ∈ univ.erase (0 : RectTorus m₁ m₂), (∑ μ, (torusMomentum k μ) ^ 2)⁻¹

private lemma momentum_sq {m₁ m₂ : ℕ} (k : RectTorus m₁ m₂) :
    ∑ μ, (torusMomentum k μ) ^ 2 =
      (2 * Real.pi * ((centered k).1 : ℝ) / m₁) ^ 2 +
      (2 * Real.pi * ((centered k).2 : ℝ) / m₂) ^ 2 := by
  rw [Fin.sum_univ_two]
  rfl

private lemma inv_scaled (r : ℝ) (p : ℤ × ℤ) :
    (((2 * Real.pi) / r) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ =
      r ^ 2 / (2 * Real.pi) ^ 2 * latticeWeight p := by
  rw [mul_inv, ← inv_pow, inv_div, div_pow, latticeWeight]

private lemma momentumSum_square (m : ℕ) [NeZero m] :
    momentumSum m m = (m : ℝ) ^ 2 / (2 * Real.pi) ^ 2 * centeredSum m m := by
  unfold momentumSum centeredSum
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [momentum_sq, ← inv_scaled]
  congr 1
  ring

private lemma momentumSum_rect (m₁ m₂ M : ℕ) [NeZero m₁] [NeZero m₂]
    (h₁ : m₁ ≤ M) (h₂ : m₂ ≤ M) :
    momentumSum m₁ m₂ ≤ (M : ℝ) ^ 2 / (2 * Real.pi) ^ 2 * centeredSum m₁ m₂ := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (NeZero.pos m₁).trans_le h₁
  unfold momentumSum centeredSum
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [momentum_sq, ← inv_scaled]
  have hne : centered k ≠ 0 := fun h =>
    (mem_erase.mp hk).1 (centered_injective m₁ m₂ (h.trans (centered_zero m₁ m₂).symm))
  let a : ℝ := (centered k).1
  let b : ℝ := (centered k).2
  have hp : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    apply hne
    exact Prod.ext (show (centered k).1 = 0 by dsimp [a] at ha; exact_mod_cast ha)
      (show (centered k).2 = 0 by dsimp [b] at hb; exact_mod_cast hb)
  apply inv_anti₀ (mul_pos (by positivity) hp)
  have hs (x : ℝ) (d : ℕ) [NeZero d] (hd : d ≤ M) :
      ((2 * Real.pi) / (M : ℝ)) ^ 2 * x ^ 2 ≤ (2 * Real.pi * x / d) ^ 2 := by
    rw [show (2 * Real.pi * x / d) = (2 * Real.pi / d) * x by ring, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hd)
  rw [mul_add]
  exact add_le_add (hs a m₁ h₁) (hs b m₂ h₂)

end SigmaModel.Bg.LogSum

namespace SigmaModel.Bg

open LogSum

/-- The centered square-grid sum has coefficient `1 / (2 * Real.pi)`. -/
theorem LatticeLogSum.proof : LatticeLogSum.Stmt := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨(8 + c * (1 + Real.log 2)) / c ^ 2, by positivity, ?_⟩
  intro m _
  change |momentumSum m m / (m : ℝ) ^ 2 - Real.log m / c| ≤ _
  have hm := NeZero.pos m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let n := (m - 1) / 2
  let N := m / 2
  have hn : m ≤ 2 * (n + 1) := by dsimp [n]; omega
  have hN : N + 1 ≤ m := by dsimp [N]; omega
  have hlogN : Real.log (↑(N + 1 : ℕ)) ≤ Real.log m :=
    Real.log_le_log (by positivity) (by exact_mod_cast hN)
  have hlogn : Real.log m ≤ Real.log 2 + Real.log (↑(n + 1 : ℕ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log hm' (by exact_mod_cast hn)
  have hlo := (squareSum_lower n).trans (centeredSum_lower m)
  have hhi := (centeredSum_upper m m N le_rfl le_rfl).trans (squareSum_upper N)
  change c * Real.log (↑(n + 1 : ℕ)) - 8 ≤ centeredSum m m at hlo
  change centeredSum m m ≤ c * Real.log (↑(N + 1 : ℕ)) + (8 + c) at hhi
  have hn' := mul_le_mul_of_nonneg_left hlogn hc.le
  have hN' := mul_le_mul_of_nonneg_left hlogN hc.le
  have hscaled : momentumSum m m / (m : ℝ) ^ 2 - Real.log m / c =
      (centeredSum m m - c * Real.log m) / c ^ 2 := by
    rw [momentumSum_square]
    change (m : ℝ) ^ 2 / c ^ 2 * centeredSum m m / (m : ℝ) ^ 2 - Real.log m / c = _
    field_simp [hm'.ne', hc.ne']
  rw [hscaled, abs_div, abs_of_pos (sq_pos_of_pos hc)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg c)
  rw [abs_le]
  exact ⟨by linarith, by linarith [mul_nonneg hc.le hlog₂]⟩

/-- The normalized rectangular sum is logarithmically bounded at bounded aspect ratio. -/
theorem RectangularLatticeLogSum.proof : RectangularLatticeLogSum.Stmt := by
  intro R hR
  let c : ℝ := 2 * Real.pi
  let A : ℝ := c * Real.log R + (8 + c)
  have hc : 0 < c := by dsimp [c]; positivity
  have hR₀ : 0 < R := by linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hc.le (Real.log_nonneg hR)) (by positivity)
  refine ⟨R / c ^ 2 * (c + A / Real.log 2), by positivity, ?_⟩
  intro m₁ m₂ _ _ h₁ h₂
  let M := max m₁ m₂
  let s := min m₁ m₂
  let N := M / 2
  change momentumSum m₁ m₂ / ((m₁ : ℝ) * m₂) ≤ _ * Real.log (2 * (s : ℝ))
  rw [show (2 : ℝ) * s = (↑(2 * s : ℕ) : ℝ) by simp]
  have hs : 0 < s := lt_min (NeZero.pos m₁) (NeZero.pos m₂)
  have hM : 0 < M := (NeZero.pos m₁).trans_le (le_max_left _ _)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hMN : N + 1 ≤ M := by dsimp [N]; omega
  have haspect : (M : ℝ) ≤ R * s := by
    dsimp [M, s]
    rcases le_total m₁ m₂ with h | h
    · simpa only [max_eq_right h, min_eq_left h] using h₂
    · simpa only [max_eq_left h, min_eq_right h] using h₁
  have harea : (m₁ : ℝ) * m₂ = (M : ℝ) * s := by
    dsimp [M, s]
    rcases le_total m₁ m₂ with h | h
    · simp [max_eq_right h, min_eq_left h, mul_comm]
    · simp [max_eq_left h, min_eq_right h]
  let L := Real.log (↑(2 * s : ℕ))
  have hlogL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 2 ≤ 2 * s by omega)
  have hlogs : Real.log s ≤ L := by
    apply Real.log_le_log hs'
    exact_mod_cast (show s ≤ 2 * s by omega)
  have hlogM : Real.log M ≤ Real.log R + Real.log s := by
    rw [← Real.log_mul hR₀.ne' hs'.ne']
    exact Real.log_le_log hM' haspect
  have hlogN : Real.log (↑(N + 1 : ℕ)) ≤ Real.log M :=
    Real.log_le_log (by positivity) (by exact_mod_cast hMN)
  have hsum : centeredSum m₁ m₂ ≤ c * L + A := by
    have h := (centeredSum_upper m₁ m₂ N
      (Nat.div_le_div_right (le_max_left _ _)) (Nat.div_le_div_right (le_max_right _ _))).trans
        (squareSum_upper N)
    change centeredSum m₁ m₂ ≤ c * Real.log (↑(N + 1 : ℕ)) + (8 + c) at h
    have hl := mul_le_mul_of_nonneg_left
      (hlogN.trans (hlogM.trans (add_le_add_right hlogs _))) hc.le
    dsimp only [A]
    linarith
  have hratio : (M : ℝ) / s ≤ R := (div_le_iff₀ hs').2 haspect
  have habsorb : A ≤ A / Real.log 2 * L := calc
    A = A / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogL (by positivity)
  calc
    _ ≤ ((M : ℝ) ^ 2 / c ^ 2 * centeredSum m₁ m₂) / ((m₁ : ℝ) * m₂) :=
      div_le_div_of_nonneg_right (momentumSum_rect m₁ m₂ M
        (le_max_left _ _) (le_max_right _ _)) (by positivity)
    _ = ((M : ℝ) / s) / c ^ 2 * centeredSum m₁ m₂ := by
      rw [harea]
      field_simp [hM'.ne', hs'.ne', hc.ne']
    _ ≤ R / c ^ 2 * (c * L + A) := by
      have hL : 0 ≤ L := hlog₂.le.trans hlogL
      exact mul_le_mul (div_le_div_of_nonneg_right hratio (sq_nonneg c)) hsum
        (by
          unfold centeredSum
          exact Finset.sum_nonneg fun k _ => latticeWeight_nonneg (centered k))
        (by positivity)
    _ ≤ R / c ^ 2 * (c + A / Real.log 2) * L := by
      rw [mul_assoc (R / c ^ 2), add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_right habsorb _) (by positivity)

end SigmaModel.Bg
