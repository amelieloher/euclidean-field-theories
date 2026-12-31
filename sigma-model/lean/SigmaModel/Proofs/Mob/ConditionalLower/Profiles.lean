module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Cost.Tuples.Geometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The counting profiles for MobConditionalLower, L5568–L5576 and L5620–L5624. -/

public section

open scoped ComplexConjugate

namespace SigmaModel.MobLower

variable {R : ℕ} [NeZero R]

theorem wave_norm (k x : Site R R) {s : ℕ} :
    ‖mobWaveProfile k s x‖ = (s : ℝ)⁻¹ := by
  rw [mobWaveProfile, norm_mul, norm_inv, Complex.norm_natCast, AddChar.norm_apply, mul_one]

private theorem char_diff (k : ZMod R) :
    ‖ZMod.stdAddChar k - 1‖ = |2 * Real.sin (Real.pi * k.val / R)| := by
  have hk : ((k.val : ℤ) : ZMod R) = k := by simp
  conv_lhs => rw [← hk, ZMod.stdAddChar_coe]
  have he : (2 * Real.pi * (k.val : ℝ) / R : ℝ) / 2 = Real.pi * k.val / R := by ring
  rw [show Complex.exp _ = Complex.exp
      (Complex.I * ((2 * Real.pi * (k.val : ℝ) / R : ℝ) : ℂ)) by
        congr 1
        push_cast
        ring, Complex.norm_exp_I_mul_ofReal_sub_one, he, Real.norm_eq_abs]

theorem wave_diff (k x : Site R R) (s : ℕ) (i : Fin 2) :
    ‖mobWaveProfile k s (x + step R R i) - mobWaveProfile k s x‖ ≤
      (s : ℝ)⁻¹ * Real.sqrt (torusSymbol k) := by
  let a := k.1 * x.1 + k.2 * x.2
  let b := if i = 0 then k.1 else k.2
  have he : k.1 * (x + step R R i).1 + k.2 * (x + step R R i).2 = a + b := by
    fin_cases i <;> simp [a, b, step, mul_add, add_assoc, add_comm, add_left_comm]
  rw [mobWaveProfile, mobWaveProfile, he, AddChar.map_add_eq_mul]
  change ‖(s : ℂ)⁻¹ * (ZMod.stdAddChar a * ZMod.stdAddChar b) -
    (s : ℂ)⁻¹ * ZMod.stdAddChar a‖ ≤ _
  rw [show (s : ℂ)⁻¹ * (ZMod.stdAddChar a * ZMod.stdAddChar b) -
    (s : ℂ)⁻¹ * ZMod.stdAddChar a =
      (s : ℂ)⁻¹ * ZMod.stdAddChar a * (ZMod.stdAddChar b - 1) by ring]
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, AddChar.norm_apply, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [char_diff]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by unfold torusSymbol; positivity), torusSymbol]
  fin_cases i <;> simp [b] <;> nlinarith [sq_nonneg (Real.sin (Real.pi * k.1.val / R)),
    sq_nonneg (Real.sin (Real.pi * k.2.val / R))]

private theorem cutoff_range {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) (x : ℝ) :
    0 ≤ ζ x ∧ ζ x ≤ 1 := by
  constructor
  · by_cases hx : x ≤ 2
    · rw [hζ.2.2.1 x hx]
    · rw [← hζ.2.2.1 2 le_rfl]
      exact hζ.2.1 (le_of_not_ge hx)
  · by_cases hx : 6 ≤ x
    · rw [hζ.2.2.2 x hx]
    · rw [← hζ.2.2.2 6 le_rfl]
      exact hζ.2.1 (le_of_not_ge hx)

theorem cutoff_lipschitz {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |ζ x - ζ y| ≤ C * |x - y| := by
  obtain ⟨K, hK⟩ := hζ.1.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (2 : ℝ) 6) isCompact_Icc
  let f : ℝ → ℝ := fun x => min (max x 2) 6
  have hf (x : ℝ) : f x ∈ Set.Icc 2 6 :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hζf (x : ℝ) : ζ (f x) = ζ x := by
    by_cases hx : x ≤ 2
    · rw [show f x = 2 by simp [f, max_eq_right hx]; norm_num,
        hζ.2.2.1 x hx, hζ.2.2.1 2 le_rfl]
    · by_cases hy : 6 ≤ x
      · simp [f, max_eq_left (le_of_not_ge hx), min_eq_right hy,
          hζ.2.2.2 x hy, hζ.2.2.2 6 le_rfl]
      · simp [f, max_eq_left (le_of_not_ge hx), min_eq_left (le_of_not_ge hy)]
  have hl : LipschitzWith 1 f := (LipschitzWith.id.max_const 2).min_const 6
  refine ⟨K, K.coe_nonneg, fun x y => ?_⟩
  rw [← hζf x, ← hζf y, ← Real.dist_eq]
  exact (hK.dist_le_mul _ (hf x) _ (hf y)).trans
    (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hl.dist_le_mul x y)
      K.coe_nonneg)

omit [NeZero R] in
theorem mem_square_val {a x : Site R R} {s : ℕ} (hs : s ≤ R)
    (hx : x ∈ square a s) : (x - a).1.val < s ∧ (x - a).2.val < s := by
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hx
  simpa [CostTuples.squareCorner, ZMod.val_natCast_of_lt (hi.trans_le hs),
    ZMod.val_natCast_of_lt (hj.trans_le hs)] using And.intro hi hj

omit [NeZero R] in
private theorem offset_step {a x : Site R R} {s : ℕ} (hs : s < R)
    (hx : x ∈ square a s) (i : Fin 2) :
    ((x + step R R i - a).1.val : ℝ) = ((x - a).1.val : ℝ) + (if i = 0 then 1 else 0) ∧
    ((x + step R R i - a).2.val : ℝ) = ((x - a).2.val : ℝ) + (if i = 1 then 1 else 0) := by
  obtain ⟨j, hj, k, hk, rfl⟩ := CostTuples.mem_square_coords.mp hx
  have hj' : j + 1 < R := by omega
  have hk' : k + 1 < R := by omega
  have h1 : (j : ZMod R) + 1 = ((j + 1 : ℕ) : ZMod R) := by push_cast; rfl
  have h2 : (k : ZMod R) + 1 = ((k + 1 : ℕ) : ZMod R) := by push_cast; rfl
  have he : ∀ b : Site R R, CostTuples.squareCorner a j k + b - a =
      ((j : ZMod R), (k : ZMod R)) + b := by
    intro b
    unfold CostTuples.squareCorner
    abel
  have he' : CostTuples.squareCorner a j k - a = ((j : ZMod R), (k : ZMod R)) := by
    unfold CostTuples.squareCorner
    abel
  rw [he, he']
  fin_cases i
  · change (↑((j : ZMod R) + 1).val : ℝ) = ↑(j : ZMod R).val + 1 ∧
      (↑((k : ZMod R) + 0).val : ℝ) = ↑(k : ZMod R).val + 0
    rw [h1, ZMod.val_natCast_of_lt hj', add_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs)]
    norm_num
  · change (↑((j : ZMod R) + 0).val : ℝ) = ↑(j : ZMod R).val + 0 ∧
      (↑((k : ZMod R) + 1).val : ℝ) = ↑(k : ZMod R).val + 1
    rw [h2, ZMod.val_natCast_of_lt hk', add_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs)]
    norm_num

private theorem product_diff {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

theorem cutoff_bounds {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y, |ζ x - ζ y| ≤ C * |x - y|)
    {a : Site R R} {s : ℕ} (hs : s < R) {r : ℝ} (hr : 0 < r) :
    (∀ x ∈ square a s, 0 ≤ mobWaveCutoff ζ a s r x ∧ mobWaveCutoff ζ a s r x ≤ 1) ∧
    ∀ x ∈ square a s, ∀ i : Fin 2, x + step R R i ∈ square a s →
      |mobWaveCutoff ζ a s r (x + step R R i) - mobWaveCutoff ζ a s r x| ≤ 4 * C / r := by
  have range := cutoff_range hζ
  constructor
  · intro x hx
    simp only [mobWaveCutoff, hx, ite_true]
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg (range _).1 (range _).1) (range _).1)
        (range _).1
    · apply (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (range _).1 (range _).1) (range _).1) (range _).2).trans
      apply (mul_le_of_le_one_right (mul_nonneg (range _).1 (range _).1) (range _).2).trans
      exact (mul_le_of_le_one_right (range _).1 (range _).2).trans (range _).2
  · intro x hx i hy
    simp only [mobWaveCutoff, hx, hy, ite_true]
    obtain ⟨h1, h2⟩ := offset_step hs hx i
    rw [h1, h2]
    have arg (v δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
        |ζ ((v + δ + 1) / r) - ζ ((v + 1) / r)| ≤ C / r ∧
        |ζ ((s + 1 - (v + δ + 1)) / r) - ζ ((s + 1 - (v + 1)) / r)| ≤ C / r := by
      constructor <;> apply (hLip _ _).trans
      · rw [← sub_div, show v + δ + 1 - (v + 1) = δ by ring, abs_div,
          abs_of_nonneg hr.le, abs_of_nonneg hδ.1, ← mul_div_assoc]
        gcongr
        exact mul_le_of_le_one_right hC hδ.2
      · rw [← sub_div, show (s : ℝ) + 1 - (v + δ + 1) - (s + 1 - (v + 1)) = -δ by ring,
          abs_div, abs_of_nonneg hr.le, abs_neg, abs_of_nonneg hδ.1, ← mul_div_assoc]
        gcongr
        exact mul_le_of_le_one_right hC hδ.2
    obtain ⟨ha, hb⟩ := arg ((x - a).1.val : ℝ) (if i = 0 then 1 else 0) (by split <;> norm_num)
    obtain ⟨hc, hd⟩ := arg ((x - a).2.val : ℝ) (if i = 1 then 1 else 0) (by split <;> norm_num)
    have hp (u v : ℝ) : 0 ≤ ζ u * ζ v ∧ ζ u * ζ v ≤ 1 :=
      ⟨mul_nonneg (range _).1 (range _).1,
        (mul_le_of_le_one_right (range _).1 (range _).2).trans (range _).2⟩
    rw [mul_assoc (_ * _) _ _, mul_assoc (_ * _) _ _]
    apply (product_diff (hp _ _) (hp _ _)).trans
    calc
      _ ≤ (C / r + C / r) + (C / r + C / r) :=
        add_le_add ((product_diff (range _) (range _)).trans (add_le_add ha hb))
          ((product_diff (range _) (range _)).trans (add_le_add hc hd))
      _ = _ := by ring

private theorem cutoff_strip_card (a : Site R R) {s : ℕ} (hs : s ≤ R)
    {r : ℝ} :
    ((square a s).filter fun x =>
      ((x-a).1.val : ℝ) + 1 < 6*r ∨ (s : ℝ) - (x-a).1.val < 6*r ∨
      ((x-a).2.val : ℝ) + 1 < 6*r ∨ (s : ℝ) - (x-a).2.val < 6*r).card ≤
      4 * ⌈6*r⌉₊ * s := by
  classical
  let Q := square a s
  let t := ⌈6*r⌉₊
  let F₁ := Q.filter fun x => ((x-a).1.val : ℝ) + 1 < 6*r
  let F₂ := Q.filter fun x => (s : ℝ) - (x-a).1.val < 6*r
  let F₃ := Q.filter fun x => ((x-a).2.val : ℝ) + 1 < 6*r
  let F₄ := Q.filter fun x => (s : ℝ) - (x-a).2.val < 6*r
  have ht : 6*r ≤ (t : ℝ) := Nat.le_ceil _
  have inj (x y : Site R R)
      (h1 : (x-a).1.val = (y-a).1.val) (h2 : (x-a).2.val = (y-a).2.val) : x = y := by
    exact sub_left_injective (Prod.ext (ZMod.val_injective R h1) (ZMod.val_injective R h2))
  have count (F : Finset (Site R R)) (hF : F ⊆ Q)
      (f : Site R R → ℕ × ℕ)
      (hm : ∀ x ∈ F, (f x).1 < t ∧ (f x).2 < s)
      (hi : Set.InjOn f F) : F.card ≤ t * s := by
    rw [← Finset.card_range t, ← Finset.card_range s, ← Finset.card_product]
    exact Finset.card_le_card_of_injOn f
      (fun x hx => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hm x hx).1, Finset.mem_range.mpr (hm x hx).2⟩) hi
  have h1 : F₁.card ≤ t*s := by
    apply count F₁ (Finset.filter_subset _ _) (fun x => ((x-a).1.val, (x-a).2.val))
    · intro x hx
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      exact ⟨by exact_mod_cast (show ((x-a).1.val : ℝ) < t from
        lt_of_lt_of_le (by linarith [(Finset.mem_filter.mp hx).2]) ht), hv.2⟩
    · intro x hx y hy hxy
      exact inj x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  have h2 : F₂.card ≤ t*s := by
    apply count F₂ (Finset.filter_subset _ _) (fun x => (s-1-(x-a).1.val, (x-a).2.val))
    · intro x hx
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      refine ⟨?_, hv.2⟩
      have he : ((s-1-(x-a).1.val : ℕ) : ℝ) = s-1-(x-a).1.val := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num
      have : ((s-1-(x-a).1.val : ℕ) : ℝ) < t := by
        rw [he]
        linarith [(Finset.mem_filter.mp hx).2]
      exact_mod_cast this
    · intro x hx y hy hxy
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      have hw := mem_square_val hs (Finset.mem_filter.mp hy).1
      have he := congrArg Prod.fst hxy
      change s-1-(x-a).1.val = s-1-(y-a).1.val at he
      exact inj x y (by omega) (congrArg Prod.snd hxy)
  have h3 : F₃.card ≤ t*s := by
    apply count F₃ (Finset.filter_subset _ _) (fun x => ((x-a).2.val, (x-a).1.val))
    · intro x hx
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      exact ⟨by exact_mod_cast (show ((x-a).2.val : ℝ) < t from
        lt_of_lt_of_le (by linarith [(Finset.mem_filter.mp hx).2]) ht), hv.1⟩
    · intro x hx y hy hxy
      exact inj x y (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
  have h4 : F₄.card ≤ t*s := by
    apply count F₄ (Finset.filter_subset _ _) (fun x => (s-1-(x-a).2.val, (x-a).1.val))
    · intro x hx
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      refine ⟨?_, hv.1⟩
      have he : ((s-1-(x-a).2.val : ℕ) : ℝ) = s-1-(x-a).2.val := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num
      have : ((s-1-(x-a).2.val : ℕ) : ℝ) < t := by
        rw [he]
        linarith [(Finset.mem_filter.mp hx).2]
      exact_mod_cast this
    · intro x hx y hy hxy
      have hv := mem_square_val hs (Finset.mem_filter.mp hx).1
      have hw := mem_square_val hs (Finset.mem_filter.mp hy).1
      have he := congrArg Prod.fst hxy
      change s-1-(x-a).2.val = s-1-(y-a).2.val at he
      exact inj x y (congrArg Prod.snd hxy) (by omega)
  have he : (square a s).filter (fun x =>
      ((x-a).1.val : ℝ) + 1 < 6*r ∨ (s : ℝ) - (x-a).1.val < 6*r ∨
      ((x-a).2.val : ℝ) + 1 < 6*r ∨ (s : ℝ) - (x-a).2.val < 6*r) =
      F₁ ∪ (F₂ ∪ (F₃ ∪ F₄)) := by
    ext x
    simp [F₁, F₂, F₃, F₄, Q]
    tauto
  rw [he]
  have h5 := Finset.card_union_le F₁ (F₂ ∪ (F₃ ∪ F₄))
  have h6 := Finset.card_union_le F₂ (F₃ ∪ F₄)
  have h7 := Finset.card_union_le F₃ F₄
  change _ ≤ 4*t*s
  rw [Nat.mul_assoc]
  omega

theorem cutoff_sum {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    (a : Site R R) {s : ℕ} (hs : 0 < s) (hsR : s ≤ R) {r : ℝ} (hr : 1 ≤ r) :
    (s : ℝ)^2 - 28*r*s ≤ ∑ x ∈ square a s, mobWaveCutoff ζ a s r x := by
  classical
  let Q := square a s
  let strip : Site R R → Prop := fun x =>
    ((x-a).1.val : ℝ)+1 < 6*r ∨ (s : ℝ)-(x-a).1.val < 6*r ∨
    ((x-a).2.val : ℝ)+1 < 6*r ∨ (s : ℝ)-(x-a).2.val < 6*r
  have hstrip : ∀ x ∈ Q, ¬ strip x → mobWaveCutoff ζ a s r x = 1 := by
    intro x hx h
    simp only [strip, not_or, not_lt] at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    unfold mobWaveCutoff
    rw [ite_eq_left (show x ∈ square a s from hx)]
    dsimp only
    rw [hζ.2.2.2 _ ((le_div_iff₀ (by linarith : 0 < r)).mpr h1),
      hζ.2.2.2 _ ((le_div_iff₀ (by linarith : 0 < r)).mpr (by linarith)),
      hζ.2.2.2 _ ((le_div_iff₀ (by linarith : 0 < r)).mpr h3),
      hζ.2.2.2 _ ((le_div_iff₀ (by linarith : 0 < r)).mpr (by linarith))]
    ring
  have hsum : ∑ x ∈ Q, (1 - mobWaveCutoff ζ a s r x) ≤
      ((Q.filter strip).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro x hx
    split_ifs with h
    · have hn := cutoff_range hζ
      have hc : 0 ≤ mobWaveCutoff ζ a s r x := by
        have hx' : x ∈ square a s := hx
        simp only [mobWaveCutoff, hx', ite_true]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hn _).1 (hn _).1) (hn _).1) (hn _).1
      linarith
    · rw [hstrip x hx h, sub_self]
  have hcard : (((Q.filter strip).card : ℕ) : ℝ) ≤ 28*r*s := by
    have h := cutoff_strip_card (r := r) a hsR
    change (Q.filter strip).card ≤ _ at h
    have hh : ((Q.filter strip).card : ℝ) ≤ 4 * (⌈6*r⌉₊ : ℝ) * s := by exact_mod_cast h
    refine hh.trans ?_
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 6*r by positivity)
    have h7 : (⌈6*r⌉₊ : ℝ) ≤ 7*r := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h7 (show 0 ≤ (s : ℝ) by positivity)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    CostTuples.square_card a hsR, Nat.cast_pow] at hsum
  linarith

theorem wave_alpha {u : ℝ} (hu : 0 ≤ u) :
    let α := (Real.sqrt (1+u))⁻¹
    0 < α ∧ α ≤ 1 ∧ α^2*(1+u) = 1 ∧ α^2*u ≤ 1 := by
  dsimp only
  have hs := Real.sqrt_pos.mpr (show 0 < 1+u by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 1+u by linarith)
  have he : (Real.sqrt (1+u))⁻¹^2*(1+u) = 1 := by
    rw [inv_pow, hsq, inv_mul_cancel₀ (by positivity)]
  refine ⟨inv_pos.mpr hs, ?_, he, ?_⟩
  · apply inv_le_one_of_one_le₀
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+u by linarith)
    simpa only [Real.sqrt_one] using h
  · nlinarith [sq_nonneg (Real.sqrt (1+u))⁻¹]

/-- The paper's two scaled profiles, with uniform counting bounds. -/
theorem trial_profiles {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y, |ζ x - ζ y| ≤ C * |x-y|)
    (a k : Site R R) {s : ℕ} (hs : 0 < s) (hsR : s < R) {r : ℝ} (hr : 1 ≤ r) :
    let Q := square a s
    let α := (Real.sqrt (1+r^2*torusSymbol k))⁻¹
    let b := fun x => (α * mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile k s x
    let c := fun x => α • mobWaveProfile k s x
    MobProfileBound Q r (4*C+1) s b ∧ MobProfileBound Q r (4*C+1) s c ∧
    (∑ x ∈ Q, ‖b x‖^2) ≤ α^2 ∧ (∑ x ∈ Q, ‖c x‖^2) = α^2 ∧
    α^2 - 28*r/s ≤ (∑ x ∈ Q, conj (b x) * c x).re := by
  dsimp only
  let Q := square a s
  let ω := torusSymbol k
  let α := (Real.sqrt (1+r^2*ω))⁻¹
  let χ := mobWaveCutoff ζ a s r
  let f := mobWaveProfile k s
  let b := fun x => (α * χ x : ℝ) • f x
  let c := fun x => α • f x
  change MobProfileBound Q r (4*C+1) s b ∧ MobProfileBound Q r (4*C+1) s c ∧
    (∑ x ∈ Q, ‖b x‖^2) ≤ α^2 ∧ (∑ x ∈ Q, ‖c x‖^2) = α^2 ∧
    α^2-28*r/s ≤ (∑ x ∈ Q, conj (b x)*c x).re
  have hω : 0 ≤ ω := by unfold ω torusSymbol; positivity
  obtain ⟨ha, ha1, haeq, hau⟩ := wave_alpha (show 0 ≤ r^2*ω by positivity)
  change 0 < α at ha
  change α ≤ 1 at ha1
  change α^2*(r^2*ω) ≤ 1 at hau
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hgrad : α*r*Real.sqrt ω ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1:ℝ))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hω, one_pow]
    linarith only [hau]
  obtain ⟨hχ, hχdiff⟩ := cutoff_bounds hζ hC hLip hsR hr0 (a := a)
  have hn (x) : ‖c x‖ = α/(s:ℝ) := by
    rw [show c x = α • f x by rfl, norm_smul, Real.norm_of_nonneg ha.le, wave_norm, div_eq_mul_inv]
  have hb (x) (hx : x ∈ Q) : ‖b x‖ ≤ α/(s:ℝ) := by
    rw [show b x = (α*χ x) • f x by rfl, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ha.le (hχ x hx).1), wave_norm]
    rw [div_eq_mul_inv]
    gcongr
    exact mul_le_of_le_one_right ha.le (hχ x hx).2
  have hc_diff (x) (i : Fin 2) : ‖c (x+step R R i) - c x‖ ≤ 1/(s*r) := by
    have hd := wave_diff k x s i
    change ‖f (x+step R R i) - f x‖ ≤ _ at hd
    rw [show c (x+step R R i) - c x = α • (f (x+step R R i) - f x) by
      dsimp [c]; ring, norm_smul, Real.norm_of_nonneg ha.le]
    apply (mul_le_mul_of_nonneg_left hd ha.le).trans
    apply (le_div_iff₀ (mul_pos hs0 hr0)).mpr
    calc
      _ = α*r*Real.sqrt ω := by change _ = α*r*Real.sqrt (torusSymbol k); field_simp
      _ ≤ 1 := hgrad
  have hc_norm (x) : (s : ℝ)*‖c x‖ ≤ 4*C+1 := by
    rw [hn, mul_div_cancel₀ _ hs0.ne']
    linarith
  refine ⟨⟨fun x hx => ?_, fun x hx i hy => ?_⟩,
    ⟨fun x _ => hc_norm x, fun x _ i _ => ?_⟩, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hb x hx) hs0.le).trans
      (by rw [mul_div_cancel₀ _ hs0.ne']; linarith)
  · let y := x+step R R i
    have he : b y - b x = χ y • (c y - c x) + (χ y - χ x) • c x := by
      dsimp [b, c]
      push_cast
      ring
    have hcut := hχdiff x hx i hy
    change |χ y - χ x| ≤ _ at hcut
    have hd : ‖b y - b x‖ ≤ 1/(s*r) + (4*C/r)*(α/s) := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ y hy).1, Real.norm_eq_abs, hn]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hχ y hy).2).trans
        (hc_diff x i)) (mul_le_mul_of_nonneg_right hcut (by positivity))
    have hh := mul_le_mul_of_nonneg_left hd (mul_nonneg hs0.le hr0.le)
    change (s : ℝ)*r*‖b y - b x‖ ≤ _
    refine hh.trans ?_
    have he' : (s : ℝ)*r*(1/(s*r)+(4*C/r)*(α/s)) = 1 + 4*C*α := by field_simp
    rw [he']
    nlinarith [mul_le_of_le_one_right (show 0 ≤ 4*C by positivity) ha1]
  · have hh := mul_le_mul_of_nonneg_left (hc_diff x i) (mul_nonneg hs0.le hr0.le)
    refine hh.trans ?_
    rw [mul_div_cancel₀ _ (mul_pos hs0 hr0).ne']
    linarith
  · calc
      _ ≤ ∑ _x ∈ Q, (α/(s:ℝ))^2 :=
        Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, CostTuples.square_card a hsR.le, Nat.cast_pow]
        field_simp
  · simp_rw [hn]
    rw [Finset.sum_const, nsmul_eq_mul, CostTuples.square_card a hsR.le, Nat.cast_pow]
    field_simp
  · have hpair (x) : conj (b x)*c x = ((α^2/(s:ℝ)^2*χ x : ℝ) : ℂ) := by
      have hf : ‖f x‖ = (s : ℝ)⁻¹ := wave_norm k x
      have hf2 := Complex.mul_conj' (f x)
      rw [hf] at hf2
      push_cast at hf2
      dsimp [b, c]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination ((α:ℂ)^2*(χ x:ℂ))*hf2
    simp_rw [hpair]
    rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]
    have hmass := cutoff_sum hζ a hs hsR.le hr
    have hmul := mul_le_mul_of_nonneg_left hmass
      (show 0 ≤ α^2/(s:ℝ)^2 by positivity)
    apply le_trans _ hmul
    have he : α^2/(s:ℝ)^2*((s:ℝ)^2-28*r*s) = α^2 - α^2*(28*r/s) := by
      field_simp
    rw [he]
    have hαsq : α^2 ≤ 1 := by nlinarith [mul_le_of_le_one_right ha.le ha1]
    nlinarith [mul_le_of_le_one_left (show 0 ≤ 28*r/s by positivity) hαsq]

end SigmaModel.MobLower
