module

public import YMFlow.M2.Proofs.Comparison.Lip
public import YMFlow.Paper.Defs.S10
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Series.Series02

/-!
# p.comparison: the part `-½⟨B, K'B⟩`

For a kernel `K` with `‖K‖_ν ≤ C` (M1 `Kern.wnorm`, rows and columns), the derivatives `quadDeriv K B`:
* `quad_tail`: the weighted sums over the tuples of diameter at least `ρ` decay like `e^{-νρ/2}`;
* `quad_lip`: at two fields which differ by at most `δ` within distance `ρ` of the first link and by at
  most `M'` elsewhere, the derivatives differ by at most `2C(δ + M' e^{-νρ})`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-- The weighted row and column sums of a kernel of finite weighted norm. -/
theorem wrowcol {K : Kern} {ν C : ℝ} (hC : 0 ≤ C) (hK : K.wnorm ν ≤ ENNReal.ofReal C) (e : Link ℤ) :
    Summable (fun f => Real.exp (ν * ldist e f) * (|K e f| + |K f e|)) ∧
      ∑' f, Real.exp (ν * ldist e f) * (|K e f| + |K f e|) ≤ 2 * C := by
  obtain ⟨h1, h1'⟩ := YMFlow.Lib.OneStep.wrow hC hK e
  obtain ⟨h2, h2'⟩ := YMFlow.Lib.Misc.wcol hC hK e
  have e2 : (fun f => Real.exp (ν * ldist f e) * |K f e|) =
      fun f => Real.exp (ν * ldist e f) * |K f e| := by
    funext f; rw [YMFlow.Lib.Series.ldist_comm f e]
  rw [e2] at h2 h2'
  have hs : Summable (fun f => Real.exp (ν * ldist e f) * (|K e f| + |K f e|)) := by
    simp_rw [mul_add]; exact h1.add h2
  refine ⟨hs, ?_⟩
  simp_rw [mul_add]
  rw [h1.tsum_add h2]
  linarith

/-- The plain row and column sums. -/
theorem rowcol {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hK : K.wnorm ν ≤ ENNReal.ofReal C)
    (e : Link ℤ) :
    Summable (fun f => |K e f| + |K f e|) ∧ ∑' f, (|K e f| + |K f e|) ≤ 2 * C := by
  obtain ⟨hs, hle⟩ := wrowcol hC hK e
  have hle' : ∀ f, |K e f| + |K f e| ≤ Real.exp (ν * ldist e f) * (|K e f| + |K f e|) :=
    fun f => le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  have hs' : Summable (fun f => |K e f| + |K f e|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle' hs
  exact ⟨hs', (hs'.tsum_le_tsum hle' hs).trans hle⟩

/-- The summand of the first derivative is dominated by the row sums times the bound of the field. -/
theorem quad_one_summable {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) (e : Link ℤ) (X : Lie N) {B : Field ℤ (Lie N)} {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) :
    Summable fun f => (K e f + K f e) * inner ℝ X (B f) := by
  have hX := norm_nonneg X
  refine Summable.of_norm_bounded (g := fun f => (|K e f| + |K f e|) * (‖X‖ * M))
    ((rowcol hν hC hK e).1.mul_right _) fun f => ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul (abs_add_le _ _) ?_ (abs_nonneg _) (by positivity)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB f) hX)

/-- **The Lipschitz bound** of the derivatives of `B ↦ ⟨B, KB⟩`. -/
theorem quad_lip {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) {B B' : Field ℤ (Lie N)} {M ρ δ M' : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M) (hδ : 0 ≤ δ) (hM' : 0 ≤ M')
    {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1)
    (hBB : ∀ (h : 0 < l) f, (ldist (es ⟨0, h⟩) f : ℝ) < ρ → ‖B f - B' f‖ ≤ δ)
    (hBM : ∀ f, ‖B f - B' f‖ ≤ M') :
    |quadDeriv K B l es Xs - quadDeriv K B' l es Xs| ≤ 2 * C * (δ + M' * Real.exp (-(ν * ρ))) := by
  have h0 : 0 ≤ 2 * C * (δ + M' * Real.exp (-(ν * ρ))) := by positivity
  match l, es, Xs, hXs, hBB with
  | 0, es, Xs, _, _ => simp [quadDeriv, h0]
  | 2, es, Xs, _, _ => simp [quadDeriv, h0]
  | (k + 3), es, Xs, _, _ => simp [quadDeriv, h0]
  | 1, es, Xs, hXs, hBB =>
    set e := es 0
    set X := Xs 0
    have hX : ‖X‖ ≤ 1 := hXs 0
    have s1 := quad_one_summable hν hC hK e X hB
    have s2 := quad_one_summable hν hC hK e X hB'
    show |(∑' f, (K e f + K f e) * inner ℝ X (B f)) - ∑' f, (K e f + K f e) * inner ℝ X (B' f)| ≤ _
    rw [← s1.tsum_sub s2]
    obtain ⟨hw, hwle⟩ := wrowcol hC hK e
    obtain ⟨hr, hrle⟩ := rowcol hν hC hK e
    have hpt : ∀ f, |(K e f + K f e) * inner ℝ X (B f) - (K e f + K f e) * inner ℝ X (B' f)| ≤
        δ * (|K e f| + |K f e|) +
          M' * Real.exp (-(ν * ρ)) * (Real.exp (ν * ldist e f) * (|K e f| + |K f e|)) := by
      intro f
      rw [← mul_sub, ← inner_sub_right, abs_mul]
      have hi : |inner ℝ X (B f - B' f)| ≤ ‖B f - B' f‖ :=
        (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (B f - B' f)])
      have ha : |K e f + K f e| ≤ |K e f| + |K f e| := abs_add_le _ _
      have hd : ‖B f - B' f‖ ≤ δ + M' * Real.exp (-(ν * ρ)) * Real.exp (ν * ldist e f) := by
        by_cases hf : (ldist e f : ℝ) < ρ
        · have := hBB one_pos f hf
          have : 0 ≤ M' * Real.exp (-(ν * ρ)) * Real.exp (ν * ldist e f) := by positivity
          linarith
        · replace hf := le_of_not_gt hf
          have h1 : 1 ≤ Real.exp (-(ν * ρ)) * Real.exp (ν * ldist e f) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
          have := hBM f
          nlinarith
      calc |K e f + K f e| * |inner ℝ X (B f - B' f)|
          ≤ (|K e f| + |K f e|) * (δ + M' * Real.exp (-(ν * ρ)) * Real.exp (ν * ldist e f)) :=
            mul_le_mul ha (hi.trans hd) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum : Summable fun f => δ * (|K e f| + |K f e|) +
        M' * Real.exp (-(ν * ρ)) * (Real.exp (ν * ldist e f) * (|K e f| + |K f e|)) :=
      (hr.mul_left _).add (hw.mul_left _)
    calc |∑' f, ((K e f + K f e) * inner ℝ X (B f) - (K e f + K f e) * inner ℝ X (B' f))|
        ≤ ∑' f, |(K e f + K f e) * inner ℝ X (B f) - (K e f + K f e) * inner ℝ X (B' f)| := by
          rw [← Real.norm_eq_abs]
          refine (norm_tsum_le_tsum_norm ?_).trans_eq rfl
          exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum
      _ ≤ ∑' f, (δ * (|K e f| + |K f e|) +
            M' * Real.exp (-(ν * ρ)) * (Real.exp (ν * ldist e f) * (|K e f| + |K f e|))) :=
          Summable.tsum_le_tsum hpt
            (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsum) hsum
      _ = δ * ∑' f, (|K e f| + |K f e|) +
            M' * Real.exp (-(ν * ρ)) * ∑' f, Real.exp (ν * ldist e f) * (|K e f| + |K f e|) := by
          rw [(hr.mul_left _).tsum_add (hw.mul_left _), hr.tsum_mul_left, hw.tsum_mul_left]
      _ ≤ δ * (2 * C) + M' * Real.exp (-(ν * ρ)) * (2 * C) := by gcongr
      _ = _ := by ring

/-- The first derivative is bounded by the row sums. -/
theorem abs_quad_le {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M)
    (hM : 0 ≤ M) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    |quadDeriv K B l es Xs| ≤ 2 * C * (M + 1) := by
  have h := quad_lip (ρ := 0) (B' := 0) (δ := 0) (M' := M) hν hC hK hB (fun _ => by simpa using hM)
    le_rfl hM es Xs hXs (fun _ f h => absurd h (not_lt.2 (Nat.cast_nonneg _)))
    (fun f => by simpa using hB f)
  have hq0 : |quadDeriv K (0 : Field ℤ (Lie N)) l es Xs| ≤ 2 * C := by
    match l with
    | 0 => simp [quadDeriv]; positivity
    | 1 => simp [quadDeriv]; positivity
    | (k + 3) => simp [quadDeriv]; positivity
    | 2 =>
      show |(K (es 0) (es 1) + K (es 1) (es 0)) * inner ℝ (Xs 0) (Xs 1)| ≤ 2 * C
      obtain ⟨hr, hrle⟩ := rowcol hν hC hK (es 0)
      have h1 : |inner ℝ (Xs 0) (Xs 1)| ≤ 1 := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [hXs 0, hXs 1, norm_nonneg (Xs 0), norm_nonneg (Xs 1)])
      have h2 : |K (es 0) (es 1)| + |K (es 1) (es 0)| ≤ ∑' f, (|K (es 0) f| + |K f (es 0)|) :=
        hr.le_tsum (es 1) (fun _ _ => by positivity)
      rw [abs_mul]
      calc |K (es 0) (es 1) + K (es 1) (es 0)| * |inner ℝ (Xs 0) (Xs 1)|
          ≤ (|K (es 0) (es 1)| + |K (es 1) (es 0)|) * 1 :=
            mul_le_mul (abs_add_le _ _) h1 (abs_nonneg _) (by positivity)
        _ ≤ 2 * C := by linarith
  have : Real.exp (-(ν * 0)) = 1 := by simp
  rw [this] at h
  have h3 := abs_sub_abs_le_abs_sub (quadDeriv K B l es Xs) (quadDeriv K 0 l es Xs)
  nlinarith

/-- The weight of a tuple of diameter at least `ρ`: `(1 + d)^D ≤ (D/κ)^D e^κ e^{2κd} e^{-κρ}`. -/
theorem far_weight_le {d ρ D κ : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (hκ : 0 < κ) (hρd : ρ ≤ d) :
    (1 + d) ^ D ≤ (D / κ) ^ D * Real.exp κ * Real.exp (2 * κ * d) * Real.exp (-(κ * ρ)) := by
  have h1 := rpow_le_exp_mul (x := 1 + d) (by linarith) hD hκ
  have h2 : Real.exp (κ * (1 + d)) ≤ Real.exp κ * Real.exp (2 * κ * d) * Real.exp (-(κ * ρ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc (1 + d) ^ D ≤ (D / κ) ^ D * Real.exp (κ * (1 + d)) := h1
    _ ≤ (D / κ) ^ D * (Real.exp κ * Real.exp (2 * κ * d) * Real.exp (-(κ * ρ))) := by gcongr
    _ = _ := by ring

/-- **The tail** of the derivatives of `B ↦ ⟨B, KB⟩`: the weighted sums over the tuples of diameter at
least `ρ ≥ 0`. -/
theorem quad_tail {K : Kern} {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M)
    (hM : 0 ≤ M) {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (e : Link ℤ) {j : ℕ} (hj : j < 3)
    (Xs : Fin (j + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j → Link ℤ,
        (if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ) then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) else 0) *
        ‖quadDeriv K B (j + 1) (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (2 * C * (M + 1) * (1 + (2 * D / ν) ^ D * Real.exp ν) *
        Real.exp (-(ν / 2 * ρ))) := by
  have hT0 : 0 ≤ 2 * C * (M + 1) * (1 + (2 * D / ν) ^ D * Real.exp ν) := by positivity
  interval_cases j
  · -- one link: the diameter is `0`
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → Link ℤ) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    have hd : tupleDiam (Fin.cons e (Fin.elim0 : Fin 0 → Link ℤ) : Fin 1 → Link ℤ) = 0 := by
      unfold tupleDiam
      refine le_antisymm (Finset.sup_le fun st _ => ?_) (Nat.zero_le _)
      obtain ⟨s, t⟩ := st
      rw [show s = t from Fin.ext (by omega)]
      exact (YMFlow.Lib.Misc.ldist_self' _).le
    rw [hd]
    split_ifs with hρ0
    · have hρ0' : ρ = 0 := le_antisymm (by simpa using hρ0) hρ
      subst hρ0'
      simp only [Nat.cast_zero, add_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_zero,
        neg_zero, Real.exp_zero, mul_one]
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_quad_le hν.le hC hK hB hM _ Xs hXs).trans ?_)
      have h1 : 1 ≤ 1 + (2 * D / ν) ^ D * Real.exp ν := by
        have : 0 ≤ (2 * D / ν) ^ D * Real.exp ν := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C * (M + 1) by positivity)]
    · simp
  · -- two links
    set κ := ν / 2 with hκ
    have hκ0 : 0 < κ := by positivity
    obtain ⟨hw, hwle⟩ := wrowcol hC hK e
    have hpt : ∀ es : Fin 1 → Link ℤ,
        (if ρ ≤ (tupleDiam (Fin.cons e es : Fin 2 → Link ℤ) : ℝ) then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin 2 → Link ℤ) : ℝ)) ^ D) else 0) *
          ‖quadDeriv K B 2 (Fin.cons e es) Xs‖ₑ ≤
        ENNReal.ofReal ((D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) *
          (Real.exp (ν * ldist e (es 0)) * (|K e (es 0)| + |K (es 0) e|))) := by
      intro es
      split_ifs with hρd
      · set d := tupleDiam (Fin.cons e es : Fin 2 → Link ℤ)
        have hdd : (d : ℝ) ≤ ldist e (es 0) := by exact_mod_cast YMFlow.Lib.OneStep.tupleDiam_two _
        have hw1 := far_weight_le (Nat.cast_nonneg d) hD hκ0 hρd
        have hq : ‖quadDeriv K B 2 (Fin.cons e es) Xs‖ ≤ |K e (es 0)| + |K (es 0) e| := by
          show ‖(K e (es 0) + K (es 0) e) * inner ℝ (Xs 0) (Xs 1)‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |inner ℝ (Xs 0) (Xs 1)| ≤ 1 := (abs_real_inner_le_norm _ _).trans
            (by nlinarith [hXs 0, hXs 1, norm_nonneg (Xs 0), norm_nonneg (Xs 1)])
          calc |K e (es 0) + K (es 0) e| * |inner ℝ (Xs 0) (Xs 1)|
              ≤ (|K e (es 0)| + |K (es 0) e|) * 1 :=
                mul_le_mul (abs_add_le _ _) h1 (abs_nonneg _) (by positivity)
            _ = _ := mul_one _
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have he : Real.exp (2 * κ * d) ≤ Real.exp (ν * ldist e (es 0)) :=
          Real.exp_le_exp.2 (by rw [hκ]; nlinarith)
        calc (1 + (d : ℝ)) ^ D * ‖quadDeriv K B 2 (Fin.cons e es) Xs‖
            ≤ ((D / κ) ^ D * Real.exp κ * Real.exp (2 * κ * d) * Real.exp (-(κ * ρ))) *
                (|K e (es 0)| + |K (es 0) e|) := mul_le_mul hw1 hq (norm_nonneg _) (by positivity)
          _ ≤ ((D / κ) ^ D * Real.exp κ * Real.exp (ν * ldist e (es 0)) * Real.exp (-(κ * ρ))) *
                (|K e (es 0)| + |K (es 0) e|) := by gcongr
          _ = _ := by ring
      · rw [zero_mul]; exact zero_le
    refine (ENNReal.tsum_le_tsum hpt).trans ?_
    refine (le_of_eq ((Equiv.funUnique (Fin 1) (Link ℤ)).tsum_eq (fun f => ENNReal.ofReal
      ((D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) *
        (Real.exp (ν * ldist e f) * (|K e f| + |K f e|)))))).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun f => by positivity) (hw.mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have hDk : (D / κ) ^ D * Real.exp κ ≤ (2 * D / ν) ^ D * Real.exp ν := by
      have : D / κ = 2 * D / ν := by rw [hκ]; field_simp
      rw [this]
      gcongr
      rw [hκ]; linarith
    have hM1 : 1 ≤ M + 1 := by linarith
    have hP : 0 ≤ (2 * D / ν) ^ D * Real.exp ν := by positivity
    have hS := hwle
    have hS0 : 0 ≤ ∑' f, Real.exp (ν * ldist e f) * (|K e f| + |K f e|) :=
      tsum_nonneg fun f => by positivity
    have hE0 : 0 ≤ Real.exp (-(κ * ρ)) := (Real.exp_pos _).le
    have hA0 : 0 ≤ (D / κ) ^ D * Real.exp κ := by positivity
    have step1 : (D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) *
          ∑' f, Real.exp (ν * ldist e f) * (|K e f| + |K f e|) ≤
        ((1 + (2 * D / ν) ^ D * Real.exp ν) * Real.exp (-(κ * ρ))) * (2 * C) := by
      have h1 : (D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) ≤
          (1 + (2 * D / ν) ^ D * Real.exp ν) * Real.exp (-(κ * ρ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hE0
      exact mul_le_mul h1 hS hS0 (by positivity)
    refine step1.trans ?_
    rw [hκ]
    have hX : 0 ≤ 2 * C * (1 + (2 * D / ν) ^ D * Real.exp ν) * Real.exp (-(ν / 2 * ρ)) := by
      positivity
    nlinarith
  · -- three links: the derivative vanishes
    simp [quadDeriv]

end YMFlow.M2.Proofs.Comparison
