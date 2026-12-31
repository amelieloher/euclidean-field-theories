module

public import YMFlow.M3.Proofs.Generator.DSum1

/-!
# l.generator, helper: the limit of the truncated convolutions

`cvt o F G x = Σ_z G(z+o) F(x-(z+o))` over `z ∈ ℤ⁴`. For two families of symbols `f`, `g` of the orders `e₁`, `e₂` the
convolutions of the truncations `ct L · f`, `ct L · g` converge on the coset `ℤ⁴ + o + o'` as `L → ∞` if
`S = e₁ + e₂ + 4 < 0`, and after the subtraction of affine functions if `S = 1`; the limit is a family of symbols of the
order `S`, and the truncated sums are dominated.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology
open Filter

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- The convolution over the coset `ℤ⁴ + o`. -/
def cvt (o : Dir → ℝ) (F G : (Dir → ℝ) → ℝ) (x : Dir → ℝ) : ℝ := ∑' z : Pt ℤ, G (ptR z + o) * F (x - (ptR z + o))

theorem cvt_eq_sum {o : Dir → ℝ} (ho : ‖o‖ ≤ 1) (F : (Dir → ℝ) → ℝ) {G : (Dir → ℝ) → ℝ} {l : ℕ}
    (hG : ∀ x, 2 * 2 ^ l ≤ ‖x‖ → G x = 0) (x : Dir → ℝ) :
    cvt o F G x = ∑ z ∈ Bx l, G (ptR z + o) * F (x - (ptR z + o)) := by
  refine tsum_eq_sum fun z hz => ?_
  rw [hG _ (le_of_not_ge fun h => hz (mem_Bx_of ho h)), zero_mul]

theorem cvt_summable {o : Dir → ℝ} (ho : ‖o‖ ≤ 1) (F : (Dir → ℝ) → ℝ) {G : (Dir → ℝ) → ℝ} {l : ℕ}
    (hG : ∀ x, 2 * 2 ^ l ≤ ‖x‖ → G x = 0) (x : Dir → ℝ) :
    Summable fun z : Pt ℤ => G (ptR z + o) * F (x - (ptR z + o)) :=
  summable_of_ne_finset_zero (s := Bx l) fun z hz => by
    rw [hG _ (le_of_not_ge fun h => hz (mem_Bx_of ho h)), zero_mul]

theorem ptR_sub' (a b : Pt ℤ) : ptR (a - b) = ptR a - ptR b := by
  funext i; simp [ptR]

/-- The convolution is commutative on the coset of the two offsets. -/
theorem cvt_comm (o o' : Dir → ℝ) (F G : (Dir → ℝ) → ℝ) (v : Pt ℤ) :
    cvt o' G F (ptR v + (o + o')) = cvt o F G (ptR v + (o + o')) := by
  unfold cvt
  rw [← (Equiv.subLeft v).tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : ptR ((Equiv.subLeft v) z) = ptR v - ptR z := ptR_sub' v z
  rw [e1, mul_comm]
  congr 2 <;> abel

/-- The truncated family. -/
def tr {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) : ℝ := ct l x * f i x

/-- The truncation at the scale below. -/
def trp {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) : ℕ → (Dir → ℝ) → ℝ
  | 0 => fun _ => 0
  | l + 1 => tr f i l

theorem trp_eq {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) : trp f i l x = pct l x * f i x := by
  cases l with
  | zero => exact (zero_mul _).symm
  | succ l => rfl

theorem tr_zero {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) (h : 2 * 2 ^ l ≤ ‖x‖) :
    tr f i l x = 0 := by rw [tr, ct_zero h, zero_mul]

theorem trp_zero {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) (h : 2 * 2 ^ l ≤ ‖x‖) :
    trp f i l x = 0 := by rw [trp_eq, pct_zero h, zero_mul]

theorem dct_mul {ι : Type} (f : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) :
    dct l x * f i x = tr f i l x - trp f i l x := by rw [trp_eq, tr, dct, sub_mul]

variable {ι : Type} {ℓ : ι → ℝ} {f g : ι → (Dir → ℝ) → ℝ} {o o' : ι → Dir → ℝ}

/-- The dyadic piece of the convolution. -/
def pc (o o' : ι → Dir → ℝ) (f g : ι → (Dir → ℝ) → ℝ) (p : ι × ℕ) (x : Dir → ℝ) : ℝ :=
  (∑ z ∈ Bx p.2, ct p.2 (ptR z + o p.1) * g p.1 (ptR z + o p.1) *
      (dct p.2 (x - (ptR z + o p.1)) * f p.1 (x - (ptR z + o p.1)))) +
    ∑ z ∈ Bx p.2, pct p.2 (ptR z + o' p.1) * f p.1 (ptR z + o' p.1) *
      (dct p.2 (x - (ptR z + o' p.1)) * g p.1 (x - (ptR z + o' p.1)))

/-- On the coset the dyadic piece is the difference of the truncated convolutions of two scales. -/
theorem pc_eq (ho : ∀ i, ‖o i‖ ≤ 1) (ho' : ∀ i, ‖o' i‖ ≤ 1) (i : ι) (l : ℕ) (v : Pt ℤ) :
    pc o o' f g (i, l) (ptR v + (o i + o' i)) =
      cvt (o i) (tr f i l) (tr g i l) (ptR v + (o i + o' i)) -
        cvt (o i) (trp f i l) (trp g i l) (ptR v + (o i + o' i)) := by
  set x := ptR v + (o i + o' i) with hx
  have e1 : ∑ z ∈ Bx l, pct l (ptR z + o' i) * f i (ptR z + o' i) *
      (dct l (x - (ptR z + o' i)) * g i (x - (ptR z + o' i))) =
      cvt (o i) (trp f i l) (fun y => tr g i l y - trp g i l y) x := by
    rw [hx, ← cvt_comm (o i) (o' i) (trp f i l) (fun y => tr g i l y - trp g i l y) v,
      cvt_eq_sum (ho' i) _ (trp_zero f i l)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← trp_eq, dct_mul]
  have e2 : ∑ z ∈ Bx l, ct l (ptR z + o i) * g i (ptR z + o i) *
      (dct l (x - (ptR z + o i)) * f i (x - (ptR z + o i))) =
      cvt (o i) (fun y => tr f i l y - trp f i l y) (tr g i l) x := by
    rw [cvt_eq_sum (ho i) _ (tr_zero g i l)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dct_mul]; rfl
  show _ + _ = _
  dsimp only
  rw [e1, e2]
  unfold cvt
  have s1 := cvt_summable (ho i) (tr f i l) (tr_zero g i l) x
  have s2 := cvt_summable (ho i) (trp f i l) (tr_zero g i l) x
  have s3 := cvt_summable (ho i) (trp f i l) (trp_zero g i l) x
  have e3 : ∀ z : Pt ℤ, tr g i l (ptR z + o i) * (tr f i l (x - (ptR z + o i)) - trp f i l (x - (ptR z + o i))) =
      tr g i l (ptR z + o i) * tr f i l (x - (ptR z + o i)) -
        tr g i l (ptR z + o i) * trp f i l (x - (ptR z + o i)) := fun z => mul_sub _ _ _
  have e4 : ∀ z : Pt ℤ, (tr g i l (ptR z + o i) - trp g i l (ptR z + o i)) * trp f i l (x - (ptR z + o i)) =
      tr g i l (ptR z + o i) * trp f i l (x - (ptR z + o i)) -
        trp g i l (ptR z + o i) * trp f i l (x - (ptR z + o i)) := fun z => sub_mul _ _ _
  simp only [e3, e4]
  rw [s1.tsum_sub s2, s2.tsum_sub s3]
  ring

/-- The partial sums of the dyadic pieces are the truncated convolutions. -/
theorem sum_pc (ho : ∀ i, ‖o i‖ ≤ 1) (ho' : ∀ i, ‖o' i‖ ≤ 1) (i : ι) (L : ℕ) (v : Pt ℤ) :
    ∑ l ∈ Finset.range (L + 1), pc o o' f g (i, l) (ptR v + (o i + o' i)) =
      cvt (o i) (tr f i L) (tr g i L) (ptR v + (o i + o' i)) := by
  have h0 : cvt (o i) (trp f i 0) (trp g i 0) (ptR v + (o i + o' i)) = 0 := by
    simp [cvt, trp]
  induction L with
  | zero => rw [zero_add, Finset.sum_range_one, pc_eq ho ho', h0, sub_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pc_eq ho ho']
    show _ + (_ - cvt (o i) (tr f i L) (tr g i L) _) = _
    ring

/-- The dyadic pieces form a dyadic family. -/
theorem dy_pc (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {e₁ e₂ : ℝ} {c : ℕ} (hf : Sym ℓ e₁ c f) (hg : Sym ℓ e₂ c g)
    (hF : Cv ℓ e₁ (c + 1) o' (fun p x => pct p.2 x * f p.1 x))
    (hG : Cv ℓ e₂ (c + 1) o (fun p x => ct p.2 x * g p.1 x)) :
    Dy ℓ (e₁ + e₂ + 4) (c + 1 + c) (pc o o' f g) := by
  have hsd : ∀ {h : ι → (Dir → ℝ) → ℝ}, (∀ i, ContDiff ℝ ∞ (h i)) → ∀ p : ι × ℕ,
      ContDiff ℝ ∞ (fun x => dct p.2 x * h p.1 x) := fun hh p => ((sym_dct ℓ).smooth p).mul (hh p.1)
  have hdz : ∀ (h : ι → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ), 2 * 2 ^ l ≤ ‖x‖ → dct l x * h i x = 0 :=
    fun h i l x hx => by rw [dct, ct_zero hx, pct_zero hx, sub_zero, zero_mul]
  have h1 := hG.dy (s₂ := e₁) (fun i l x hx => by rw [ct_zero hx, zero_mul]) (hsd hf.smooth) (hdz f)
    (fun q => hf.sb_dct hℓ q) hℓ
  have h2 := hF.dy (s₂ := e₂) (fun i l x hx => by rw [pct_zero hx, zero_mul]) (hsd hg.smooth) (hdz g)
    (fun q => hg.sb_dct hℓ q) hℓ
  rw [add_comm e₂ e₁] at h1
  exact h1.add h2

/-- **The limit of the truncated convolutions.** -/
theorem conv_lim (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (ho : ∀ i, ‖o i‖ ≤ 1) (ho' : ∀ i, ‖o' i‖ ≤ 1) {e₁ e₂ : ℝ} {c : ℕ}
    (hf : Sym ℓ e₁ c f) (hg : Sym ℓ e₂ c g) (hF : Cv ℓ e₁ (c + 1) o' (fun p x => pct p.2 x * f p.1 x))
    (hG : Cv ℓ e₂ (c + 1) o (fun p x => ct p.2 x * g p.1 x)) (hS : e₁ + e₂ + 4 < 0 ∨ e₁ + e₂ + 4 = 1) :
    ∃ m : ι → (Dir → ℝ) → ℝ, Sym ℓ (e₁ + e₂ + 4) (c + 1 + c + 1) m ∧
      ∃ (A : ι → ℕ → ℝ) (B : ι → ℕ → (Dir → ℝ) →L[ℝ] ℝ), (e₁ + e₂ + 4 < 0 → A = 0 ∧ B = 0) ∧
        (∀ i (v : Pt ℤ), Tendsto (fun L => cvt (o i) (tr f i L) (tr g i L) (ptR v + (o i + o' i)) -
          (A i L + B i L (ptR v + (o i + o' i)))) atTop (𝓝 (m i (ptR v + (o i + o' i))))) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ i (v : Pt ℤ) (L : ℕ), |cvt (o i) (tr f i L) (tr g i L) (ptR v + (o i + o' i)) -
          (A i L + B i L (ptR v + (o i + o' i)))| ≤ K * (1 + ‖ptR v + (o i + o' i)‖) ^ (e₁ + e₂ + 4) *
            Lg (ℓ i) (1 + ‖ptR v + (o i + o' i)‖) ^ (c + 1 + c + 1) := by
  have hdy := dy_pc hℓ hf hg hF hG
  rcases hS with hS | hS
  · obtain ⟨h1, K, hK, h2⟩ := hdy.sum_neg hℓ hS
    refine ⟨_, h1.mono hℓ le_rfl (Nat.le_succ _), 0, 0, fun _ => ⟨rfl, rfl⟩, fun i v => ?_, K, hK, fun i v L => ?_⟩
    · have h3 := (h2 i (ptR v + (o i + o' i))).1.of_abs.hasSum.tendsto_sum_nat
      refine ((tendsto_add_atTop_iff_nat 1).2 h3).congr fun L => ?_
      rw [sum_pc ho ho']; simp
    · obtain ⟨h3, h4⟩ := h2 i (ptR v + (o i + o' i))
      have e0 : cvt (o i) (tr f i L) (tr g i L) (ptR v + (o i + o' i)) -
          ((0 : ι → ℕ → ℝ) i L + (0 : ι → ℕ → (Dir → ℝ) →L[ℝ] ℝ) i L (ptR v + (o i + o' i))) =
          ∑ l ∈ Finset.range (L + 1), pc o o' f g (i, l) (ptR v + (o i + o' i)) := by
        rw [sum_pc ho ho']; simp
      rw [e0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((h3.sum_le_tsum _ fun _ _ => abs_nonneg _).trans (h4.trans ?_))
      have := one_le_Lg (hℓ i) (by positivity : 0 ≤ 1 + ‖ptR v + (o i + o' i)‖)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (Nat.le_succ _)) (by positivity)
  · rw [hS] at hdy ⊢
    obtain ⟨h1, K, hK, h2⟩ := hdy.sum_one hℓ
    have e0 : ∀ (i : ι) (L : ℕ) (v : Pt ℤ), cvt (o i) (tr f i L) (tr g i L) (ptR v + (o i + o' i)) -
        ((∑ l ∈ Finset.range (L + 1), pc o o' f g (i, l) 0) +
          (∑ l ∈ Finset.range (L + 1), fderiv ℝ (pc o o' f g (i, l)) 0) (ptR v + (o i + o' i))) =
        ∑ l ∈ Finset.range (L + 1), tp1 (pc o o' f g) i l (ptR v + (o i + o' i)) := fun i L v => by
      simp only [tp1, ta]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_pc ho ho', _root_.sum_apply]
    refine ⟨_, h1, fun i L => ∑ l ∈ Finset.range (L + 1), pc o o' f g (i, l) 0,
      fun i L => ∑ l ∈ Finset.range (L + 1), fderiv ℝ (pc o o' f g (i, l)) 0, fun h => absurd h (by norm_num),
      fun i v => ?_, K, hK, fun i v L => ?_⟩
    · have h3 := (h2 i (ptR v + (o i + o' i))).1.of_abs.hasSum.tendsto_sum_nat
      refine ((tendsto_add_atTop_iff_nat 1).2 h3).congr fun L => ?_
      exact (e0 i L v).symm
    · obtain ⟨h3, h4⟩ := h2 i (ptR v + (o i + o' i))
      rw [e0]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((h3.sum_le_tsum _ fun _ _ => abs_nonneg _).trans h4)

end YMFlow.M3.Proofs.Generator
