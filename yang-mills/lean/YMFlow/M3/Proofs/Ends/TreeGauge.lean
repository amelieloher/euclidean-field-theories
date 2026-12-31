module

public import Mathlib.Algebra.Order.Chebyshev
public import YMFlow.Paper.Defs.AppB
public import YMFlow.M1.Defs.GaussStep

/-!
# l.ends, helper: the tree gauge is bounded on square summable fields

If `φ` vanishes on `bℤ⁴` and its gradient on the links of `𝒯` is at most `|B|`, then `|φ(x)|` is at most `4b` times the sum
of `|B|` over the links that start in the cell of `x` below `x` (`norm_le_box`), so `Σ_x |φ(x)|² ≤ C Σ_e |B_e|²` with `C`
depending on `b` only (`sum_sq_le`). For `A` zero on `𝒯` and `B = A - ∇φ` this gives `Σ|A|² ≤ C Σ|B|²`
(`tree_gauge_bound`): the gap of x.joint (6) on the range of `Π` is a gap in the tree gauge.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow

variable {V : Type} [NormedAddCommGroup V] {b : ℕ}

private theorem emod_pred {b : ℕ} (hb : 0 < b) {m : ℤ} (hm : m % (b : ℤ) ≠ 0) :
    (m - 1) % (b : ℤ) = m % (b : ℤ) - 1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_nonneg m hb'.ne'
  have h2 := Int.emod_lt_of_pos m hb'
  have h3 := Int.emod_add_mul_ediv m b
  have h4 : m - 1 = (m % (b : ℤ) - 1) + b * (m / b) := by linarith
  rw [h4, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The descent along the tree to the corner of the cell. -/
private theorem descent (hb : 0 < b) (φ : Pt ℤ → V) (B : Link ℤ → V) (h0 : ∀ x, InCoarseZ b x → φ x = 0)
    (ht : ∀ e, inTree b e → ‖φ e.tgt - φ e.1‖ ≤ ‖B e‖) {M : ℝ} :
    ∀ (n : ℕ) (x : Pt ℤ), ∑ l, (x l % (b : ℤ)).toNat = n →
      (∀ e : Link ℤ, (∀ l, 0 ≤ x l - e.1 l ∧ x l - e.1 l ≤ x l % (b : ℤ)) → ‖B e‖ ≤ M) → ‖φ x‖ ≤ n * M := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  intro n
  induction n with
  | zero =>
    intro x hx _
    have h : InCoarseZ b x := fun i => by
      have h1 := (Finset.sum_eq_zero_iff.1 hx) i (Finset.mem_univ i)
      have h2 := Int.emod_nonneg (x i) hb'.ne'
      exact Int.dvd_of_emod_eq_zero (by omega)
    simp [h0 x h]
  | succ n ih =>
    intro x hx hM
    -- the last coordinate which is not a multiple of `b`
    have hne : (Finset.univ.filter fun l : Dir => x l % (b : ℤ) ≠ 0).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      have : ∑ l, (x l % (b : ℤ)).toNat = 0 := Finset.sum_eq_zero fun l hl => by
        have := not_not.1 (hc hl); rw [this]; rfl
      omega
    set i := (Finset.univ.filter fun l : Dir => x l % (b : ℤ) ≠ 0).max' hne with hi
    have hi0 : x i % (b : ℤ) ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hlast : ∀ l, i < l → x l % (b : ℤ) = 0 := fun l hl => by
      by_contra hc
      exact absurd (Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hc⟩)) (not_le.2 hl)
    set y : Pt ℤ := x - unit i with hy
    have hyi : y i = x i - 1 := by simp [hy, unit]
    have hyl : ∀ l, l ≠ i → y l = x l := fun l hl => by simp [hy, unit, hl]
    have hmi : y i % (b : ℤ) = x i % (b : ℤ) - 1 := by rw [hyi]; exact emod_pred hb hi0
    have hpos := Int.emod_nonneg (x i) hb'.ne'
    have hlt := Int.emod_lt_of_pos (x i) hb'
    have htree : inTree b (y, i) := by
      refine ⟨?_, fun l hl => ?_⟩
      · show y i % (b : ℤ) + 1 < b
        omega
      · show y l % (b : ℤ) = 0
        rw [hyl l hl.ne']; exact hlast l hl
    have htgt : Link.tgt ((y, i) : Link ℤ) = x := by simp [Link.tgt, hy]
    have hsum : ∑ l, (y l % (b : ℤ)).toNat = n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx ⊢
      have : ∑ l ∈ Finset.univ.erase i, (y l % (b : ℤ)).toNat = ∑ l ∈ Finset.univ.erase i, (x l % (b : ℤ)).toNat :=
        Finset.sum_congr rfl fun l hl => by rw [hyl l (Finset.ne_of_mem_erase hl)]
      rw [this, hmi]; omega
    have h1 := ih y hsum fun e he => hM e fun l => by
      have := he l
      by_cases hl : l = i
      · subst hl; rw [hmi, hyi] at this; omega
      · rw [hyl l hl] at this; exact this
    have h2 : ‖B (y, i)‖ ≤ M := hM _ fun l => by
      show 0 ≤ x l - y l ∧ x l - y l ≤ x l % (b : ℤ)
      by_cases hl : l = i
      · rw [hl, hyi]; omega
      · rw [hyl l hl]; have := Int.emod_nonneg (x l) hb'.ne'; omega
    have h3 := ht _ htree
    rw [htgt] at h3
    have h4 : φ x = (φ x - φ y) + φ y := by abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    push_cast
    have h5 : ‖φ x - φ y‖ ≤ ‖B (y, i)‖ := h3
    linarith

/-- The displacements in a cell. -/
private def cellBox (b : ℕ) : Finset (Pt ℤ × Dir) := (Fintype.piFinset fun _ => Finset.Ico 0 (b : ℤ)) ×ˢ Finset.univ

/-- **`φ` is bounded by the links of its cell.** -/
private theorem norm_le_box (hb : 0 < b) (φ : Pt ℤ → V) (B : Link ℤ → V) (h0 : ∀ x, InCoarseZ b x → φ x = 0)
    (ht : ∀ e, inTree b e → ‖φ e.tgt - φ e.1‖ ≤ ‖B e‖) (x : Pt ℤ) :
    ‖φ x‖ ≤ 4 * b * ∑ d ∈ cellBox b, ‖B (x - d.1, d.2)‖ := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hS : 0 ≤ ∑ d ∈ cellBox b, ‖B (x - d.1, d.2)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (descent hb φ B h0 ht _ x rfl fun e he => ?_).trans (mul_le_mul_of_nonneg_right ?_ hS)
  · have hm : ((x - e.1, e.2) : Pt ℤ × Dir) ∈ cellBox b := by
      simp only [cellBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_univ, and_true]
      intro l
      have h1 := he l
      have h2 := Int.emod_lt_of_pos (x l) hb'
      simp only [Pi.sub_apply]
      omega
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun d : Pt ℤ × Dir => ‖B (x - d.1, d.2)‖)
      (fun _ _ => norm_nonneg _) hm)
    simp
  · have h : ∑ l : Dir, (x l % (b : ℤ)).toNat ≤ ∑ _l : Dir, b := Finset.sum_le_sum fun l _ => by
      have h1 := Int.emod_lt_of_pos (x l) hb'
      omega
    have h' : ∑ _l : Dir, b = 4 * b := by simp [Finset.sum_const, Finset.card_univ]
    rw [h'] at h
    exact_mod_cast h

/-- The constant of the tree gauge. -/
private def Ctree (b : ℕ) : ℝ := (4 * b) ^ 2 * ((cellBox b).card * (cellBox b).card)

private theorem sum_sq_le (hb : 0 < b) (φ : Pt ℤ → V) (B : Link ℤ → V) (h0 : ∀ x, InCoarseZ b x → φ x = 0)
    (ht : ∀ e, inTree b e → ‖φ e.tgt - φ e.1‖ ≤ ‖B e‖) (hB : Summable fun e => ‖B e‖ ^ 2) (S : Finset (Pt ℤ)) :
    ∑ x ∈ S, ‖φ x‖ ^ 2 ≤ Ctree b * ∑' e, ‖B e‖ ^ 2 := by
  have h1 : ∀ x, ‖φ x‖ ^ 2 ≤ (4 * b) ^ 2 * ((cellBox b).card * ∑ d ∈ cellBox b, ‖B (x - d.1, d.2)‖ ^ 2) := fun x => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_box hb φ B h0 ht x) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
  have h2 : ∀ d ∈ cellBox b, ∑ x ∈ S, ‖B (x - d.1, d.2)‖ ^ 2 ≤ ∑' e, ‖B e‖ ^ 2 := fun d _ => by
    have hinj : Function.Injective fun x : Pt ℤ => ((x - d.1, d.2) : Link ℤ) := fun x y h =>
      sub_left_injective (Prod.ext_iff.1 h).1
    have h3 := Finset.sum_map S ⟨_, hinj⟩ fun e => ‖B e‖ ^ 2
    simp only [Function.Embedding.coeFn_mk] at h3
    rw [← h3]
    exact hB.sum_le_tsum _ fun _ _ => by positivity
  calc ∑ x ∈ S, ‖φ x‖ ^ 2
      ≤ ∑ x ∈ S, (4 * b) ^ 2 * ((cellBox b).card * ∑ d ∈ cellBox b, ‖B (x - d.1, d.2)‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (4 * b) ^ 2 * ((cellBox b).card * ∑ d ∈ cellBox b, ∑ x ∈ S, ‖B (x - d.1, d.2)‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (4 * b) ^ 2 * ((cellBox b).card * ∑ _d ∈ cellBox b, ∑' e, ‖B e‖ ^ 2) := by
        gcongr with d hd; exact h2 d hd
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Ctree]; ring

/-- **The tree gauge is bounded**: if `A` vanishes on `𝒯` and `φ` on `bℤ⁴`, then `Σ|A|² ≤ C Σ|A - ∇φ|²` with `C`
depending on `b` only. -/
theorem tree_gauge_bound (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧ ∀ (A : Link ℤ → V) (φ : Pt ℤ → V) (s : Finset (Link ℤ)),
    (∀ e, inTree b e → A e = 0) → (∀ x, InCoarseZ b x → φ x = 0) →
    (Summable fun e : Link ℤ => ‖A e - (φ e.tgt - φ e.1)‖ ^ 2) →
      ∑ e ∈ s, ‖A e‖ ^ 2 ≤ C * ∑' e : Link ℤ, ‖A e - (φ e.tgt - φ e.1)‖ ^ 2 := by
  classical
  have hC : 0 ≤ Ctree b := by unfold Ctree; positivity
  refine ⟨3 + 24 * Ctree b, by positivity, fun A φ s hA h0 hB => ?_⟩
  set B : Link ℤ → V := fun e => A e - (φ e.tgt - φ e.1) with hBd
  have ht : ∀ e, inTree b e → ‖φ e.tgt - φ e.1‖ ≤ ‖B e‖ := fun e he => by
    simp only [hBd, hA e he, zero_sub, norm_neg, le_refl]
  have key := sum_sq_le hb φ B h0 ht hB
  have h1 : ∀ e, ‖A e‖ ^ 2 ≤ 3 * ‖B e‖ ^ 2 + 3 * ‖φ e.tgt‖ ^ 2 + 3 * ‖φ e.1‖ ^ 2 := fun e => by
    have h : A e = B e + φ e.tgt - φ e.1 := by simp only [hBd]; abel
    have h2 : ‖A e‖ ≤ ‖B e‖ + ‖φ e.tgt‖ + ‖φ e.1‖ := by
      rw [h]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    nlinarith [norm_nonneg (A e), norm_nonneg (B e), norm_nonneg (φ e.tgt), norm_nonneg (φ e.1),
      sq_nonneg (‖B e‖ - ‖φ e.tgt‖), sq_nonneg (‖B e‖ - ‖φ e.1‖), sq_nonneg (‖φ e.tgt‖ - ‖φ e.1‖)]
  have hpt : ∀ g : Link ℤ → Pt ℤ, (∀ i : Dir, Function.Injective fun x => g (x, i)) →
      ∑ e ∈ s, ‖φ (g e)‖ ^ 2 ≤ 4 * (Ctree b * ∑' e, ‖B e‖ ^ 2) := fun g hg => by
    have h3 : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset Dir) := fun e he =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (Ctree b * ∑' e, ‖B e‖ ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
    · have h4 := Finset.sum_map (s.image Prod.fst) ⟨_, hg i⟩ fun x => ‖φ x‖ ^ 2
      simp only [Function.Embedding.coeFn_mk] at h4
      rw [← h4]; exact key _
    · simp [Finset.card_univ, nsmul_eq_mul]
  have h5 := hpt (fun e => e.tgt) fun i x y h => by simpa [Link.tgt] using h
  have h6 := hpt (fun e => e.1) fun i x y h => h
  have h7 : ∑ e ∈ s, ‖B e‖ ^ 2 ≤ ∑' e, ‖B e‖ ^ 2 := hB.sum_le_tsum _ fun _ _ => by positivity
  calc ∑ e ∈ s, ‖A e‖ ^ 2 ≤ ∑ e ∈ s, (3 * ‖B e‖ ^ 2 + 3 * ‖φ e.tgt‖ ^ 2 + 3 * ‖φ e.1‖ ^ 2) :=
        Finset.sum_le_sum fun e _ => h1 e
    _ = 3 * ∑ e ∈ s, ‖B e‖ ^ 2 + 3 * ∑ e ∈ s, ‖φ e.tgt‖ ^ 2 + 3 * ∑ e ∈ s, ‖φ e.1‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

end YMFlow.M3.Proofs.Ends
