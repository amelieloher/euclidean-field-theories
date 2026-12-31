module

public import YMFlow.M1.Proofs.Fluctuation.Base
public import Mathlib.Algebra.Order.Chebyshev
import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc03
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Taylor.Taylor10

/-!
# Step 1: `‖A‖² ≤ C(‖curl A‖² + ‖T̄A‖²)` on `ℓ²_𝒯` (helper of Fluctuation)

For finitely supported fields vanishing on the tree, from the local identity of `Base`, translated
to every cell, summed over the links.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## The identity at every link -/

/-- The coarse link `(⌊x/b⌋, i)` of the fine link `(x,i)`. -/
def clink (b : ℕ) (e : Link ℤ) : Link ℤ := (Lib.Misc.cellOf b e.1, e.2)

theorem inCell_res (b : ℕ) (hb : 1 ≤ b) (x : Pt ℤ) : Lib.Taylor.InCell b (x - coarseZ b (Lib.Misc.cellOf b x)) := by
  intro l
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  simp only [Pi.sub_apply, coarseZ, Lib.Misc.cellOf]
  have h1 := Int.emod_nonneg (x l) hb'.ne'
  have h2 := Int.emod_lt_of_pos (x l) hb'
  have h3 := Int.emod_def (x l) (b : ℤ)
  constructor <;> omega

theorem curl_shift (A : Field ℤ ℝ) (v : Pt ℤ) (q : Plaq ℤ) :
    curl (fun g : Link ℤ => A (g.1 + v, g.2)) q = curl A (q.1 + v, q.2) := by
  simp only [curl]
  rw [add_right_comm q.1 v, add_right_comm q.1 v]

theorem mem_cellFin {b : ℕ} {r : Pt ℤ} (h : Lib.Taylor.InCell b r) : r ∈ Lib.Misc.boxN b :=
  Fintype.mem_piFinset.2 fun l => Finset.mem_Ico.2 (h l)

/-- The identity at every link, with the coefficients of the residue. -/
theorem link_identity (p : BlockParams) (hb : 1 ≤ p.b)
    (G : Pt ℤ → Dir → Plaq ℤ → ℝ)
    (hG : ∀ r, Lib.Taylor.InCell p.b r → ∀ i, ∀ A : Field ℤ ℝ, (∀ e, inTree p.b e → A e = 0) →
      A (r, i) = ∑ q ∈ plaqBox (Rb p + 1), G r i q * curl A q +
        (if r i + 1 < p.b then 0 else p.Tb A ((0 : Pt ℤ), i)))
    (A : Field ℤ ℝ) (hA : ∀ e, inTree p.b e → A e = 0) (e : Link ℤ) :
    ∃ t : ℝ, (t = 0 ∨ t = p.Tb A (clink p.b e)) ∧
      A e = ∑ q ∈ plaqBox (Rb p + 1),
        G (e.1 - coarseZ p.b (Lib.Misc.cellOf p.b e.1)) e.2 q *
          curl A (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2) + t := by
  set y := Lib.Misc.cellOf p.b e.1
  set r := e.1 - coarseZ p.b y
  have hr : Lib.Taylor.InCell p.b r := inCell_res p.b hb e.1
  set A' : Field ℤ ℝ := fun g => A (g.1 + coarseZ p.b y, g.2)
  have hA' : ∀ g, inTree p.b g → A' g = 0 := fun g hg => hA _ ((Lib.Graphs.inTree_shift p.b g y).2 hg)
  have h := hG r hr e.2 A' hA'
  have he : A' (r, e.2) = A e := by simp [A', r]
  rw [he] at h
  simp only [A', curl_shift] at h
  refine ⟨if r e.2 + 1 < p.b then 0 else p.Tb A' ((0 : Pt ℤ), e.2), ?_, h⟩
  split_ifs
  · exact Or.inl rfl
  · right
    have := Lib.Resolvent.Tb_shift p A ((0 : Pt ℤ), e.2) y
    simp only [zero_add] at this
    rw [clink, this]

/-! ## Summation -/

theorem sum_comp_le {α β : Type} [DecidableEq α] (s : Finset β) (g : β → α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (M : ℕ) (hcard : ∀ a, (s.filter fun x => g x = a).card ≤ M) :
    ∑ x ∈ s, f (g x) ≤ M * ∑ a ∈ s.image g, f a := by
  classical
  rw [Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard a) (hf a)

theorem fiber_card (b : ℕ) (hb : 1 ≤ b) (E : Finset (Link ℤ)) (y : Pt ℤ) :
    (E.filter fun e => Lib.Misc.cellOf b e.1 = y).card ≤ 4 * b ^ 4 := by
  classical
  have hsub : (E.filter fun e => Lib.Misc.cellOf b e.1 = y) ⊆
      ((Lib.Misc.boxN b).image fun r => r + coarseZ b y) ×ˢ (Finset.univ : Finset Dir) := by
    intro e he
    have hy := (Finset.mem_filter.1 he).2
    refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨e.1 - coarseZ b (Lib.Misc.cellOf b e.1),
      mem_cellFin (inCell_res b hb e.1), ?_⟩, Finset.mem_univ _⟩
    rw [hy]; abel
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h1 : ((Lib.Misc.boxN b).image fun r => r + coarseZ b y).card ≤ b ^ 4 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [Lib.Misc.boxN, Fintype.card_piFinset]
  calc ((Lib.Misc.boxN b).image fun r => r + coarseZ b y).card * 4 ≤ b ^ 4 * 4 :=
        Nat.mul_le_mul_right 4 h1
    _ = 4 * b ^ 4 := by ring

/-- **Step 1** for finitely supported fields vanishing on the tree. -/
theorem coercive_fin (p : BlockParams) (hg : TbGrad p) (hcyc : Cycles.For ℝ) (hb : 1 ≤ p.b) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ A : Link ℤ →₀ ℝ, (∀ e, inTree p.b e → A e = 0) →
      ∑ e ∈ A.support, A e ^ 2 ≤
        C0 * (curlSq A + ∑ f ∈ A.support.image (clink p.b), p.Tb A f ^ 2) := by
  classical
  choose G hG using fun r (hr : Lib.Taylor.InCell p.b r) i => base_identity p hg hcyc hr i
  set G' : Pt ℤ → Dir → Plaq ℤ → ℝ := fun r i => if h : Lib.Taylor.InCell p.b r then G r h i else 0
  have hG' : ∀ r, Lib.Taylor.InCell p.b r → ∀ i, ∀ A : Field ℤ ℝ, (∀ e, inTree p.b e → A e = 0) →
      A (r, i) = ∑ q ∈ plaqBox (Rb p + 1), G' r i q * curl A q +
        (if r i + 1 < p.b then 0 else p.Tb A ((0 : Pt ℤ), i)) := by
    intro r hr i A hA
    simp only [G', dif_pos hr]
    exact hG r hr i A hA
  set P := plaqBox (Rb p + 1)
  set N : ℕ := P.card
  set W : ℝ := ∑ r ∈ Lib.Misc.boxN p.b, ∑ i : Dir, ∑ q ∈ P, |G' r i q|
  have hW : ∀ r, Lib.Taylor.InCell p.b r → ∀ i, ∀ q ∈ P, |G' r i q| ≤ W := by
    intro r hr i q hq
    calc |G' r i q| ≤ ∑ q ∈ P, |G' r i q| :=
          Finset.single_le_sum (f := fun q => |G' r i q|) (fun _ _ => abs_nonneg _) hq
      _ ≤ ∑ i : Dir, ∑ q ∈ P, |G' r i q| :=
          Finset.single_le_sum (f := fun i => ∑ q ∈ P, |G' r i q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ W := Finset.single_le_sum (f := fun r => ∑ i : Dir, ∑ q ∈ P, |G' r i q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (mem_cellFin hr)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := ((4 * p.b ^ 4 : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  refine ⟨2 * N * W ^ 2 * (N * B) + 2 * B + 1, by positivity, fun A hA => ?_⟩
  have hA' : ∀ e, inTree p.b e → (A : Field ℤ ℝ) e = 0 := hA
  set E := A.support
  -- the pointwise bound
  have hpt : ∀ e : Link ℤ, A e ^ 2 ≤ 2 * N * W ^ 2 *
      ∑ q ∈ P, curl (⇑A) (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2) ^ 2 +
        2 * p.Tb A (clink p.b e) ^ 2 := by
    intro e
    obtain ⟨t, ht, he⟩ := link_identity p hb G' hG' A hA' e
    set g := fun q => G' (e.1 - coarseZ p.b (Lib.Misc.cellOf p.b e.1)) e.2 q
    set c := fun q : Plaq ℤ => curl (⇑A) (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2)
    have hr := inCell_res p.b hb e.1
    have h1 : (∑ q ∈ P, g q * c q) ^ 2 ≤ N * W ^ 2 * ∑ q ∈ P, c q ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := P) (f := fun q => g q * c q)).trans ?_
      rw [mul_assoc, Finset.mul_sum (a := W ^ 2)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (Nat.cast_nonneg _)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := hW _ hr e.2 q hq
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : t ^ 2 ≤ p.Tb A (clink p.b e) ^ 2 := by
      rcases ht with ht | ht <;> rw [ht]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _
    rw [he]
    nlinarith [sq_nonneg (∑ q ∈ P, g q * c q - t)]
  -- the curl part
  have hcurl : ∀ q : Plaq ℤ, ∑ e ∈ E, curl (⇑A) (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2) ^ 2 ≤
      B * curlSq A := by
    intro q
    have h1 := sum_comp_le E (fun e => Lib.Misc.cellOf p.b e.1)
      (fun y => curl (⇑A) (q.1 + coarseZ p.b y, q.2) ^ 2) (fun _ => sq_nonneg _) (4 * p.b ^ 4)
      (fun y => fiber_card p.b hb E y)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hinj : Set.InjOn (fun y : Pt ℤ => ((q.1 + coarseZ p.b y, q.2) : Plaq ℤ))
        (E.image fun e => Lib.Misc.cellOf p.b e.1) := by
      intro y _ y' _ h
      have := congrArg Prod.fst h
      simp only [add_right_inj] at this
      exact Lib.Misc.coarseZ_injective_Fluctuation p.b hb this
    rw [← Finset.sum_image (f := fun q' => curl (⇑A) q' ^ 2) hinj]
    exact Lib.Resolvent.sum_curl_le_curlSq A _
  have hTb : ∑ e ∈ E, p.Tb A (clink p.b e) ^ 2 ≤ B * ∑ f ∈ E.image (clink p.b), p.Tb A f ^ 2 := by
    refine sum_comp_le E (clink p.b) (fun f => p.Tb A f ^ 2) (fun _ => sq_nonneg _) _ fun f => ?_
    refine le_trans (Finset.card_le_card fun e he => ?_) (fiber_card p.b hb E f.1)
    have h := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨h.1, by rw [← h.2]; rfl⟩
  have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hts : 0 ≤ ∑ f ∈ E.image (clink p.b), p.Tb A f ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ e ∈ E, A e ^ 2
      ≤ ∑ e ∈ E, (2 * N * W ^ 2 * ∑ q ∈ P, curl (⇑A) (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2) ^ 2 +
          2 * p.Tb A (clink p.b e) ^ 2) := Finset.sum_le_sum fun e _ => hpt e
    _ = 2 * N * W ^ 2 * ∑ q ∈ P, ∑ e ∈ E,
          curl (⇑A) (q.1 + coarseZ p.b (Lib.Misc.cellOf p.b e.1), q.2) ^ 2 +
          2 * ∑ e ∈ E, p.Tb A (clink p.b e) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * N * W ^ 2 * ∑ _q ∈ P, B * curlSq A + 2 * (B * ∑ f ∈ E.image (clink p.b), p.Tb A f ^ 2) := by
        gcongr with q
        exact hcurl q
    _ = 2 * N * W ^ 2 * (N * B) * curlSq A + 2 * B * ∑ f ∈ E.image (clink p.b), p.Tb A f ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * N * W ^ 2 * (N * B) + 2 * B + 1) *
          (curlSq A + ∑ f ∈ E.image (clink p.b), p.Tb A f ^ 2) := by
        have : 0 ≤ 2 * N * W ^ 2 * (N * B) := by positivity
        nlinarith

end YMFlow.M1.Fluctuation
