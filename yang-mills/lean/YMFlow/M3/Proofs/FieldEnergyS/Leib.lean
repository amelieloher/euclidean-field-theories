module

public import YMFlow.M3.Proofs.FieldEnergyS.Ins
public import YMFlow.M3.Proofs.FieldEnergyS.Chart
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.fieldenergy, stage A3: bounds for derivatives of products along lists of directions

The derivative `dD F B l` along a list `l` of (link, direction) pairs (`Lib.Taylor.dD`, the library's form of
`dirDeriv`, with the Leibniz rule `Lib.Taylor.dD_mul` over the splittings `Lib.Graphs.split`). If the derivatives of
`F` and `G` along every list are at most `a Π wF` and `b Π wG`, with `wF ≤ w` and `wG ≤ λ w`, then those of `FG`
along a list of length `n` are at most `2ⁿ a b λⁿ Π w`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

theorem smL_of (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {n : ℕ} (h : SmoothSlicesAt n F B) (l : YMFlow.Lib.Critical.DL N) :
    YMFlow.Lib.Taylor.SmL n F B l := by
  have e : (List.ofFn fun r : Fin l.length => (l[r.1].1, l[r.1].2)) = l := List.ofFn_getElem
  rw [← e, YMFlow.Lib.Taylor.SmL_ofFn]
  exact h _ _ _

/-- A sum over the `2ⁿ` splittings of a list of length `n`, with terms at most `M`. -/
theorem abs_sum_split_le {α : Type} {M : ℝ} : ∀ (l : List α) (f : List α × List α → ℝ),
    (∀ pq ∈ YMFlow.Lib.Graphs.split l, |f pq| ≤ M) → |((YMFlow.Lib.Graphs.split l).map f).sum| ≤ 2 ^ l.length * M
  | [], f, h => by simpa [YMFlow.Lib.Graphs.split] using h
  | a :: l, f, h => by
    have h1 := abs_sum_split_le l (fun pq => f (a :: pq.1, pq.2)) fun pq hpq =>
      h _ (List.mem_append_left _ (List.mem_map_of_mem hpq))
    have h2 := abs_sum_split_le l (fun pq => f (pq.1, a :: pq.2)) fun pq hpq =>
      h _ (List.mem_append_right _ (List.mem_map_of_mem hpq))
    rw [YMFlow.Lib.Graphs.split, List.map_append, List.sum_append, List.map_map, List.map_map, List.length_cons, pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

theorem prod_map_le_pow {α : Type} (l : List α) {f g : α → ℝ} {lam : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ lam * g x) : (l.map f).prod ≤ lam ^ l.length * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc f a * (l.map f).prod ≤ (lam * g a) * (lam ^ l.length * (l.map g).prod) :=
          mul_le_mul (h a) ih (YMFlow.Lib.Critical.prod_map_nonneg l h0) ((h0 a).trans (h a))
      _ = lam ^ l.length * lam * (g a * (l.map g).prod) := by ring

/-- **The Leibniz bound.** -/
theorem dD_mul_le {F G : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)} {n : ℕ} {a b lam : ℝ}
    {w wF wG : Link ℤ × Lie N → ℝ}
    (hF : ∀ l : YMFlow.Lib.Critical.DL N, l.length ≤ n → |YMFlow.Lib.Taylor.dD F B l| ≤ a * (l.map wF).prod)
    (hG : ∀ l : YMFlow.Lib.Critical.DL N, l.length ≤ n → |YMFlow.Lib.Taylor.dD G B l| ≤ b * (l.map wG).prod)
    (hwF0 : ∀ x, 0 ≤ wF x) (hwG0 : ∀ x, 0 ≤ wG x) (hFw : ∀ x, wF x ≤ w x) (hGw : ∀ x, wG x ≤ lam * w x)
    (hl1 : 1 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (l : YMFlow.Lib.Critical.DL N) (hl : l.length = n)
    (hsF : YMFlow.Lib.Taylor.SmL n F B l) (hsG : YMFlow.Lib.Taylor.SmL n G B l) :
    |YMFlow.Lib.Taylor.dD (fun B => F B * G B) B l| ≤ 2 ^ n * (a * b * lam ^ n) * (l.map w).prod := by
  subst hl
  rw [YMFlow.Lib.Taylor.dD_mul F G l B hsF hsG]
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hwF0 x).trans (hFw x)
  have key : ∀ pq ∈ YMFlow.Lib.Graphs.split l,
      |YMFlow.Lib.Taylor.dD F B pq.1 * YMFlow.Lib.Taylor.dD G B pq.2| ≤ a * b * lam ^ l.length * (l.map w).prod := by
    intro pq hpq
    have hp := YMFlow.Lib.Graphs.perm_of_mem_split l hpq
    have hlen : pq.1.length + pq.2.length = l.length := by rw [← List.length_append]; exact hp.length_eq
    have h1 := hF pq.1 (by omega)
    have h2 := hG pq.2 (by omega)
    have h3 : (pq.1.map wF).prod ≤ (pq.1.map w).prod := YMFlow.Lib.Critical.prod_map_le _ hwF0 hFw
    have h4 : (pq.2.map wG).prod ≤ lam ^ pq.2.length * (pq.2.map w).prod := prod_map_le_pow _ hwG0 hGw
    have h5 : lam ^ pq.2.length ≤ lam ^ l.length := pow_le_pow_right₀ hl1 (by omega)
    have h6 : (pq.1.map w).prod * (pq.2.map w).prod = (l.map w).prod := by
      rw [← List.prod_append, ← List.map_append]; exact (hp.map w).prod_eq
    rw [abs_mul]
    calc |YMFlow.Lib.Taylor.dD F B pq.1| * |YMFlow.Lib.Taylor.dD G B pq.2|
        ≤ (a * (pq.1.map wF).prod) * (b * (pq.2.map wG).prod) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg ha (YMFlow.Lib.Critical.prod_map_nonneg _ hwF0))
      _ ≤ (a * (pq.1.map w).prod) * (b * (lam ^ l.length * (pq.2.map w).prod)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left (h4.trans ?_) hb)
            (mul_nonneg hb (YMFlow.Lib.Critical.prod_map_nonneg _ hwG0)) (mul_nonneg ha (YMFlow.Lib.Critical.prod_map_nonneg _ hw0))
          exact mul_le_mul_of_nonneg_right h5 (YMFlow.Lib.Critical.prod_map_nonneg _ hw0)
      _ = a * b * lam ^ l.length * ((pq.1.map w).prod * (pq.2.map w).prod) := by ring
      _ = a * b * lam ^ l.length * (l.map w).prod := by rw [h6]
  exact (abs_sum_split_le _ _ key).trans (le_of_eq (by ring))

end YMFlow.M3.Proofs.FieldEnergyS
