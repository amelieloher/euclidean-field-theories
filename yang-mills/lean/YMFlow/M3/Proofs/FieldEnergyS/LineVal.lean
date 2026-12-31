module

public import YMFlow.M3.Proofs.FieldEnergyS.LineId

/-!
# l.fieldenergy, Part B: the limit of the lines at `A^{(1)}` is `lineCoef` (B:55, B:69)

The product of the three power series `Π_𝔨`, `𝒢^𝒯`, `Π_𝔨*` with iterated sums is the sum over the orders of the double
sums of `lineCoef` (`line_sum`), by the joint absolute convergence of Clause 2.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

/-! ## Reordering -/

/-- The triples of orders. -/
theorem triple_sum (F : ℕ → ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) :
    ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, F x.1 y.1 y.2 =
      ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), if (a : ℕ) + a' ≤ n then F a a' (n - a - a') else 0 := by
  interval_cases n
  · simp
  · simp [Finset.Nat.antidiagonal_succ, Fin.sum_univ_succ]
  · simp [Finset.Nat.antidiagonal_succ, Fin.sum_univ_succ]

/-- **The product of three kernels as iterated sums.** -/
theorem line_sum {I : Type} {P P' : ℕ → I → ℝ} {T : ℕ → I → I → ℝ} {n : ℕ} (hn : n ≤ 2)
    (hs : ∀ a a' a'', a + a' + a'' ≤ n → Summable fun p : I × I => P a p.1 * T a' p.1 p.2 * P' a'' p.2) :
    ∑' k, ∑ x ∈ Finset.antidiagonal n, P x.1 k * ∑' l, ∑ y ∈ Finset.antidiagonal x.2, T y.1 k l * P' y.2 l =
      ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), if (a : ℕ) + a' ≤ n then
        ∑' k, ∑' l, P a k * T a' k l * P' (n - a - a') l else 0 := by
  rw [← triple_sum (fun a a' a'' => ∑' k, ∑' l, P a k * T a' k l * P' a'' l) hn]
  have h1 : ∀ k, ∑ x ∈ Finset.antidiagonal n, P x.1 k * ∑' l, ∑ y ∈ Finset.antidiagonal x.2, T y.1 k l * P' y.2 l =
      ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, ∑' l, P x.1 k * T y.1 k l * P' y.2 l := fun k => by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.1 hx
    rw [← tsum_mul_left, ← Summable.tsum_finsetSum fun y hy => ?_]
    · refine tsum_congr fun l => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · have hy' := Finset.mem_antidiagonal.1 hy
      exact (hs x.1 y.1 y.2 (by omega)).prod_factor k
  rw [tsum_congr h1, Summable.tsum_finsetSum fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.1 hx
    refine Summable.tsum_finsetSum fun y hy => ?_
    have hy' := Finset.mem_antidiagonal.1 hy
    exact (hs x.1 y.1 y.2 (by omega)).prod
  · have hx' := Finset.mem_antidiagonal.1 hx
    refine summable_sum fun y hy => ?_
    have hy' := Finset.mem_antidiagonal.1 hy
    exact (hs x.1 y.1 y.2 (by omega)).prod

/-! ## `Π_𝔨` -/

variable {N : ℕ}

section Gauge

variable {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}
variable (hb : 0 < b) (htg : G.tgZ.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ : 0 < δ)
include hb htg hG hN hc H hδ

/-- `Π_𝔨` has localised derivatives. -/
theorem locB_proj (i j : FLab N) : YMFlow.Lib.Critical.LocB (fun B => gaugeProjZ G.tgZ G.onZ b (expField B) i j) i.1.1 2 := by
  have h1 : YMFlow.Lib.Critical.LocB (DNZ b G sel0 i j) i.1.1 2 := LocB.sum (ends i)
    (F := fun φ B => KD sel0 i φ B * gaugeNZ G.tgZ G.onZ b (expField B) φ j) fun φ _ =>
      (LocB.mul ((LocB.congr (locB_dder (fun r => (i.1, (sel0 i.2).1 r)) (i.1, (sel0 i.2).2) φ 2))
        fun B => (KD_dder sel0 i φ B).symm)) ((LocB.move (locB_nz hb htg hG hN hc H hδ φ j 2)) i.1.1)
  refine (LocB.congr ((LocB.add (LocB.const (if i = j then (1 : ℝ) else 0) i.1.1 2)) ((LocB.mul (LocB.const (-1 : ℝ) i.1.1 2)) h1))) fun B => ?_
  rw [gaugeProjZ_DNZ]; ring

/-- **The limit of the coefficients of `Π_𝔨` at `Ã^{(1)}`.** -/
theorem PZJ_A1 {X : Lie N} (hX : ‖X‖ = 1) {n : ℕ} (hn : n ≤ 2) (i j : FLab N) :
    PZJ b G (YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT b X)) n i j =
      insertCoef (fun U => gaugeProjZ G.tgZ G.onZ b U i j) n (magTildeA1 b X) := by
  have e : magTildeA1 b X = YMFlow.Lib.Taylor.aT b X := funext fun e => YMFlow.Lib.Taylor.magTildeA1_eq b X e
  rw [e, insertCoef_eq (f := fun U => gaugeProjZ G.tgZ G.onZ b U i j) (LocB.jb (locB_proj hb htg hG hN hc H hδ i j)) _
    (YMFlow.Lib.Critical.LG_aT hb hX) hn]
  exact PZJ_eq hb htg hG hN hc H hδ (YMFlow.Lib.Critical.LG_aT hb hX) hn i j

end Gauge

/-! ## The lines -/

variable {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ}
  {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- **The limit of the lines at `A^{(1)}`.** -/
theorem CSeq.lZJ_A1 (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C)
    (htg : G.tgZ.IsRepOn (InCoarseZ K.b) (InCellB K.b)) (H : HaarChart N) {θ a : ℝ}
    (hr : YMFlow.Lib.Critical.Rates K c c₁ a θ) (hcW : 1000 * θ ≤ c₀) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (h3 : M2.CriticalField.PartIII K W0 r r') {X : Lie N}
    (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) {n : ℕ} (hn : n ≤ 2)
    (i j : FLab N) : lZJ K G UZ CZ (fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) n i j = lineCoef K W0 X G.tgZ G.onZ G0 n i j := by
  have hb0 : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hP := fun {n} (hn : n ≤ 2) i j => PZJ_A1 hb0 htg g.onZ g.hN g.c0 H g.δ0 hX hn i j
  have hT := (CSeq.tZJ_A1 (h := h)) H hr hcW hcH hpos hb h3 hX hG0
  unfold lZJ
  rw [YMFlow.Lib.Critical.ulim_A1 h.r'0 h.famZ h.c10 hb h3 hX]
  unfold lineCoef
  refine Eq.trans ?_ (line_sum (P := fun a k => insertCoef (fun U => gaugeProjZ G.tgZ G.onZ K.b U i k) a (magTildeA1 K.b X))
    (P' := fun a l => insertCoef (fun U => gaugeProjZ G.tgZ G.onZ K.b U j l) a (magTildeA1 K.b X))
    (T := fun a k l => treeInvExt K W0 X G0 a k l) hn fun a a' a'' _ =>
      (clause2_gen hb0 htg g.onZ g.hN g.c0 H g.δ0 hX hG0 a a' a'' i j).of_abs)
  unfold YMFlow.Lib.Critical.cv
  refine tsum_congr fun k => Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.1 hx
  rw [hP (by omega)]
  congr 1
  refine tsum_congr fun l => Finset.sum_congr rfl fun y hy => ?_
  have hy' := Finset.mem_antidiagonal.1 hy
  rw [hT _ (by omega)]
  exact congrArg _ (hP (by omega) j l)

end YMFlow.M3.Proofs.FieldEnergyS
