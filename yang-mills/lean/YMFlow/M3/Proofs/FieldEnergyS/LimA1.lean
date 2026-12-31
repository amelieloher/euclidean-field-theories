module

public import YMFlow.M3.Proofs.FieldEnergyS.CT
public import YMFlow.M3.Proofs.FieldEnergyS.LdId
public import YMFlow.M3.Proofs.FieldEnergyS.LineVal

/-!
# l.fieldenergy, Part B: the limit of the density at `A^{(1)}` is `[t²]𝔉₂(t)` (B:55, B:69)

`vL_A1`: the limits of the vertices are the vertices of `graphFactor`; `CSeq.eLim_A1`: `eLim` at `A^{(1)}` is `frakF2 2`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

theorem coefProdN_congr {ι : Type} [Fintype ι] {f f' : ι → ℕ → ℝ} {n : ℕ} (h : ∀ k, ∀ i ≤ n, f k i = f' k i) :
    coefProdN f n = coefProdN f' n := by
  unfold coefProdN
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · exact Finset.prod_congr rfl fun k _ => h k _ (by omega)
  · rfl

theorem coefProdN_one (f : Fin 1 → ℕ → ℝ) (n : ℕ) : coefProdN f n = f 0 n := by
  rw [coefProdN_eq]; simp

/-! ## The vertices of `-log|det|` -/

section Gauge

variable {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}
variable (hb : 0 < b) (htg : G.tgZ.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ : 0 < δ)
include hb htg hG hN hc H hδ

theorem locB_DNZ {d : ℕ} (e : Fin d → LieIdx N) (i j : FLab N) (y : Pt ℤ) : YMFlow.Lib.Critical.LocB (DNZ b G (selC e) i j) y 2 :=
  (LocB.move (LocB.sum (ends i) (y := i.1.1) (F := fun φ B => KD (selC e) i φ B * gaugeNZ G.tgZ G.onZ b (expField B) φ j) fun φ _ =>
      (LocB.mul ((LocB.congr (locB_dder (fun r => (i.1, (selC e i.2).1 r)) (i.1, (selC e i.2).2) φ 2))
        fun B => (KD_dder (selC e) i φ B).symm)) ((LocB.move (locB_nz hb htg hG hN hc H hδ φ j 2)) i.1.1))) y

omit hb htg hG hN hc H hδ in
theorem locB_neg {F : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} (h : YMFlow.Lib.Critical.LocB F y 2) : YMFlow.Lib.Critical.LocB (fun B => -F B) y 2 :=
  (LocB.congr ((LocB.mul (LocB.const (-1 : ℝ) y 2)) h)) fun B => by ring

theorem locB_ld {d : ℕ} (hd : 0 < d) (hd2 : d ≤ 2) (is : Fin d → FLab N) :
    YMFlow.Lib.Critical.LocB (fun B => logDetDerivZ G.tgZ G.onZ b (expField B) is) 0 2 := by
  have h1 := fun {d : ℕ} (e : Fin d → LieIdx N) i j => locB_DNZ hb htg hG hN hc H hδ e i j 0
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · simp only [ld_one]
    exact locB_neg (LocB.sum Finset.univ fun β _ => h1 _ _ _)
  · simp only [ld_two]
    refine LocB.add (locB_neg ?_) (LocB.sum Finset.univ fun β _ => LocB.sum Finset.univ fun β' _ =>
      (LocB.mul (h1 _ _ _)) (h1 _ _ _))
    split_ifs
    · exact LocB.sum Finset.univ fun β _ => h1 _ _ _
    · exact LocB.const 0 0 2

/-- **The limits of the vertices of `-log|det|` at `Ã^{(1)}`.** -/
theorem ldZ_A1 {X : Lie N} (hX : ‖X‖ = 1) {n : ℕ} (hn : n ≤ 2) {d : ℕ} (hd : 0 < d) (hd2 : d ≤ 2) (is : Fin d → FLab N) :
    ldZ b G (YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT b X)) d n is =
      insertCoef (fun U => logDetDerivZ G.tgZ G.onZ b U is) n (magTildeA1 b X) := by
  have e : magTildeA1 b X = YMFlow.Lib.Taylor.aT b X := funext fun e => YMFlow.Lib.Taylor.magTildeA1_eq b X e
  rw [e, insertCoef_eq (f := fun U => logDetDerivZ G.tgZ G.onZ b U is) (LocB.jb (locB_ld hb htg hG hN hc H hδ hd hd2 is)) _
    (YMFlow.Lib.Critical.LG_aT hb hX) hn]
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact ldZ1_eq hb htg hG hN hc H hδ (YMFlow.Lib.Critical.LG_aT hb hX) hn is
  · exact ldZ2_eq hb htg hG hN hc H hδ (YMFlow.Lib.Critical.LG_aT hb hX) hn is

end Gauge

/-! ## The vertices -/

variable {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- **The limits of the vertices at `A^{(1)}`.** -/
theorem vL_A1 (W1 W2 : LocalAction N c₀ Cj) (htg : G.tgZ.IsRepOn (InCoarseZ K.b) (InCellB K.b))
    (hG : IsGaugeCondOn (InCoarseZ K.b) G.tgZ δ c C G.onZ) (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ : 0 < δ)
    {X : Lie N} (hX : ‖X‖ = 1) {n : ℕ} (hn : n ≤ 2) {κ : VKind} {d : ℕ} (hd : 0 < d) (hld : κ = .logdet → d ≤ 2)
    (is : Fin d → FLab N) : vL K W0 W1 W2 H G (YMFlow.Lib.Critical.uA (magA1 X)) (YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT K.b X)) κ d n is =
      if κ = .logdet then insertCoef (fun U => logDetDerivZ G.tgZ G.onZ K.b U is) n (magTildeA1 K.b X)
      else taylorCoeff n fun t => vertexAt K W0 W1 W2 H X G.tgZ G.onZ κ is t := by
  have hb0 : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  haveI : NeZero d := ⟨hd.ne'⟩
  have hd' : d ≠ 0 := hd.ne'
  cases κ with
  | phi =>
    simp only [vL, vertexAt, hd', reduceCtorEq, if_false, dif_neg, not_false_iff]
    exact YMFlow.Lib.Critical.phi_A1 H K W0 hX hn is
  | w1 =>
    simp only [vL, vertexAt, hd', reduceCtorEq, if_false, dif_neg, not_false_iff]
    exact YMFlow.Lib.Critical.act_A1 K hX W1.toLocalTerms hn is
  | w2 =>
    simp only [vL, vertexAt, hd', reduceCtorEq, if_false, dif_neg, not_false_iff]
    exact YMFlow.Lib.Critical.act_A1 K hX W2.toLocalTerms hn is
  | logh =>
    simp only [vL, vertexAt, hd', reduceCtorEq, if_false, dif_neg, not_false_iff, YMFlow.Lib.Misc.tc_const]
    rfl
  | logdet =>
    simp only [vL, if_true]
    exact ldZ_A1 hb0 htg hG hN hc H hδ hX hn hd (hld rfl) is

/-! ## The density -/

variable {r r' : ℝ} {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)}
  {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- **The limit of the density at `A^{(1)}`.** -/
theorem CSeq.eLim_A1 (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C)
    (W1 W2 : LocalAction N c₀ Cj) (htg : G.tgZ.IsRepOn (InCoarseZ K.b) (InCellB K.b)) (H : HaarChart N) {θ a : ℝ}
    (hr : YMFlow.Lib.Critical.Rates K c c₁ a θ) (hcW : 1000 * θ ≤ c₀) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (h3 : M2.CriticalField.PartIII K W0 r r') {X : Lie N}
    (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) :
    eLim K W0 W1 W2 H G (YMFlow.Lib.Critical.lnJ fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) (YMFlow.Lib.Critical.ulim UZ fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ)
      (lZJ K G UZ CZ fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) = frakF2 K W0 W1 W2 H X G.tgZ G.onZ G0 2 := by
  have hl := fun {n} (hn : n ≤ 2) i j => (CSeq.lZJ_A1 (h := h)) g htg H hr hcW hcH hpos hb h3 hX hG0 hn i j
  unfold eLim frakF2
  refine Finset.sum_congr rfl fun nm _ => Finset.sum_congr rfl fun Γ _ => ?_
  by_cases hΓ : GOK Γ
  swap
  · exact (if_neg hΓ).trans (if_neg fun h => hΓ h).symm
  refine (if_pos hΓ).trans (Eq.trans ?_ (if_pos (show Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = -2 from hΓ)).symm)
  unfold graphValue gCo
  rw [mul_div_right_comm]
  congr 1
  rw [YMFlow.Lib.Critical.ulim_A1 h.r'0 h.famZ h.c10 hb h3 hX]
  obtain ⟨n, q⟩ := nm
  unfold gLim contraction
  by_cases h0 : 0 < q
  · simp only [dif_pos h0]
    refine tsum_congr fun ℓ => ?_
    by_cases hc : InCellB K.b (ℓ ⟨0, h0⟩).1.1
    swap
    · rw [if_neg hc, if_neg hc]
    rw [if_pos hc, if_pos hc]
    refine coefProdN_congr fun k i hi => ?_
    rcases k with v | t
    · have hv := order_vertices hΓ.1 hΓ.2.1 hΓ.2.2 h0 v
      exact vL_A1 W1 W2 htg g.onZ g.hN g.c0 H g.δ0 hX hi hv.1 hv.2.2 _
    · show (if t < Γ.pair t then _ else _) = if t < Γ.pair t then _ else _
      by_cases ht : t < Γ.pair t
      · rw [if_pos ht, if_pos ht]; exact hl hi _ _
      · rw [if_neg ht, if_neg ht]
  · obtain rfl : q = 0 := by omega
    simp only [dif_neg h0]
    obtain ⟨rfl, hk⟩ := order_isolated hΓ.2.1 hΓ.2.2
    rw [coefProdN_one, hk]
    exact cell_A1 K hX W1 W2 le_rfl

end YMFlow.M3.Proofs.FieldEnergyS
