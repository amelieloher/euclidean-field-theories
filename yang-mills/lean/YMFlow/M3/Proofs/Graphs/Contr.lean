module

public import YMFlow.M3.Proofs.Graphs.Deg
public import YMFlow.M3.Proofs.Graphs.Model
public import YMFlow.M3.Proofs.Graphs.Line
public import YMFlow.M3.Proofs.Graphs.Enum3

/-!
# x.graphs, stage 6t: the contraction of a graph on the fine lattice

The contraction of a graph with lines at `Ũ^{(t)}` is the sum over the links, one of them in the cell, and over the colours of the
terms `gs` with the vertices `mV` and the line `𝒢` of the fine lattice (`contr_val`); it does not depend on the encoding of the graph
(`contr_gMap`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The cell -/

theorem inCell_iff {b : ℕ} (hb : 0 < b) (x : Pt ℤ) : InCellB b x ↔ YMFlow.Lib.Misc.cellOf b x = 0 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  constructor
  · intro h
    funext i
    exact Int.ediv_eq_zero_of_lt (h i).1 (h i).2
  · intro h i
    have h1 : x i / (b : ℤ) = 0 := congrFun h i
    have h2 := Int.emod_add_mul_ediv (x i) b
    rw [h1, mul_zero, add_zero] at h2
    rw [← h2]
    exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩

theorem cell_shift {b : ℕ} (hb : 0 < b) (u : Pt ℤ) (e : Link ℤ) :
    YMFlow.Lib.Misc.cellOf b (shL b u e).1 = YMFlow.Lib.Misc.cellOf b e.1 + u := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  funext i
  show (e.1 i + (b : ℤ) * u i) / (b : ℤ) = e.1 i / (b : ℤ) + u i
  rw [Int.add_mul_ediv_left _ _ hb']

theorem shL_zero (b : ℕ) (e : Link ℤ) : shL b 0 e = e := by
  refine Prod.ext (funext fun i => ?_) rfl
  show e.1 i + (b : ℤ) * 0 = e.1 i
  rw [mul_zero, add_zero]

theorem shL_add (b : ℕ) (u v : Pt ℤ) (e : Link ℤ) : shL b (u + v) e = shL b u (shL b v e) := by
  refine Prod.ext (funext fun i => ?_) rfl
  show e.1 i + (b : ℤ) * (u i + v i) = e.1 i + (b : ℤ) * v i + (b : ℤ) * u i
  ring

/-! ## The terms -/

section

variable (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N)
  (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ)

/-- The vertices of the graphs. -/
def fV : VFam (FLab N) := fun κ d is =>
  if κ = .logdet then aD K X inv d is else aV K W0 W1 W2 H X (tgo N K.b) (gk inv) κ d is

/-- The line of the graphs. -/
def fL (i j : FLab N) : T3 := T3.mk fun n => lineCoef K W0 X (tgo N K.b) (gk inv) G0 n i j

theorem factor_gs {n m : ℕ} (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (nt : Fin 3) :
    coefProdN (graphFactor K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 Γ ℓ) nt = gs (fV K W0 W1 W2 H X inv) (fL K W0 X G0 inv) Γ ℓ nt := by
  rw [coefProdN_T3, Fintype.prod_sum_type]
  refine congrArg (fun a : T3 => a nt) (congrArg₂ _ (Finset.prod_congr rfl fun v _ => ?_) (Finset.prod_congr rfl fun s _ => ?_))
  · refine T3.ext fun k => ?_
    unfold fV
    by_cases h : Γ.kind v = .logdet
    · rw [if_pos h]
      exact if_pos h
    · rw [if_neg h]
      exact if_neg h
  · refine T3.ext fun k => ?_
    by_cases h : s < Γ.pair s
    · rw [if_pos h]
      exact if_pos h
    · rw [if_neg h]
      refine (if_neg h).trans ?_
      fin_cases k <;> rfl

/-- The sum over the colours of the terms of the fine lattice. -/
def wT [Nontrivial (CV N)] (GG' : FLab N → FLab N → T3) {n m : ℕ} (Γ : VacGraph n m) (e : Fin m → Link ℤ) : T3 :=
  ∑ β : Fin m → LieIdx N, gs (mV K W0 W1 H X) GG' Γ fun s => (e s, β s)

end

section

variable {K : Construction N ε} {W0 W1 W2 : LocalAction N c Cj} {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {δ c' : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ K.b) (tgo N K.b) δ c' C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c') [Nonempty (LieIdx N)] [Nontrivial (CV N)] (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0)
  (hF : F2AbsConvS K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 2)

theorem okD_of {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (hm : 0 < m) (v : Fin n) : okD (Γ.kind v) (Γ.deg v) := by
  have h1 := deg_pos hΓ.2.1 hm v
  have h2 := no_w2 hΓ hm v
  have h3 := deg_two hΓ hm v
  generalize Γ.deg v = d at *
  generalize Γ.kind v = κ at *
  cases κ with
  | w2 => exact h2 rfl
  | logdet => exact h3 (by decide)
  | phi => exact Nat.one_le_iff_ne_zero.1 h1
  | w1 => exact Nat.one_le_iff_ne_zero.1 h1
  | logh => exact Nat.one_le_iff_ne_zero.1 h1

include hc hN hδ hc0 in
theorem fV_rot {κ : VKind} {d : ℕ} (hd : okD κ d) (is : Fin d → FLab N) : fV K W0 W1 W2 H X inv κ d is =
    ∑ β : Fin d → LieIdx N, (∏ r, Rt K.b X (is r).1 (β r) (is r).2) * mV K W0 W1 H X κ d fun r => ((is r).1, β r) := by
  cases κ with
  | phi => haveI : NeZero d := ⟨hd⟩; exact tr_phi K W0 W1 W2 H X _ _ d is
  | w1 => haveI : NeZero d := ⟨hd⟩; exact tr_w1 K W0 W1 W2 H X _ _ d is
  | logh => haveI : NeZero d := ⟨hd⟩; exact tr_logh K W0 W1 W2 H X _ _ d is
  | w2 => exact hd.elim
  | logdet => exact tr_ld K hc hN hδ hc0 X H hd is

include hc hN hδ hc0 hF in
theorem fL_rot (i j : FLab N) : fL K W0 X G0 inv i j =
    ∑ β, ∑ γ, Rt K.b X i.1 β i.2 * Rt K.b X j.1 γ j.2 * (mG h).m (i.1, β) (j.1, γ) :=
  line_T hc hN hδ hc0 H h (fun a a' a'' i j q => hF.2.1 a a' a'' i j q) i j

include hc hN hδ hc0 hF in
theorem sum_colour {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (hm : 0 < m) (e : Fin m → Link ℤ) :
    ∑ α : Fin m → LieIdx N, gs (fV K W0 W1 W2 H X inv) (fL K W0 X G0 inv) Γ (fun s => (e s, α s)) = wT K W0 W1 H X (mG h).m Γ e :=
  rot_gs (Rt K.b X) (Rt_orth K.b X) ⟨hΓ.1.1, hΓ.1.2.1⟩ (fun v is => fV_rot hc hN hδ hc0 (okD_of hΓ hm v) is)
    (fun i j => fL_rot hc hN hδ hc0 h hF i j) e

/-- The value on the fine lattice. -/
def val (GG' : FLab N → FLab N → T3) (K : Construction N ε) (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N)
    {n m : ℕ} (Γ : VacGraph n m) (s : Fin m) : T3 :=
  ∑' e : Fin m → Link ℤ, if YMFlow.Lib.Misc.cellOf K.b (e s).1 = 0 then wT K W0 W1 H X GG' Γ e else 0

omit [Nonempty (LieIdx N)] [Nontrivial (CV N)] in
include hF in
theorem sm_contr {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (hm : 0 < m) : Sm fun ℓ : Fin m → FLab N =>
    if InCellB K.b (ℓ ⟨0, hm⟩).1.1 then gs (fV K W0 W1 W2 H X inv) (fL K W0 X G0 inv) Γ ℓ else 0 := Sm.of_abs fun k => by
  refine (hF.1 k (by omega) n m Γ hm hΓ.1 hΓ.2.1 hΓ.2.2).congr fun ℓ => congrArg _ ?_
  split_ifs
  · exact factor_gs K W0 W1 W2 H X G0 inv Γ ℓ k
  · rfl

include hc hN hδ hc0 hF in
/-- **The contraction on the fine lattice.** -/
theorem contr_val {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (hm : 0 < m) (nt : Fin 3) :
    contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 Γ nt = val (mG h).m K W0 W1 H X Γ ⟨0, hm⟩ nt := by
  have hs := sm_contr hF hΓ hm
  unfold contraction
  rw [dif_pos hm]
  have e1 : ∑' ℓ : Fin m → FLab N, (if InCellB K.b (ℓ ⟨0, hm⟩).1.1 then
      coefProdN (graphFactor K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 Γ ℓ) nt else 0) =
      (∑' ℓ : Fin m → FLab N, if InCellB K.b (ℓ ⟨0, hm⟩).1.1 then gs (fV K W0 W1 W2 H X inv) (fL K W0 X G0 inv) Γ ℓ else 0) nt := by
    rw [T3.tsum_apply hs.summable]
    refine tsum_congr fun ℓ => ?_
    split_ifs
    · exact factor_gs K W0 W1 W2 H X G0 inv Γ ℓ nt
    · rfl
  refine e1.trans (congrArg (fun a : T3 => a nt) ?_)
  let E : (Fin m → Link ℤ) × (Fin m → LieIdx N) ≃ (Fin m → FLab N) :=
    ⟨fun p s => (p.1 s, p.2 s), fun ℓ => (fun s => (ℓ s).1, fun s => (ℓ s).2), fun _ => rfl, fun _ => rfl⟩
  have h2 := hs.comp_inj E.injective
  rw [← E.tsum_eq, h2.tsum_prod]
  refine tsum_congr fun e => ?_
  rw [tsum_fintype]
  simp only [← inCell_iff (YMFlow.Lib.Misc.K_b_pos K)]
  by_cases q : InCellB K.b (e ⟨0, hm⟩).1
  · rw [if_pos q]
    refine Eq.trans (Finset.sum_congr rfl fun α _ => if_pos q) (sum_colour hc hN hδ hc0 h hF hΓ hm e)
  · rw [if_neg q]
    exact Finset.sum_eq_zero fun α _ => if_neg q

/-! ## The invariance -/

omit [Nonempty (LieIdx N)] in
include hKD in
/-- The terms are invariant under the translations by `bℤ⁴`. -/
theorem wT_shift {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (hm : 0 < m) (u : Pt ℤ) (e : Fin m → Link ℤ) :
    wT K W0 W1 H X (mG h).m Γ (fun s => shL K.b u (e s)) = wT K W0 W1 H X (mG h).m Γ e := by
  refine rot_gs (V' := fun κ d is => mV K W0 W1 H X κ d fun r => (shL K.b u (is r).1, (is r).2))
    (L' := fun i j => (mG h).m (shL K.b u i.1, i.2) (shL K.b u j.1, j.2)) (Eb K X u) (fun e a b => ?_) ⟨hΓ.1.1, hΓ.1.2.1⟩
    (fun v is => mV_cov K W0 W1 H X hKD h u _ _ (okD_of hΓ hm v) is) (fun i j => ?_) e
  · have := congrFun (congrFun (eM_mul_transpose (fineX K.b X) (coarseZ K.b u) (midpt e)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this.trans (by congr)
  · have h1 := blk_of_itw (sok_link.bij _).1 (sy_pair h hKD (sy_mag K W0 X u)).1 i.1 j.1
    have h2 : (Eb K X u j.1).transpose * Eb K X u j.1 = 1 := eM_transpose_mul _ _ _
    have h3 : blk (mG h).m (shL K.b u i.1) (shL K.b u j.1) * (Eb K X u j.1).transpose = (Eb K X u i.1).transpose * blk (mG h).m i.1 j.1 := h1
    have h4 : blk (mG h).m (shL K.b u i.1) (shL K.b u j.1) = (Eb K X u i.1).transpose * blk (mG h).m i.1 j.1 * Eb K X u j.1 := by
      rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]
    exact (congrFun (congrFun h4 i.2) j.2).trans (blk_sum _ _ _ _ _)

omit [Nonempty (LieIdx N)] in
include hKD in
/-- The slot in the cell does not matter. -/
theorem val_slot {n m : ℕ} {Γ : VacGraph n m} (hΓ : Good Γ) (s s' : Fin m) : val (mG h).m K W0 W1 H X Γ s = val (mG h).m K W0 W1 H X Γ s' := by
  unfold val
  convert cell_change (shL K.b) (fun e => YMFlow.Lib.Misc.cellOf K.b e.1) (shL_zero K.b) (shL_add K.b)
    (cell_shift (YMFlow.Lib.Misc.K_b_pos K)) (wT_shift (W1 := W1) (H := H) h hKD hΓ (Nat.zero_lt_of_lt s.2)) s s'

include hc hN hδ hc0 h hKD hF in
/-- **The contraction does not depend on the encoding.** -/
theorem contr_gMap (nt : Fin 3) (n m : ℕ) (Γ : VacGraph n m) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (hΓ : Good Γ) :
    contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 (gMap p Γ) nt = contraction K W0 W1 W2 H X (tgo N K.b) (gk inv) G0 Γ nt := by
  by_cases hm : 0 < m
  · rw [contr_val hc hN hδ hc0 h hF (good_gMap hΓ hm p) hm, contr_val hc hN hδ hc0 h hF hΓ hm, val_slot h hKD hΓ ⟨0, hm⟩ (p.2⁻¹ ⟨0, hm⟩)]
    refine congrArg (fun a : T3 => a nt) ?_
    unfold val
    rw [← (Equiv.arrowCongr p.2 (Equiv.refl (Link ℤ))).tsum_eq]
    refine tsum_congr fun e => ?_
    have e1 : wT K W0 W1 H X (mG h).m (gMap p Γ) (Equiv.arrowCongr p.2 (Equiv.refl (Link ℤ)) e) = wT K W0 W1 H X (mG h).m Γ e := by
      unfold wT
      rw [← (Equiv.arrowCongr p.2 (Equiv.refl (LieIdx N))).sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      refine (gs_map (mV_sym K W0 W1 H X) (fun i j => congrFun (congrFun (congrArg LMat.m (mG_sym h)) j) i) ⟨hΓ.1.1, hΓ.1.2.1⟩ p _).trans ?_
      refine congrArg (gs (mV K W0 W1 H X) (mG h).m Γ) (funext fun s => ?_)
      show (e (p.2.symm (p.2 s)), β (p.2.symm (p.2 s))) = _
      rw [Equiv.symm_apply_apply]
    rw [e1]
    rfl
  · unfold contraction
    rw [dif_neg hm, dif_neg hm, coefProdN_T3, coefProdN_T3]
    refine congrArg (fun a : T3 => a nt) ?_
    rw [← Equiv.prod_comp p.1]
    refine Finset.prod_congr rfl fun v _ => ?_
    have e : (gMap p Γ).kind (p.1 v) = Γ.kind v := by
      show Γ.1 (p.1⁻¹ (p.1 v)) = Γ.1 v
      rw [prm_inv_self]
    rw [e]

end

end YMFlow.M3.Proofs.Graphs
