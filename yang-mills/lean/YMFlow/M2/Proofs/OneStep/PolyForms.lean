module

public import YMFlow.M2.Proofs.OneStep.TermTaylor
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.OneStep.OneStep06

/-!
# p.onestep, the jets of the actions are the polynomials of the forms `D^dW(1)`

`TT W d B` (the derivatives of `B ↦ D^dW(1)[B, …, B]/d!`, summed over the terms of `W`) is the series over the links of
the slots which keep the field (`TT_eq_tsum`: the two sums are exchanged), that is, `CKern.polyDeriv` of the coordinates
of the form `coverForm W d` (`polyDeriv_coverForm`). So `TT W 1 = 0` by gauge invariance (`TT_one`), and `TT W 2` is half of
`quadDeriv K` when `D²W(1)` is `K` on each component (`TT_two`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 Set
open YMFlow.Lib.Series (fT BY_Image)
open YMFlow.Lib.Taylor (atZ sliceZ)
open scoped Nat ENNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The derivative forms of a term, with the directions read on the links of `X + x`. -/
theorem derivForm_eq_phiS (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) (d : ℕ) (es : Fin d → Link ℤ)
    (v : Fin d → Lie N) :
    derivForm (fT W t) (shiftLinks t.1 t.2) d es v =
      iteratedFDeriv ℝ d (phiS W t) 0 fun i => atZ (shiftLinks t.1 t.2) (es i) (v i) := by
  by_cases h : ∀ i, es i ∈ shiftLinks t.1 t.2
  · rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    simp only [fun i => YMFlow.Lib.Taylor.atZ_mem _ _ (h i) (v i)]
    rfl
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (ContinuousMultilinearMap.map_coord_zero (iteratedFDeriv ℝ d (phiS W t) 0) i
      (YMFlow.Lib.Taylor.atZ_notMem _ _ hi _)).symm

/-- The field on the links of `Z` is the sum of its values at these links. -/
theorem sum_atZ (B : Field ℤ (Lie N)) (Z : Finset (Link ℤ)) : ∑ e ∈ Z, atZ Z e (B e) = BY_Image B Z := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single x.1]
  · simp [atZ, atLink, BY_Image]
  · intro e _ he
    simp [atZ, atLink, Ne.symm he]
  · intro h
    exact absurd x.2 h

/-- The slots with the field, expanded over the links of the slots which keep the field. -/
theorem jet_slots_eq (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N)) {l d : ℕ}
    (hld : l ≤ d) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    iteratedFDeriv ℝ d (phiS W t) 0 (slotsS t B es Xs d) =
      ∑' cs : Fin (d - l) → Link ℤ, derivForm (fT W t) (shiftLinks t.1 t.2) d
        (fun i => (derivSlots B es Xs cs i).1) fun i => (derivSlots B es Xs cs i).2 := by
  classical
  set S := shiftLinks t.1 t.2 with hS
  set A : Fin d → Finset (Link ℤ) := fun i => if hi : (i : ℕ) < l then {es ⟨i, hi⟩} else S with hA
  set g : Fin d → Link ℤ → (S → Lie N) := fun i e =>
    if hi : (i : ℕ) < l then atZ S (es ⟨i, hi⟩) (Xs ⟨i, hi⟩) else atZ S e (B e) with hg
  have h1 : slotsS t B es Xs d = fun i => ∑ e ∈ A i, g i e := by
    funext i
    simp only [slotsS, raySlots, hA, hg]
    split_ifs with hi
    · rw [Finset.sum_singleton]
    · exact (sum_atZ B S).symm
  rw [h1, ContinuousMultilinearMap.map_sum_finset]
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin (d - l) => S)]
  · refine Finset.sum_nbij' (fun r j => r ⟨l + j, by omega⟩)
      (fun cs i => if hi : (i : ℕ) < l then es ⟨i, hi⟩ else cs ⟨i - l, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Fintype.mem_piFinset] at hr ⊢
      intro j
      simpa [hA] using hr ⟨l + j, by omega⟩
    · intro cs hcs
      rw [Fintype.mem_piFinset] at hcs ⊢
      intro i
      simp only [hA]
      split_ifs with hi
      · exact Finset.mem_singleton_self _
      · exact hcs _
    · intro r hr
      rw [Fintype.mem_piFinset] at hr
      funext i
      simp only
      split_ifs with hi
      · have := hr i
        simp only [hA, hi, dite_true, Finset.mem_singleton] at this
        exact this.symm
      · congr 1
        ext
        simp only
        omega
    · intro cs _
      funext j
      simp
    · intro r hr
      rw [Fintype.mem_piFinset] at hr
      rw [derivForm_eq_phiS]
      congr 1
      funext i
      simp only [hg, derivSlots]
      split_ifs with hi
      · rfl
      · have : (⟨l + (i - l), by omega⟩ : Fin d) = i := by
          ext
          simp only
          omega
        simp only [this]
        rfl
  · intro cs hcs
    rw [Fintype.mem_piFinset] at hcs
    push Not at hcs
    obtain ⟨j, hj⟩ := hcs
    have : ¬ ∀ i, (derivSlots B es Xs cs i).1 ∈ S := by
      intro h
      have := h ⟨l + j, by omega⟩
      simp only [derivSlots, add_lt_iff_neg_left, not_lt_zero, dite_false, Nat.add_sub_cancel_left] at this
      exact hj this
    rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ this]
    rfl

/-- The links of the slots determine the links of the slots which keep the field. -/
private theorem slots_tail_injective {l j : ℕ} (hl : 1 ≤ l) (hld : l ≤ j + 1) (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Function.Injective fun (cs : Fin (j + 1 - l) → Link ℤ) (i : Fin j) => (derivSlots B es Xs cs i.succ).1 := by
  intro cs cs' h
  funext k
  have h1 := congrFun h ⟨l - 1 + k, by omega⟩
  have h2 : ¬ (l - 1 + (k : ℕ) + 1 < l) := by omega
  have h3 : l - 1 + (k : ℕ) + 1 - l = k := by omega
  simpa [derivSlots, h2, h3] using h1

/-- The sizes are summable over the links of the slots which keep the field. -/
theorem summable_kapS_slots (W : LocalTerms N c Cj) (n : ℕ) {l d : ℕ} (hl : 1 ≤ l) (hld : l ≤ d)
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Summable fun cs : Fin (d - l) → Link ℤ => kapS W n fun i => (derivSlots B es Xs cs i).1 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, -, hC⟩ := exists_kap_weight (N := N) W.c_pos Cj n j (D := 0) le_rfl
  have h1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC W (es ⟨0, hl⟩))
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  have h2 := ENNReal.summable_toReal h1
  simp only [ENNReal.toReal_ofReal (kapS_nonneg W n _)] at h2
  refine (h2.comp_injective (slots_tail_injective hl hld B es Xs)).congr fun cs => ?_
  simp only [Function.comp_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [derivSlots, show 0 < l from hl]
  · simp

/-- The product of the sizes of the directions of the slots. -/
private theorem prod_slots_le {l d : ℕ} {B : Field ℤ (Lie N)} {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) (cs : Fin (d - l) → Link ℤ) :
    ∏ i, ‖(derivSlots B es Xs cs i).2‖ ≤ L ^ d := by
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (g := fun _ => L) fun i _ => ?_).trans_eq (by simp)
  simp only [derivSlots]
  split_ifs
  · exact (hX _).trans hL
  · exact hB _

/-- The size of a derivative form of a term. -/
theorem abs_derivForm_le (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) (d : ℕ) (es : Fin d → Link ℤ)
    (v : Fin d → Lie N) :
    |derivForm (fT W t) (shiftLinks t.1 t.2) d es v| ≤ kap W d es t * ∏ i, ‖v i‖ := by
  refine ((derivForm (fT W t) (shiftLinks t.1 t.2) d es).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  unfold kap
  split_ifs with h
  · refine (YMFlow.Lib.Torus.norm_derivForm_le _ _ _ _).trans ?_
    exact norm_derivX_fT_le W t 1 le_rfl
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    exact (norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ)).le

/-- A family bounded by the sizes of the terms at summable links converges absolutely as a double series. -/
private theorem summable_uncurry_of_kap {α : Type} (W : LocalTerms N c Cj) {d : ℕ} (hd : 1 ≤ d)
    (ls : α → Fin d → Link ℤ) (hk : Summable fun a => kapS W d (ls a)) {M : ℝ}
    {G : α → (Pt ℤ × Finset (Link ℤ)) → ℝ} (hG : ∀ a t, ‖G a t‖ ≤ M * kap W d (ls a) t) :
    Summable (Function.uncurry G) := by
  have h1 : Summable fun p : α × (Pt ℤ × Finset (Link ℤ)) => kap W d (ls p.1) p.2 :=
    (summable_prod_of_nonneg fun p => kap_nonneg W d (ls p.1) p.2).2 ⟨fun a => summable_kap W d hd (ls a), hk⟩
  exact Summable.of_norm_bounded (h1.mul_left M) fun p => hG p.1 p.2

/-- **The jets of an action are the series of its forms**: the sums over the terms and over the links of the slots
which keep the field are exchanged; with the absolute convergence of the series. -/
theorem TT_eq_tsum (W : LocalTerms N c Cj) {l d : ℕ} (hl : 1 ≤ l) (hld : l ≤ d) {B : Field ℤ (Lie N)} {L : ℝ}
    (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    (Summable fun cs : Fin (d - l) → Link ℤ => coverForm W.a d (hl.trans hld)
        (fun i => (derivSlots B es Xs cs i).1) fun i => (derivSlots B es Xs cs i).2) ∧
      TT W d B es Xs = ((d - l)! : ℝ)⁻¹ * ∑' cs : Fin (d - l) → Link ℤ, coverForm W.a d (hl.trans hld)
        (fun i => (derivSlots B es Xs cs i).1) fun i => (derivSlots B es Xs cs i).2 := by
  have hd : 1 ≤ d := hl.trans hld
  obtain ⟨G, hG⟩ : ∃ G : (Fin (d - l) → Link ℤ) → (Pt ℤ × Finset (Link ℤ)) → ℝ, ∀ cs t, G cs t =
      derivForm (fT W t) (shiftLinks t.1 t.2) d (fun i => (derivSlots B es Xs cs i).1)
        fun i => (derivSlots B es Xs cs i).2 := ⟨_, fun _ _ => rfl⟩
  have hGb : ∀ cs t, ‖G cs t‖ ≤ L ^ d * kap W d (fun i => (derivSlots B es Xs cs i).1) t := by
    intro cs t
    rw [hG, Real.norm_eq_abs]
    refine (abs_derivForm_le W t d _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (prod_slots_le hL hB es hX cs) (kap_nonneg _ _ _ _)
  have hsum : Summable (Function.uncurry G) := by
    have hk := summable_kapS_slots W d hl hld B es Xs
    obtain ⟨ls, hls⟩ : ∃ ls : (Fin (d - l) → Link ℤ) → Fin d → Link ℤ,
        ls = fun cs i => (derivSlots B es Xs cs i).1 := ⟨_, rfl⟩
    have hk' : Summable fun cs => kapS W d (ls cs) := by
      rw [hls]
      exact hk
    have hGb' : ∀ cs t, ‖G cs t‖ ≤ L ^ d * kap W d (ls cs) t := by
      rw [hls]
      exact hGb
    exact summable_uncurry_of_kap W hd ls hk' hGb'
  have hcov : ∀ cs, coverForm W.a d hd (fun i => (derivSlots B es Xs cs i).1)
      (fun i => (derivSlots B es Xs cs i).2) = ∑' t, G cs t := fun cs => by
    rw [YMFlow.Lib.Series.coverForm_apply' W d hd]
    exact tsum_congr fun t => (hG cs t).symm
  refine ⟨?_, ?_⟩
  · simp only [hcov]
    exact hsum.prod
  · simp only [hcov]
    rw [← hsum.tsum_comm]
    unfold TT ttm
    simp only [if_pos hld, jet_slots_eq W _ B hld es Xs, hG]
    rw [tsum_mul_left]

/-- The coordinates of the form `D^dW(1)` in the basis of the Lie algebra. -/
@[expose] noncomputable def covC (W : LocalTerms N c Cj) (d : ℕ) (hd : 1 ≤ d) : CKern (Link ℤ) N d := fun s =>
  coverForm W.a d hd (fun i => (s i).1) fun i => lieBasis N (s i).2

/-- The summand of `CKern.polyDeriv` for the coordinates of `D^dW(1)`. -/
theorem polyDerivTerm_covC (W : LocalTerms N c Cj) {l d : ℕ} (hd : 1 ≤ d) (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (cs : Fin (d - l) → Link ℤ) :
    polyDerivTerm (covC W d hd) B es Xs cs = coverForm W.a d hd
      (fun i => (derivSlots B es Xs cs i).1) fun i => (derivSlots B es Xs cs i).2 := by
  have hsym : (covC W d hd).symC = covC W d hd := by
    funext s
    unfold CKern.symC
    have : ∀ σ : Equiv.Perm (Fin d), covC W d hd (s ∘ σ) = covC W d hd s := fun σ =>
      YMFlow.Lib.Taylor.coverForm_perm W d hd σ (fun i => (s i).1) fun i => lieBasis N (s i).2
    rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  unfold polyDerivTerm
  rw [hsym]
  set v : Fin d → Lie N := fun i => (derivSlots B es Xs cs i).2 with hv
  have hexp : v = fun i => ∑ a, inner ℝ (lieBasis N a) (v i) • lieBasis N a := by
    funext i
    exact ((lieBasis N).sum_repr' (v i)).symm
  conv_rhs => rw [hexp]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

/-- **`TT W d` is the derivative of the polynomial of the form `D^dW(1)`** (`CKern.polyDeriv`). -/
theorem polyDeriv_covC (W : LocalTerms N c Cj) {l d : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) {B : Field ℤ (Lie N)} {L : ℝ}
    (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    (l ≤ d → Summable fun cs => polyDerivTerm (covC W d hd) B es Xs cs) ∧
      (covC W d hd).polyDeriv B es Xs = TT W d B es Xs := by
  unfold CKern.polyDeriv
  simp only [polyDerivTerm_covC W hd B es Xs]
  refine ⟨fun h => (TT_eq_tsum W hl h hL hB es hX).1, ?_⟩
  split_ifs with h
  · exact (TT_eq_tsum W hl h hL hB es hX).2.symm
  · unfold TT ttm
    simp [h]

/-- `TT W 0 = 0` in the orders `l ≥ 1`. -/
theorem TT_zero (W : LocalTerms N c Cj) {l : ℕ} (hl : 1 ≤ l) (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : TT W 0 B es Xs = 0 := by
  unfold TT ttm
  simp [show ¬ l ≤ 0 by omega]

/-- **`TT W 1 = 0`**: the first derivative of an action at the flat field vanishes (gauge invariance). -/
theorem TT_one (W : LocalTerms N c Cj) {l : ℕ} (hl : 1 ≤ l) {B : Field ℤ (Lie N)} {L : ℝ}
    (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    TT W 1 B es Xs = 0 := by
  by_cases h : l ≤ 1
  · rw [(TT_eq_tsum W hl h hL hB es hX).2]
    simp only [YMFlow.Lib.OneStep.coverForm_one_zero W (hl.trans h)]
    simp
  · unfold TT ttm
    simp [h]

/-- **`TT W 2 = ½ quadDeriv K`** when the second derivative of `W` at the flat field is `K` on each component. -/
theorem TT_two (W : LocalTerms N c Cj) {Kq : Kern} (hK : ∀ e e' X Y, W.hessian e e' X Y = Kq e e' * inner ℝ X Y)
    {l : ℕ} (hl : 1 ≤ l) {B : Field ℤ (Lie N)} {L : ℝ}
    (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    TT W 2 B es Xs = (1 / 2) * quadDeriv Kq B l es Xs := by
  have hcov : ∀ (fs : Fin 2 → Link ℤ) (Y : Fin 2 → Lie N),
      coverForm W.a 2 one_le_two fs Y = Kq (fs 0) (fs 1) * inner ℝ (Y 0) (Y 1) := by
    intro fs Y
    have h1 : fs = ![fs 0, fs 1] := by funext i; fin_cases i <;> rfl
    have h2 : Y = ![Y 0, Y 1] := by funext i; fin_cases i <;> rfl
    rw [← hK, ← YMFlow.Lib.OneStep.coverForm_eq_hessian' W, ← h1, ← h2]
  have hswap : ∀ e e' (X Y : Lie N), Kq e' e * inner ℝ X Y = Kq e e' * inner ℝ X Y := by
    intro e e' X Y
    have h := YMFlow.Lib.Taylor.coverForm_perm W 2 one_le_two (Equiv.swap 0 1) ![e, e'] ![X, Y]
    rw [hcov, hcov] at h
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    rw [real_inner_comm] at h
    exact h
  rcases Nat.lt_or_ge 2 l with h3 | h2
  · have h0 : quadDeriv Kq B l es Xs = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
      rfl
    rw [h0]
    unfold TT ttm
    simp [show ¬ l ≤ 2 by omega]
  · rw [(TT_eq_tsum W hl h2 hL hB es hX).2]
    simp only [hcov]
    obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
    · have e1 : ∑' cs : Fin (2 - 1) → Link ℤ, Kq (derivSlots B es Xs cs 0).1 (derivSlots B es Xs cs 1).1 *
          inner ℝ (derivSlots B es Xs cs 0).2 (derivSlots B es Xs cs 1).2 =
          ∑' f : Link ℤ, Kq (es 0) f * inner ℝ (Xs 0) (B f) := by
        rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq
          (fun cs : Fin (2 - 1) → Link ℤ => Kq (derivSlots B es Xs cs 0).1 (derivSlots B es Xs cs 1).1 *
            inner ℝ (derivSlots B es Xs cs 0).2 (derivSlots B es Xs cs 1).2)]
        rfl
      rw [e1]
      show _ = (1 / 2) * ∑' f, (Kq (es 0) f + Kq f (es 0)) * inner ℝ (Xs 0) (B f)
      have e2 : ∀ f, (Kq (es 0) f + Kq f (es 0)) * inner ℝ (Xs 0) (B f) =
          2 * (Kq (es 0) f * inner ℝ (Xs 0) (B f)) := fun f => by
        rw [add_mul, hswap (es 0) f]; ring
      rw [tsum_congr e2, tsum_mul_left]
      simp
    · have e1 : ∑' cs : Fin (2 - 2) → Link ℤ, Kq (derivSlots B es Xs cs 0).1 (derivSlots B es Xs cs 1).1 *
          inner ℝ (derivSlots B es Xs cs 0).2 (derivSlots B es Xs cs 1).2 =
          Kq (es 0) (es 1) * inner ℝ (Xs 0) (Xs 1) := by
        rw [tsum_eq_single (fun i => i.elim0) fun cs h => absurd (funext fun i => i.elim0) h]
        rfl
      rw [e1]
      show _ = (1 / 2) * ((Kq (es 0) (es 1) + Kq (es 1) (es 0)) * inner ℝ (Xs 0) (Xs 1))
      rw [add_mul, hswap (es 0) (es 1)]
      simp
      ring

end YMFlow.M2.Proofs.OneStep
