module

public import YMFlow.M3.Proofs.Joint.GapH
public import YMFlow.M3.Proofs.Joint.Gal3
public import YMFlow.Lib.Graphs.PD1
public import YMFlow.Lib.SUChart.PJ3
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Misc.Misc29
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Torus.RL1
public import YMFlow.Lib.Ward.RL1

/-!
# x.joint, helper: `𝒞` inverts `I*(𝒦̃ + q̃*q̃)I`

The symbol at `t = 0` is positive definite, since the form on the free links is at least `c₀` (l.criticalfield (i), at
`V = 1`); so l.covariant (iii) applies (`cop_inv`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open scoped ComplexOrder
open YMFlow YMFlow.Lib.Misc YMFlow.Lib.SUChart YMFlow.Lib.Graphs

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The restriction to the free links -/

theorem adCell_tree (X : Lie N) (b : ℕ) {i j : CellIdx b N} (h : inTree b (i.link 0) ↔ ¬ inTree b (j.link 0)) :
    M2.adCell X b i j = 0 := by
  unfold M2.adCell M2.adIdx
  refine if_neg fun h₀ => ?_
  have h' : (i.1, i.2.1) = (j.1, j.2.1) := h₀
  have h1 : i.link 0 = j.link 0 := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj h'
    unfold CellIdx.link
    rw [e1, e2]
  rw [h1] at h
  exact iff_not_self h

theorem adFree_mul {κ : Type} (X : Lie N) (b : ℕ) (M : Matrix (CellIdx b N) κ ℝ) :
    M2.adFree X b * M.submatrix Subtype.val id = (M2.adCell X b * M).submatrix Subtype.val id := by
  ext i k
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply, ← YMFlow.Lib.SUChart.sum_free b _ fun j hj => ?_]
  · rfl
  · rw [adCell_tree X b (by simp [hj, i.2]), zero_mul]

theorem mul_adFree {κ : Type} (X : Lie N) (b : ℕ) (M : Matrix κ (CellIdx b N) ℝ) :
    M.submatrix id Subtype.val * M2.adFree X b = (M * M2.adCell X b).submatrix id Subtype.val := by
  ext k i
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply, ← YMFlow.Lib.SUChart.sum_free b _ fun j hj => ?_]
  · rfl
  · rw [adCell_tree X b (by simp [hj, i.2]), mul_zero]

theorem cinv_cov (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    {Oz : Pt ℤ → Fin 3 → Matrix (CellIdx K.b N) (CellIdx K.b N) ℝ}
    (h : (Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).IsCovariantWith (M2.adCell X K.b) (M2.adCell X K.b) Oz) :
    (M2.CinvOp K W0 X).IsCovariantWith (M2.adFree X K.b) (M2.adFree X K.b)
      fun z n => (Oz z n).submatrix Subtype.val Subtype.val := by
  obtain ⟨h1, ⟨c₁, C₁, hc₁, h2⟩, h3⟩ := h
  refine ⟨fun z n => ?_, ⟨c₁, C₁, hc₁, fun z n i j => h2 z n i.1 j.1⟩, fun y z n => ?_⟩
  · have e1 := adFree_mul X K.b ((Oz z n).submatrix id (Subtype.val : FreeIdx K.b N → _))
    have e2 := mul_adFree X K.b ((Oz z n).submatrix (Subtype.val : FreeIdx K.b N → _) id)
    unfold adOp at h1 ⊢
    refine (congrArg₂ (· - ·) e1 e2).trans ?_
    have := congrArg (fun M : Matrix (CellIdx K.b N) (CellIdx K.b N) ℝ =>
      M.submatrix (Subtype.val : FreeIdx K.b N → _) (Subtype.val : FreeIdx K.b N → _)) (h1 z n)
    exact this
  · have e1 : M2.CinvOp K W0 X n y (y + z) =
        ((Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)) n y (y + z)).submatrix Subtype.val Subtype.val := by
      ext i j
      exact cinv_apply K W0 X n y (y + z) i j
    have e2 : ∀ (a : ℕ) (M : Matrix (CellIdx K.b N) (CellIdx K.b N) ℝ),
        (fun M' : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ => M2.adFree X K.b * M')^[a] (M.submatrix Subtype.val Subtype.val) =
          ((fun M' : Matrix (CellIdx K.b N) (CellIdx K.b N) ℝ => M2.adCell X K.b * M')^[a] M).submatrix
            Subtype.val Subtype.val := by
      intro a
      induction a with
      | zero => exact fun M => rfl
      | succ a ih =>
        intro M
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        exact congrArg _ (adFree_mul X K.b (M.submatrix id (Subtype.val : FreeIdx K.b N → _)))
    rw [e1, h3]
    unfold covCoeff
    simp only [e2]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl

/-! ## The symbol at `t = 0` -/

theorem cov_zero {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith A A Oz) (y z : Pt ℤ) : O 0 y (y + z) = Oz z 0 := by
  rw [h.2.2 y z 0]
  unfold covCoeff
  simp [Fin.sum_univ_three]

/-- The form of a kernel on the free links with a lower bound. -/
theorem frm_nonneg {b : ℕ} (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {c₀ : ℝ} (hH : M2.HessGe H c₀)
    {P : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℝ}
    (hP : ∀ x x' i j, P (x' - x) i j = H (freeOf b x i) (freeOf b x' j) -
      if (x, i) = (x', j) then c₀ else 0) (S : Finset (Pt ℤ)) (v : Pt ℤ → FreeIdx b N → ℝ) :
    0 ≤ YMFlow.Lib.Torus.frm P S v v := by
  classical
  set T : Finset (Pt ℤ × FreeIdx b N) := S ×ˢ Finset.univ
  set E := freeEquiv (N := N) b hb
  set f : FreeLinkZ b N → ℝ := fun p => if E.symm p ∈ T then v (E.symm p).1 (E.symm p).2 else 0
  set a : FreeLinkZ b N →₀ ℝ := Finsupp.onFinset (T.map E.toEmbedding) f fun p hp => by
    by_contra h
    refine hp (if_neg fun h' => h ?_)
    exact Finset.mem_map.2 ⟨_, h', E.apply_symm_apply p⟩
  have hfa : ∀ q ∈ T, f (E q) = v q.1 q.2 := fun q hq => by
    simp only [f, Equiv.symm_apply_apply, if_pos hq]
  have key : ∀ g : FreeLinkZ b N → ℝ → ℝ, (∀ p, g p 0 = 0) → a.sum g = ∑ q ∈ T, g (E q) (v q.1 q.2) := fun g hg => by
    rw [Finsupp.onFinset_sum _ hg, Finset.sum_map]
    exact Finset.sum_congr rfl fun q hq => by
      show g (E q) (f (E q)) = _
      rw [hfa q hq]
  have h := hH a
  rw [key _ fun _ => by ring, key _ fun p => by simp] at h
  simp only [key _ fun _ => mul_zero _] at h
  have e1 : YMFlow.Lib.Torus.frm P S v v = ∑ q ∈ T, ∑ q' ∈ T, v q.1 q.2 * P (q'.1 - q.1) q.2 q'.2 * v q'.1 q'.2 := by
    unfold YMFlow.Lib.Torus.frm
    simp only [T, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have e2 : ∑ q ∈ T, ∑ q' ∈ T, v q.1 q.2 * P (q'.1 - q.1) q.2 q'.2 * v q'.1 q'.2 =
      ∑ q ∈ T, ∑ q' ∈ T, v q.1 q.2 * H (E q) (E q') * v q'.1 q'.2 - c₀ * ∑ q ∈ T, v q.1 q.2 ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have e3 : ∑ q' ∈ T, (if q = q' then c₀ * v q.1 q.2 ^ 2 else 0) = c₀ * v q.1 q.2 ^ 2 := by
      rw [Finset.sum_ite_eq, if_pos hq]
    rw [← e3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [hP]
    by_cases hqq : q = q'
    · subst hqq
      rw [if_pos rfl, if_pos rfl]
      show v q.1 q.2 * (H (E q) (E q) - c₀) * v q.1 q.2 = _
      ring
    · rw [if_neg hqq, if_neg hqq, sub_zero, sub_zero]
      rfl
  rw [e1, e2]
  linarith

/-- **The symbol at `t = 0` is invertible.** -/
theorem unit_symbol {b : ℕ} (hb : 0 < b) {A : Matrix (FreeIdx b N) (FreeIdx b N) ℝ}
    {O : TKernel (FreeIdx b N) (FreeIdx b N)} {Oz : Pt ℤ → Fin 3 → Matrix (FreeIdx b N) (FreeIdx b N) ℝ}
    (h : O.IsCovariantWith A A Oz) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : M2.HessGe H c₀) (hs : ∀ p p', H p p' = H p' p)
    (he : ∀ y y' i j, O 0 y y' i j = H (freeOf b y i) (freeOf b y' j)) (k : Dir → ℝ) : IsUnit (tSymbol Oz 0 k) := by
  have hz : ∀ x x' : Pt ℤ, Oz (x' - x) 0 = O 0 x x' := fun x x' => by
    have := cov_zero h x (x' - x)
    rw [add_sub_cancel] at this
    exact this.symm
  set P : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℝ := fun z i j =>
    Oz z 0 i j - if z = 0 ∧ i = j then c₀ else 0
  have hP : ∀ x x' i j, P (x' - x) i j = H (freeOf b x i) (freeOf b x' j) -
      if (x, i) = (x', j) then c₀ else 0 := fun x x' i j => by
    simp only [P, hz, he, Prod.mk.injEq, sub_eq_zero, eq_comm (a := x') (b := x)]
  have hdec : ∀ i j, Summable fun z => |Oz z 0 i j| := fun i j => by
    obtain ⟨c₁, C₁, hc₁, h2⟩ := h.2.1
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => h2 z 0 i j)
      ((YMFlow.Lib.Ward.summable_exp_pdist hc₁ 0).mul_left C₁)
  have hfin : ∀ i j : FreeIdx b N, Summable fun z : Pt ℤ => |if z = 0 ∧ i = j then c₀ else 0| := fun i j =>
    summable_of_hasFiniteSupport ((Set.finite_singleton (0 : Pt ℤ)).subset fun z hz' => by
      by_contra hne
      exact hz' (by
        show |if z = 0 ∧ i = j then c₀ else 0| = 0
        rw [if_neg fun h' => hne h'.1, abs_zero]))
  have hPs : ∀ i j, Summable fun z => |P z i j| := fun i j =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => abs_sub _ _) ((hdec i j).add (hfin i j))
  have hsym : ∀ z i j, P (-z) i j = P z j i := fun z i j => by
    have e1 := hP z 0 i j
    have e2 := hP 0 z j i
    rw [zero_sub] at e1
    rw [sub_zero] at e2
    rw [e1, e2, hs]
    congr 1
    simp only [eq_comm]
  have hpsd := YMFlow.Lib.Torus.symbol_psd P hPs hsym (frm_nonneg hb hH hP) k
  have hw : ∀ i j, Summable fun z => ((Oz z 0 i j : ℝ) : ℂ) * ewave k z := fun i j =>
    Summable.of_norm ((hdec i j).congr fun z => by
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hw' : ∀ i j, Summable fun z : Pt ℤ => (((if z = 0 ∧ i = j then c₀ else 0 : ℝ)) : ℂ) * ewave k z := fun i j =>
    Summable.of_norm ((hfin i j).congr fun z => by
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have e : tSymbol Oz 0 k = YMFlow.Lib.Torus.symP P k + (c₀ : ℂ) • (1 : Matrix (FreeIdx b N) (FreeIdx b N) ℂ) := by
    ext i j
    simp only [tSymbol, YMFlow.Lib.Torus.symP, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P, Complex.ofReal_sub,
      sub_mul]
    rw [(hw i j).tsum_sub (hw' i j), sub_add]
    have e0 : ewave k 0 = 1 := by simp [ewave, kdot]
    have : ∑' z : Pt ℤ, (((if z = 0 ∧ i = j then c₀ else 0 : ℝ)) : ℂ) * ewave k z =
        (c₀ : ℂ) * (1 : Matrix (FreeIdx b N) (FreeIdx b N) ℂ) i j := by
      rw [tsum_eq_single 0 fun z hz' => by rw [if_neg fun h' => hz' h'.1, Complex.ofReal_zero, zero_mul], e0, mul_one,
        Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [this, sub_self, sub_zero]
  rw [e]
  have h1 : ((c₀ : ℂ) • (1 : Matrix (FreeIdx b N) (FreeIdx b N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hc₀)
  exact (Matrix.PosDef.posSemidef_add hpsd h1).isUnit

end YMFlow.M3.Proofs.Joint
