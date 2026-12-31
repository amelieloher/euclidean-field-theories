module

public import YMFlow.M3.Proofs.Insert.Ng

/-!
# l.insert, helper: smoothness and bounds of `FN`

`Bd f M`: `f` smooth with `‖D^mf‖ ≤ M_m`. Closed under sums, constant multiples (`|c| ≤ K`) and negation; the
series of remainders are `Bd` by `remsum`. With the constants `B` of the scaled families (`sc_uniform`), the
weights `Σ_e 2dom(f,e)(1 + |d_e|)^L` (independent of `X`) and `|A^j| ≤ KB`, the bound
`‖D^mFN_j‖ ≤ C_mR^{-5+2j-m}` holds with `C` independent of `X`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `f` is smooth with `‖D^mf‖ ≤ M_m`. -/
def Bd (f : (Dir → ℝ) → ℝ) (M : ℕ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ m z, ‖iteratedFDeriv ℝ m f z‖ ≤ M m

theorem Bd.mono {f : (Dir → ℝ) → ℝ} {M M' : ℕ → ℝ} (h : Bd f M) (hM : ∀ m, M m ≤ M' m) : Bd f M' :=
  ⟨h.1, fun m z => (h.2 m z).trans (hM m)⟩

theorem Bd.zero : Bd (fun _ => 0) fun _ => 0 := by
  refine ⟨contDiff_const, fun m z => ?_⟩
  rw [iteratedFDeriv_fun_zero]
  simp

theorem Bd.add {f g : (Dir → ℝ) → ℝ} {M M' : ℕ → ℝ} (hf : Bd f M) (hg : Bd g M') :
    Bd (fun z => f z + g z) fun m => M m + M' m := by
  refine ⟨hf.1.add hg.1, fun m z => ?_⟩
  rw [show (fun z => f z + g z) = f + g from rfl, iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (le_inf_nat m))
    (hg.1.contDiffAt.of_le (le_inf_nat m))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 m z) (hg.2 m z))

theorem Bd.cmul {f : (Dir → ℝ) → ℝ} {M : ℕ → ℝ} (hf : Bd f M) {a K : ℝ} (ha : |a| ≤ K) :
    Bd (fun z => a * f z) fun m => K * M m := by
  refine ⟨contDiff_const.mul hf.1, fun m z => ?_⟩
  rw [norm_iter_const_mul hf.1]
  exact mul_le_mul ha (hf.2 m z) (norm_nonneg _) ((abs_nonneg a).trans ha)

theorem Bd.neg {f : (Dir → ℝ) → ℝ} {M : ℕ → ℝ} (hf : Bd f M) : Bd (fun z => -f z) M := by
  have h := hf.cmul (a := -1) (K := 1) (by norm_num)
  simp only [neg_one_mul, one_mul] at h
  exact h

theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → (Dir → ℝ) → ℝ} {M : ℕ → ℝ} (hf : ∀ i, Bd (f i) M) :
    Bd (fun z => ∑ i ∈ s, f i z) fun m => s.card * M m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Bd.zero
  | insert a s ha ih =>
    have h := (hf a).add ih
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine h.mono fun m => le_of_eq ?_
    push_cast
    ring

/-! ## The bounds of `FN₁`, `FN₂` -/

/-- The weight `Σ_e 2dom(f,e)(1 + |d_e|)^L` at `f = (0,i'')`. -/
def Wt (W : LocalTerms N c Cj) (L : ℕ) (i'' : Dir) : ℝ :=
  ∑' e, 2 * YMFlow.Lib.Taylor.dom W (Lib.Laplace.eO i'') e * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e‖) ^ L

theorem Wt_nonneg (W : LocalTerms N c Cj) (L : ℕ) (i'' : Dir) : 0 ≤ Wt W L i'' :=
  tsum_nonneg fun e => mul_nonneg (mul_nonneg (by norm_num) (YMFlow.Lib.Taylor.dom_nonneg W _ e)) (pow_nonneg (by positivity) L)

/-- The weight with the extra factor `1 + |d_e|`. -/
def Wt' (W : LocalTerms N c Cj) (L : ℕ) (i'' : Dir) : ℝ :=
  ∑' e, 2 * YMFlow.Lib.Taylor.dom W (Lib.Laplace.eO i'') e * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e‖) * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e‖) ^ L

theorem Wt'_nonneg (W : LocalTerms N c Cj) (L : ℕ) (i'' : Dir) : 0 ≤ Wt' W L i'' :=
  tsum_nonneg fun e => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (YMFlow.Lib.Taylor.dom_nonneg W _ e)) (by positivity))
    (pow_nonneg (by positivity) L)

/-- A uniform bound for the `(m+L)`-th derivatives of a scaled family. -/
theorem sc_bound {ι : Type*} [Fintype ι] {a : ℝ} {f : ι → ℝ → (Dir → ℝ) → ℝ} (hf : ∀ k, Sc a (f k)) (L : ℕ) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ m k R, 2 ≤ R → ∀ y,
      ‖iteratedFDeriv ℝ (m + L) (f k R) y‖ ≤ B m * R ^ (a - L - m) := by
  choose B hB using fun m => sc_uniform hf (m + L)
  refine ⟨fun m => |B m|, fun m => abs_nonneg _, fun m k R hR y => (hB m k R hR y).trans ?_⟩
  rw [show a - ((m + L : ℕ) : ℝ) = a - L - m by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_pos2 hR _).le

theorem remsum_Bd {L : ℕ} {f : Dir → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {b : ℕ → ℝ}
    (hbn : ∀ m, 0 ≤ b m) (hb : ∀ m i y, ‖iteratedFDeriv ℝ (m + L) (f i) y‖ ≤ b m) (g : Link ℤ)
    (B w : Link ℤ → ℝ) (hs : Summable fun e => B e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L) (hw : ∀ e, |w e| ≤ B e) :
    Bd (fun z => ∑' e, w e * Rem L (f e.2) (-YMFlow.Lib.Misc.dv g e) z) fun m => b m * ∑' e, B e * (1 + ‖YMFlow.Lib.Misc.dv g e‖) ^ L := by
  obtain ⟨h1, h2⟩ := remsum (ι := Link ℤ) (L := L) (f := fun e => f e.2) (fun e => hf e.2) b hbn
    (fun m e y => hb m e.2 y) (YMFlow.Lib.Misc.dv g) B w hs hw
  exact ⟨h1, h2⟩

theorem FN1_Bd (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {B : ℕ → ℝ}
    (hB0 : ∀ m, 0 ≤ B m) (hB : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 4) (F1 χ R k) y‖ ≤
      B m * R ^ ((1 : ℝ) - 4 - m)) {R : ℝ} (hR : 2 ≤ R) (i'' : Dir) (α β : LieIdx N) :
    Bd (FN1 W X χ R i'' α β) fun m =>
      (Finset.univ : Finset (LieIdx N)).card * (Lib.Ward.KB N * (B m * R ^ ((1 : ℝ) - 4 - m) * Wt W 4 i'')) := by
  have hS : ∀ γ, Bd (fun z => ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F1 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z)
      fun m => B m * R ^ ((1 : ℝ) - 4 - m) * Wt W 4 i'' := fun γ =>
    remsum_Bd (contDiff_F1 hχ.1 R) (fun m => mul_nonneg (hB0 m) (rpow_pos2 hR _).le)
      (fun m k y => hB m k R hR y) (Lib.Laplace.eO i'') _ _ (dom_weight2 W (Lib.Laplace.eO i'') 4)
      (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ)
  have h := (Bd.sum Finset.univ fun γ => (hS γ).cmul (a := adMat X α γ) (K := Lib.Ward.KB N)
    (by simpa using Lib.Ward.abs_adMat_pow_le hX (j := 1) (by norm_num) α γ)).neg
  exact h

theorem FN2_Bd (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {B1 B2 B3 : ℕ → ℝ} (hB1' : ∀ m, 0 ≤ B1 m) (hB2' : ∀ m, 0 ≤ B2 m) (hB3' : ∀ m, 0 ≤ B3 m)
    (hB1 : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 2) (F1 χ R k) y‖ ≤ B1 m * R ^ ((1 : ℝ) - 2 - m))
    (hB2 : ∀ m k R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 4) (F2 χ R k) y‖ ≤ B2 m * R ^ ((3 : ℝ) - 4 - m))
    (hB3 : ∀ m (k : Dir × Dir) R, 2 ≤ R → ∀ y, ‖iteratedFDeriv ℝ (m + 3) (Hf χ R k.1 k.2) y‖ ≤
      B3 m * R ^ ((2 : ℝ) - 3 - m))
    {R : ℝ} (hR : 2 ≤ R) (i'' : Dir) (α β : LieIdx N) :
    Bd (FN2 W X χ R i'' α β) fun m =>
      (Finset.univ : Finset (LieIdx N)).card * (Lib.Ward.KB N * (B1 m * R ^ ((1 : ℝ) - 2 - m) * Wt W 2 i'')) +
      (Finset.univ : Finset (LieIdx N)).card * (Lib.Ward.KB N * ((Finset.univ : Finset Dir).card *
        (B3 m * R ^ ((2 : ℝ) - 3 - m) * Wt' W 3 i'') + B2 m * R ^ ((3 : ℝ) - 4 - m) * Wt W 4 i'')) := by
  have hS1 : ∀ γ, Bd (fun z => ∑' e, Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * Rem 2 (F1 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z)
      fun m => B1 m * R ^ ((1 : ℝ) - 2 - m) * Wt W 2 i'' := fun γ =>
    remsum_Bd (contDiff_F1 hχ.1 R) (fun m => mul_nonneg (hB1' m) (rpow_pos2 hR _).le)
      (fun m k y => hB1 m k R hR y) (Lib.Laplace.eO i'') _ _ (dom_weight2 W (Lib.Laplace.eO i'') 2)
      (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ)
  have hS4 : ∀ γ, Bd (fun z => ∑' e, Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * Rem 4 (F2 χ R e.2) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z)
      fun m => B2 m * R ^ ((3 : ℝ) - 4 - m) * Wt W 4 i'' := fun γ =>
    remsum_Bd (contDiff_F2 hχ.1 R) (fun m => mul_nonneg (hB2' m) (rpow_pos2 hR _).le)
      (fun m k y => hB2 m k R hR y) (Lib.Laplace.eO i'') _ _ (dom_weight2 W (Lib.Laplace.eO i'') 4)
      (fun e => Lib.Ward.abs_Kq_le W hX (by norm_num) _ e β γ)
  have hS3 : ∀ γ a, Bd (fun z => ∑' e, (Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e a) *
      Rem 3 (Hf χ R e.2 a) (-YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) z) fun m => B3 m * R ^ ((2 : ℝ) - 3 - m) * Wt' W 3 i'' :=
    fun γ a => remsum_Bd (f := fun i => Hf χ R i a) (fun i => contDiff_Hf hχ.1 R i a)
      (fun m => mul_nonneg (hB3' m) (rpow_pos2 hR _).le) (fun m k y => hB3 m (k, a) R hR y) (Lib.Laplace.eO i'') _ _
      (dom_weight3 W (Lib.Laplace.eO i'') 3) (fun e => abs_Kq_d_le W hX (by norm_num) _ e β γ a)
  have hA1 : ∀ γ, |adMat X α γ| ≤ Lib.Ward.KB N := fun γ => by
    simpa using Lib.Ward.abs_adMat_pow_le hX (j := 1) (by norm_num) α γ
  have hA2 : ∀ γ, |(adMat X ^ 2) α γ| ≤ Lib.Ward.KB N := fun γ => Lib.Ward.abs_adMat_pow_le hX (by norm_num) α γ
  have h1 := (Bd.sum Finset.univ fun γ => (hS1 γ).cmul (hA1 γ)).neg
  have h2 := Bd.sum Finset.univ fun γ => ((Bd.sum Finset.univ fun a => hS3 γ a).add (hS4 γ)).cmul (hA2 γ)
  have h := h1.add h2.neg
  simp only [← sub_eq_add_neg] at h
  exact h

end YMFlow.M3.Proofs.Insert
