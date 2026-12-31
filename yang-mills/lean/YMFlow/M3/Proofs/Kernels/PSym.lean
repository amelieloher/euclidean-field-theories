module

public import YMFlow.M3.Proofs.Kernels.PDef
public import YMFlow.M3.Proofs.Kernels.RayGV

/-!
# l.kernels, helper: the symbols of `p = 𝒫 ⊕ 𝒟*𝒟`, and the hypotheses `NearP`, `VData`

`symF p n` is `q̂_n` on the links and `|h(k)|²` (order zero) on the points, zero between links and points.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff ComplexOrder

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The moments of `vU`: `μ = -1`. -/
lemma vData_vU : VData (vU N) (-1) where
  tik := tik_vU
  mom := momK_vU
  hi n hn := by
    funext u u'
    unfold vU
    split
    · rw [if_neg (by omega)]; rfl
    · rfl
  m0 o τ' γ δ := by
    by_cases h : (0 : ℕ) = 0 ∧ o ≠ none ∧ τ' = none
    · obtain ⟨-, ho, rfl⟩ := h
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      simp only [cKer_v]
      rw [tsum_sg0 i fun _ => (1 : Matrix (LieIdx N) (LieIdx N) ℂ) γ δ, sub_self]
    · simp only [cKer_v_off h, tsum_zero]
  m1 o τ' γ δ a := by
    by_cases h : (0 : ℕ) = 0 ∧ o ≠ none ∧ τ' = none
    · obtain ⟨-, ho, rfl⟩ := h
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      simp only [cKer_v, mul_assoc]
      rw [tsum_sg0 i fun y => (1 : Matrix (LieIdx N) (LieIdx N) ℂ) γ δ * ((uU (some i) none y a : ℝ) : ℂ)]
      simp only [uU_v, MM, Option.some.injEq, true_and, Matrix.one_apply, Pi.neg_apply, Pi.zero_apply]
      push_cast
      rw [unit_cast]
      by_cases h1 : a = i
      · subst h1; by_cases h2 : γ = δ <;> simp [h2]
      · simp [h1, Ne.symm h1]
    · simp only [cKer_v_off h, zero_mul, tsum_zero]
      rw [MM, if_neg]
      rintro ⟨rfl, rfl, -⟩
      exact h ⟨rfl, by simp, rfl⟩
  m2 o τ' γ δ a b := by
    by_cases h : (0 : ℕ) = 0 ∧ o ≠ none ∧ τ' = none
    · obtain ⟨-, ho, rfl⟩ := h
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      simp only [cKer_v, mul_assoc]
      rw [tsum_sg0 i fun y => (1 : Matrix (LieIdx N) (LieIdx N) ℂ) γ δ * (((uU (some i) none y a : ℝ) : ℂ) *
        ((uU (some i) none y b : ℝ) : ℂ))]
      simp only [uU_v, Pi.neg_apply, Pi.zero_apply]
      push_cast
      rw [unit_cast, unit_cast]
      by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2]; norm_num
    · simp only [cKer_v_off h, zero_mul, tsum_zero]

/-! ## The symbols of `p` -/

lemma symb_zero' {p : Pt ℤ → ℂ} (h : ∀ y, p y = 0) (u : Pt ℤ → Dir → ℝ) (k : Dir → ℝ) : symb p u k = 0 := by
  simp [symb, h]

lemma symF_LL (W : LocalTerms N c Cj) (X : Lie N) {n : ℕ} (hn : n ≤ 2) (k : Dir → ℝ) (i j : Dir) (α β : LieIdx N) :
    symF (pU W X) n k (some i, α) (some j, β) = qh W X n k (i, α) (j, β) := by
  show symb (cKer padL padL (pU W X n) (some i) (some j) α β) (uU (some i) (some j)) k = _
  rw [symb_eq_gS, qh, Matrix.of_apply, Lib.Torus.gS, Lib.Torus.gS, ← (inj_neg_link j).tsum_eq]
  · exact tsum_congr fun y => by rw [cKer_link W X hn, uU_link]
  · intro e' he'
    refine ⟨-e'.1, ?_⟩
    by_contra hc
    apply he'
    have h2 : e'.2 ≠ j := fun h2 => hc (by beta_reduce; rw [← h2, neg_neg])
    simp [Lib.Torus.ph, Lib.Laplace.cc, Lib.OneStep.wv, h2]

lemma symF_LP (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (k : Dir → ℝ) (i : Dir) (α β : LieIdx N) :
    symF (pU W X) n k (some i, α) (none, β) = 0 :=
  symb_zero' (fun y => by show ((pU W X n (0, some i) (-y, none) α β : ℝ) : ℂ) = 0; rw [pU_LP]; simp) _ _

lemma symF_PL (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (k : Dir → ℝ) (i : Dir) (α β : LieIdx N) :
    symF (pU W X) n k (none, α) (some i, β) = 0 :=
  symb_zero' (fun y => by show ((pU W X n (0, none) (-y, some i) α β : ℝ) : ℂ) = 0; rw [pU_PL]; simp) _ _

lemma kdot_pt (k : Dir → ℝ) (y : Pt ℤ) : M3.Extension.kdot k (uU none none y) = ∑ a, k a * (y a : ℝ) := by
  unfold M3.Extension.kdot
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show uU none none y a = (y a : ℝ) + (0 : Dir → ℝ) a - (0 : Dir → ℝ) a from rfl]
  simp

/-- `Σ_y s(e,-y)G(y)` for a link `e`. -/
lemma tsum_sg1 (e : Link ℤ) (G : Pt ℤ → ℂ) : ∑' y, (Lib.Taylor.sg e (-y) : ℂ) * G y = G (-e.tgt) - G (-e.1) := by
  have hne : -e.1 ≠ -e.tgt := fun h => Lib.Torus.tgt_ne e (neg_injective h).symm
  rw [tsum_eq_sum (s := {-e.1, -e.tgt}) (fun y hy => ?_), Finset.sum_pair hne]
  · simp only [neg_neg, Lib.Laplace.sg_fst, Lib.Laplace.sg_tgt]
    push_cast; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have h1 : -y ≠ e.1 := fun h' => hy.1 (by rw [← h', neg_neg])
    have h2 : -y ≠ e.tgt := fun h' => hy.2 (by rw [← h', neg_neg])
    simp [Lib.Taylor.sg, h1, h2]

lemma summable_sg1 (e : Link ℤ) (G : Pt ℤ → ℂ) : Summable fun y => (Lib.Taylor.sg e (-y) : ℂ) * G y := by
  refine summable_of_ne_finset_zero (s := {-e.1, -e.tgt}) fun y hy => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have h1 : -y ≠ e.1 := fun h' => hy.1 (by rw [← h', neg_neg])
  have h2 : -y ≠ e.tgt := fun h' => hy.2 (by rw [← h', neg_neg])
  simp [Lib.Taylor.sg, h1, h2]

/-- `Σ_y lapS(0,-y)G(y)`. -/
lemma tsum_lapS (G : Pt ℤ → ℂ) : ∑' y, (lapS 0 (-y) : ℂ) * G y = ∑ i : Dir, (2 * G 0 - G (unit i) - G (-unit i)) := by
  have h : ∀ y, (lapS 0 (-y) : ℂ) * G y = ∑ i : Dir, ((Lib.Taylor.sg (0 - unit i, i) (-y) : ℂ) * G y -
      (Lib.Taylor.sg (0, i) (-y) : ℂ) * G y) := fun y => by
    rw [lapS]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h]
  rw [Summable.tsum_finsetSum fun i _ => (summable_sg1 _ G).sub (summable_sg1 _ G)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(summable_sg1 _ G).tsum_sub (summable_sg1 _ G), tsum_sg1, tsum_sg1]
  simp [Link.tgt]
  ring

/-- The symbol of the Laplacian. -/
lemma symb_lapS (k : Dir → ℝ) : symb (fun y => (lapS 0 (-y) : ℂ)) (uU none none) k = (hsq k : ℂ) := by
  simp only [symb, kdot_pt]
  rw [tsum_lapS fun y => Complex.exp (-(I * ((∑ a, k a * (y a : ℝ) : ℝ) : ℂ)))]
  have hu : ∀ i : Dir, ∑ a, k a * ((unit i : Pt ℤ) a : ℝ) = k i := Lib.Laplace.sum_unit k
  have hu' : ∀ i : Dir, ∑ a, k a * ((-unit i : Pt ℤ) a : ℝ) = -k i := fun i => by
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hu]
  simp only [hu, hu', Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero]
  rw [Lib.Misc.hsq_eq_Symbols]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : Complex.exp (-(I * (k i : ℂ))) = Complex.exp (-(k i : ℂ) * I) := by congr 1; ring
  have e2 : Complex.exp (-(I * -(k i : ℂ))) = Complex.exp ((k i : ℂ) * I) := by congr 1; ring
  rw [e1, e2, Complex.cos]
  ring

lemma symF_PP (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (k : Dir → ℝ) (α β : LieIdx N) :
    symF (pU W X) n k (none, α) (none, β) = if n = 0 then (hsq k : ℂ) * (1 : Matrix (LieIdx N) (LieIdx N) ℂ) α β
      else 0 := by
  by_cases hn : n = 0
  swap
  · rw [if_neg hn]; exact symb_zero' (fun y => by rw [cKer_pt, if_neg hn]) _ _
  subst hn
  rw [if_pos rfl, ← symb_lapS]
  show symb (cKer padL padL (pU W X 0) none none α β) (uU none none) k = _
  simp only [symb, cKer_pt, if_true]
  rw [← tsum_mul_right]
  exact tsum_congr fun y => by ring

/-! ## The classes near `0` -/

lemma lapS_neg (y : Pt ℤ) : lapS 0 (-y) = lapS 0 y := by
  unfold lapS
  refine Finset.sum_congr rfl fun i _ => ?_
  have a1 : (-y = 0) = (y = 0) := propext neg_eq_zero
  have a2 : (-y = -unit i) = (y = unit i) := propext neg_inj
  have a3 : (-y = unit i) = (y = -unit i) := propext neg_eq_iff_eq_neg
  simp only [Lib.Taylor.sg, Link.tgt, zero_sub, zero_add, neg_add_cancel, a1, a2, a3]
  ring

/-- `|h|² - |k|² ∈ S⁴`. -/
lemma isSy_hsq : IsSy 4 fun k => (hsq k : ℂ) - (esq k : ℂ) := by
  have hm : Mom (fun y => (lapS 0 (-y) : ℂ)) (uU none none) :=
    mom_of_support lapN (fun y hy => by rw [lapS_support hy]; simp) _
  have hL : ∀ (y : Pt ℤ) (v : Dir → ℝ), Lib.Torus.Ld (uU none none y) v = ∑ a, v a * (y a : ℝ) := fun y v => by
    rw [Lib.Torus.Ld_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show uU none none y a = (y a : ℝ) + (0 : Dir → ℝ) a - (0 : Dir → ℝ) a from rfl]
    simp
  have hu : ∀ (v : Dir → ℝ) (i : Dir), ∑ a, v a * ((unit i : Pt ℤ) a : ℝ) = v i := Lib.Laplace.sum_unit
  have hu' : ∀ (v : Dir → ℝ) (i : Dir), ∑ a, v a * ((-unit i : Pt ℤ) a : ℝ) = -v i := fun v i => by
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hu]
  have h0 : ∑' y, (lapS 0 (-y) : ℂ) = 0 := by
    have := tsum_lapS fun _ => 1
    simp only [mul_one] at this
    rw [this]; norm_num
  have hB : ∀ v w : Dir → ℝ, ∑' y, (lapS 0 (-y) : ℂ) * (Lib.Torus.Ld (uU none none y) v : ℂ) *
      (Lib.Torus.Ld (uU none none y) w : ℂ) = ((-2 * 1 * ∑ a, v a * w a : ℝ) : ℂ) := fun v w => by
    simp only [hL, mul_assoc]
    rw [tsum_lapS fun y => ((∑ a, v a * (y a : ℝ) : ℝ) : ℂ) * ((∑ a, w a * (y a : ℝ) : ℝ) : ℂ)]
    simp only [hu, hu', Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc := hm.hc
  have hs : ∀ y : Pt ℤ, lapS 0 (- -y) = lapS 0 (-y) := fun y => lapS_neg _
  have hb := fun m k => Lib.Torus.symbol_bound0 (fun y => (lapS 0 (-y) : ℂ)) (uU none none) hc (Equiv.neg (Pt ℤ))
    (fun y => by show ((lapS 0 (- -y) : ℝ) : ℂ) = _; rw [hs]) (fun y => by
      funext a
      show ((-y : Pt ℤ) a : ℝ) + (0 : Dir → ℝ) a - (0 : Dir → ℝ) a = -((y a : ℝ) + (0 : Dir → ℝ) a - (0 : Dir → ℝ) a)
      simp) 1 h0 hB m k
  have e : (fun k => (hsq k : ℂ) - (esq k : ℂ)) = fun k => Lib.Torus.gS (fun y => (lapS 0 (-y) : ℂ)) (uU none none) k -
      ((1 * esq k : ℝ) : ℂ) := by
    funext k; rw [← symb_lapS, symb_eq_gS, one_mul]
  rw [e]
  refine isSy_of_global ?_ 4 (fun m => ∑' y, ‖(lapS 0 (-y) : ℂ)‖ * (4 * ‖uU none none y‖) ^ max m 4) fun m k =>
    (hb m k).trans (mul_le_mul_of_nonneg_left (Lib.Laplace.norm_pow_le_enorm4 k _) (tsum_nonneg fun _ => by positivity))
  rw [← symb_eq_gS]
  exact (contDiff_symb hm).sub (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Lib.Torus.contDiff_esq))

variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

lemma one_some (i j : Dir) (α β : LieIdx N) : (1 : Matrix (Ui N) (Ui N) ℂ) (some i, α) (some j, β) =
    (1 : Matrix (Lib.Misc.Ix N) (Lib.Misc.Ix N) ℂ) (i, α) (j, β) := by
  simp [Matrix.one_apply]

lemma near0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    IsSy 4 fun k => symF (pU (Fd.Winf 0).toLocalTerms X) 0 k - rc X 0 k := by
  refine isSy_of_entries ?_
  rintro ⟨o, α⟩ ⟨o', β⟩
  cases o with
  | none =>
    cases o' with
    | none =>
      have := isSy_hsq.mul (isSy_const ((1 : Matrix (LieIdx N) (LieIdx N) ℂ) α β))
      rw [add_zero] at this
      refine this.congr fun k _ => ?_
      simp only [Matrix.sub_apply, symF_PP, if_true, rc, esqC, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Prod.mk.injEq, true_and]
      ring
    | some j =>
      refine (isSy_zero 4).congr fun k _ => ?_
      simp [symF_PL, rc]
  | some i =>
    cases o' with
    | none =>
      refine (isSy_zero 4).congr fun k _ => ?_
      simp [symF_LP, rc]
    | some j =>
      refine (isSy_qh0 Fd hX (i, α) (j, β)).congr fun k _ => ?_
      simp only [Matrix.sub_apply, symF_LL _ _ (Nat.zero_le 2), rc, esqC, Matrix.smul_apply, smul_eq_mul, one_some]

lemma near1 (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    IsSy 2 fun k => symF (pU (Fd.Winf 0).toLocalTerms X) 1 k - rc X 1 k := by
  refine isSy_of_entries ?_
  rintro ⟨o, α⟩ ⟨o', β⟩
  cases o with
  | none =>
    cases o' with
    | none =>
      refine (isSy_zero 2).congr fun k _ => ?_
      simp [symF_PP, rc, BU, OmU]
    | some j =>
      refine (isSy_zero 2).congr fun k _ => ?_
      simp [symF_PL, rc, BU, OmU]
  | some i =>
    cases o' with
    | none =>
      refine (isSy_zero 2).congr fun k _ => ?_
      simp [symF_LP, rc, BU, OmU]
    | some j =>
      refine (isSy_qh1 hI Fd hX (i, α) (j, β)).congr fun k _ => ?_
      simp only [Matrix.sub_apply, symF_LL _ _ (by norm_num : 1 ≤ 2), rc, BU, Matrix.of_apply, OmU, Bm]

lemma near2 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : IsSy 0 (symF (pU W X) 2) := by
  refine isSy_of_entries ?_
  rintro ⟨o, α⟩ ⟨o', β⟩
  cases o with
  | none =>
    cases o' with
    | none => exact (isSy_zero 0).congr fun k _ => by simp [symF_PP]
    | some j => exact (isSy_zero 0).congr fun k _ => by simp [symF_PL]
  | some i =>
    cases o' with
    | none => exact (isSy_zero 0).congr fun k _ => by simp [symF_LP]
    | some j => exact (isSy_qh2 W hX (i, α) (j, β)).congr fun k _ => by rw [symF_LL _ _ le_rfl]

/-- Coercivity of the padded symbol. -/
lemma coercive_p0 (hK : M2.KmAll.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ k ∈ Om, ∀ x : Ui N → ℂ, c0 * hsq k * ∑ p, ‖x p‖ ^ 2 ≤
      (star x ⬝ᵥ Matrix.mulVec (symF (pU (Fd.Winf 0).toLocalTerms X) 0 k) x).re := by
  obtain ⟨c0, hc0, hc⟩ := coercive_qh0 hK Fd hX
  refine ⟨min c0 1, lt_min hc0 one_pos, fun k hk x => ?_⟩
  have hh := (hsq_pos hk).le
  have e : star x ⬝ᵥ Matrix.mulVec (symF (pU (Fd.Winf 0).toLocalTerms X) 0 k) x =
      (star fun p : Lib.Misc.Ix N => x (some p.1, p.2)) ⬝ᵥ Matrix.mulVec (qh (Fd.Winf 0).toLocalTerms X 0 k)
        (fun p : Lib.Misc.Ix N => x (some p.1, p.2)) + ∑ α, ((hsq k * ‖x (none, α)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_option, symF_PP, symF_PL, symF_LP,
      symF_LL _ _ (Nat.zero_le 2), if_true, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Matrix.one_apply_ne hβ.symm]) (by simp),
      Matrix.one_apply_eq, mul_one, mul_left_comm, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [e, Complex.add_re, Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_option, mul_add]
  simp only [Complex.ofReal_re]
  rw [add_comm, ← Finset.mul_sum]
  refine add_le_add (le_trans ?_ (hc k _)) ?_
  · rw [Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hh)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
    calc min c0 1 * hsq k ≤ 1 * hsq k := mul_le_mul_of_nonneg_right (min_le_right _ _) hh
      _ = hsq k := one_mul _

/-- **The hypotheses on the symbols of `p`.** -/
theorem nearP_pU (hK : M2.KmAll.Stmt N ε K) (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N}
    (hX : ‖X‖ ≤ 1) : NearP X (pU (Fd.Winf 0).toLocalTerms X) where
  d0 := near0 Fd hX
  d1 := near1 hI Fd hX
  sd := by
    have h0 : IsSy 2 (symF (pU (Fd.Winf 0).toLocalTerms X) 0) :=
      (((near0 Fd hX).mono (by norm_num : (2 : ℝ) ≤ 4)).add (symData_rc X).1).congr fun k _ => by
        show symF (pU (Fd.Winf 0).toLocalTerms X) 0 k - rc X 0 k + rc X 0 k = _; rw [sub_add_cancel]
    have h1 : IsSy 0 (symF (pU (Fd.Winf 0).toLocalTerms X) 1) :=
      (((near1 hI Fd hX).mono (by norm_num : (0 : ℝ) ≤ 2)).add (symData_rc X).2.1).congr fun k _ => by
        show symF (pU (Fd.Winf 0).toLocalTerms X) 1 k - rc X 1 k + rc X 1 k = _; rw [sub_add_cancel]
    obtain ⟨c0, hc0, hc⟩ := coercive_p0 hK Fd hX
    have hl : ∀ k ∈ Om, 0 < c0 * hsq k := fun k hk => mul_pos hc0 (hsq_pos hk)
    refine ⟨h0, h1, near2 _ hX, fun k hk => (coercive_inv (hl k hk) (hc k hk)).1,
      h0.inv_coercive hl hc (c0 := c0 / 4) (by positivity) fun k _ hk1 => ?_⟩
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := hsq_ge hk1
    calc c0 / 4 * ‖k‖ ^ 2 = c0 * (‖k‖ ^ 2 / 4) := by ring
      _ ≤ c0 * hsq k := mul_le_mul_of_nonneg_left this hc0.le

end YMFlow.M3.Proofs.Kernels
