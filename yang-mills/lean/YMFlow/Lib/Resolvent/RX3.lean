module

public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Critical.Critical10
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.RX2

/-!
# YMFlow.Lib.Resolvent.RX3

Library subject `Resolvent`: declarations used by other proofs (`Joint.Gap7.k_xi`, `Joint.KfQ_mul_fineD`)
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Gal1`
- `YMFlow.M3.Proofs.Joint.Gal2`
- `YMFlow.M3.Proofs.Joint.KfB`
- `YMFlow.M3.Proofs.Joint.Gal3`
- `YMFlow.M3.Proofs.Joint.Gal4`
- `YMFlow.M3.Proofs.Joint.Gal5`
- `YMFlow.M3.Proofs.Joint.Sym`
- `YMFlow.M3.Proofs.Joint.PairP`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Joint.Gal1`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## The identity kernels -/

open scoped Classical in
theorem intOne_adj (b : ℕ) : (intOne (N := N) b).adj = intOne b := by
  funext n x x'
  simp only [TKer.adj, intOne]
  by_cases h : x' = x
  · subst h; split_ifs <;> simp
  · rw [if_neg (by tauto), if_neg (by tauto), Matrix.transpose_zero]

open scoped Classical in
/-- `intOne·F = F` when the rows of `F` at the points of `bℤ⁴` vanish. -/
theorem intOne_mul {b : ℕ} {S : Type} (F : TKer N (Pt ℤ) S) (hF : ∀ n x s, InCoarseZ b x → F n x s = 0) :
    (intOne b).mul F = F := by
  funext n x s
  have key : ∀ (a c : Fin 3), (∑' s', intOne (N := N) b a x s' * F c s' s) =
      if a = 0 ∧ ¬ InCoarseZ b x then F c x s else 0 := fun a c => by
    rw [tsum_eq_single x fun s' hs' => by simp [intOne, Ne.symm hs']]
    simp only [intOne, true_and]
    split_ifs <;> simp_all
  unfold TKer.mul
  simp only [key]
  by_cases hx : InCoarseZ b x
  · simp [hx, hF n x s hx]
  · fin_cases n <;> simp [Fin.sum_univ_three, hx]

open scoped Classical in
/-- `F·intOne = F` when the columns of `F` at the points of `bℤ⁴` vanish. -/
theorem mul_intOne {b : ℕ} {S : Type} (F : TKer N S (Pt ℤ)) (hF : ∀ n s x, InCoarseZ b x → F n s x = 0) :
    F.mul (intOne b) = F := by
  have h := intOne_mul (b := b) F.adj fun n x s hx => by simp [TKer.adj, hF n s x hx]
  have := congrArg TKer.adj h
  rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions, intOne_adj] at this

/-! ## The gapped inverse -/

section Gapped

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem hb0 : 0 < K.b := K.b_pos

/-- The fine links and points are weighted. -/
theorem wL : IsWt (wS (N := N) (fineLinkSites K.b)) := isWt_fineLink (hb0 K)

theorem wP : IsWt (wS (N := N) (finePtSites K.b)) := isWt_finePt (hb0 K)

theorem locD : Loc (fineLinkSites K.b) (finePtSites K.b) (fineD (N := N) K.b X) := ll_fineD (hb0 K) X

theorem L_adj : ((fineD K.b X).adj.mul (fineD K.b X)).adj = (fineD K.b X).adj.mul (fineD K.b X) := by
  rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions]

variable {K X} {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S)
include hS

theorem locS : Loc (finePtSites K.b) (finePtSites K.b) S := ll_of_exp hS.2.1

theorem locDp : Loc (finePtSites K.b) (fineLinkSites K.b) (DcircPlus K X S) :=
  (locS hS).mul (wP K) (wP K) (wL K) (locD K X).adj

theorem locP : Loc (fineLinkSites K.b) (fineLinkSites K.b) ((fineD K.b X).mul (DcircPlus K X S)) :=
  (locD K X).mul (wL K) (wP K) (wL K) (locDp hS)

/-- **`S∘* = S∘`**: the two-sided inverse of the symmetric `𝒟∘*𝒟∘` is symmetric. -/
theorem S_adj : S.adj = S := by
  have hc : ∀ n y x, InCoarseZ K.b x → S.adj n y x = 0 := fun n y x hx => by
    simp [TKer.adj, hS.1 n x y (Or.inl hx)]
  have hr : ∀ n x y, InCoarseZ K.b x → S n x y = 0 := fun n x y hx => hS.1 n x y (Or.inl hx)
  have hl : S.adj.mul ((fineD K.b X).adj.mul (fineD K.b X)) = intOne K.b := by
    have := congrArg TKer.adj hS.2.2.2.2.2
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, L_adj K X, intOne_adj] at this
  calc S.adj = S.adj.mul (intOne K.b) := (mul_intOne _ hc).symm
    _ = S.adj.mul (((fineD K.b X).adj.mul (fineD K.b X)).mul S) := by rw [hS.2.2.2.2.2]
    _ = (S.adj.mul ((fineD K.b X).adj.mul (fineD K.b X))).mul S :=
        (assoc_dlg' (wP K) (wP K) ((locS hS).adj.rd (wP K))
          (((locD K X).adj.mul (wP K) (wL K) (wP K) (locD K X))) ((locS hS).cd (wP K)).cg).symm
    _ = S := by rw [hl, intOne_mul _ hr]

/-- **`P* = P`.** -/
theorem P_adj : ((fineD K.b X).mul (DcircPlus K X S)).adj = (fineD K.b X).mul (DcircPlus K X S) := by
  unfold DcircPlus
  rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_mul_Kernels,
    YMFlow.Lib.SUChart.adj_adj_Compositions, S_adj hS,
    assoc_dlg' (wP K) (wP K) ((locD K X).rd (wL K)) (locS hS) ((locD K X).adj.cd (wL K)).cg]

/-- **`Π* = Π`.** -/
theorem Pi_adj : (PiCirc K X S).adj = PiCirc K X S := by
  unfold PiCirc
  rw [YMFlow.Lib.SUChart.adj_sub, YMFlow.Lib.Resolvent.adj_one, P_adj hS]

end Gapped

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Gal2`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' S''' : Type}

/-! ## Labels of kernels with finite rows or columns -/

theorem lab_zero_of_finR {H : TKer N S'' S'''} (hH : ∀ s''', {s'' | ∃ c, H c s'' s''' ≠ 0}.Finite)
    (q : S''' × LieIdx N) (r : S'' × LieIdx N)
    (hr : r ∉ ((hH q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset) : tl H.lab r q = 0 := by
  refine T3.ext fun n => ?_
  rw [tl_lab_apply]
  by_contra h
  refine hr ((Set.Finite.mem_toFinset _).2 ⟨⟨n, fun h' => h ?_⟩, Set.mem_univ _⟩)
  rw [h']
  rfl

theorem lab_zero_of_finL {F : TKer N S S'} (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite)
    (p : S × LieIdx N) (r : S' × LieIdx N)
    (hr : r ∉ ((hF p.1).prod (Set.finite_univ (α := LieIdx N))).toFinset) : tl F.lab p r = 0 := by
  refine T3.ext fun n => ?_
  rw [tl_lab_apply]
  by_contra h
  refine hr ((Set.Finite.mem_toFinset _).2 ⟨⟨n, fun h' => h ?_⟩, Set.mem_univ _⟩)
  rw [h']
  rfl

theorem nn_finR {F : TKer N S S'} {G : TKer N S' S''} (hG : ∀ s'', {s' | ∃ b, G b s' s'' ≠ 0}.Finite) :
    NN F G := fun p q =>
  summable_of_ne_finset_zero (s := ((hG q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset) fun r hr => by
    rw [lab_zero_of_finR hG q r hr, n3_zero, mul_zero]

theorem nn_finL {F : TKer N S S'} {G : TKer N S' S''} (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) :
    NN F G := fun p q =>
  summable_of_ne_finset_zero (s := ((hF p.1).prod (Set.finite_univ (α := LieIdx N))).toFinset) fun r hr => by
    rw [lab_zero_of_finL hF p r hr, n3_zero, zero_mul]

theorem finite_one_row [DecidableEq S] (s : S) : {s' | ∃ a, (TKer.one : TKer N S S) a s s' ≠ 0}.Finite :=
  (Set.finite_singleton s).subset fun s' ⟨a, ha⟩ => by
    by_contra h
    exact ha (by simp only [TKer.one]; rw [if_neg fun h' => h h'.2.symm])

theorem finite_one_col [DecidableEq S] (s' : S) : {s | ∃ a, (TKer.one : TKer N S S) a s s' ≠ 0}.Finite :=
  (Set.finite_singleton s').subset fun s ⟨a, ha⟩ => by
    by_contra h
    exact ha (by simp only [TKer.one]; rw [if_neg fun h' => h h'.2])

/-! ## The identity, zero and distributivity -/

theorem one_mul' [DecidableEq S] (F : TKer N S S') : (TKer.one : TKer N S S).mul F = F := by
  classical
  refine ext_lab ?_
  rw [NN.mul_lab (nn_finL finite_one_row), one_lab, mm_one_left]

theorem mul_one' [DecidableEq S'] (F : TKer N S S') : F.mul (TKer.one : TKer N S' S') = F := by
  classical
  refine ext_lab ?_
  rw [NN.mul_lab (nn_finR finite_one_col), one_lab, mm_one_right]

theorem zero_mul' (F : TKer N S' S'') : (0 : TKer N S S').mul F = 0 := by
  funext n s s''
  unfold TKer.mul
  simp

theorem adj_add' (F G : TKer N S S') : (F + G).adj = F.adj + G.adj := by
  funext n s' s
  simp [TKer.adj, Matrix.transpose_add]

theorem adj_zero' : (0 : TKer N S S').adj = 0 := by
  funext n s' s
  simp [TKer.adj]

theorem mul_sub_of (F : TKer N S S') (G H : TKer N S' S'') (hG : F.MulSummable G) (hH : F.MulSummable H) :
    F.mul (G - H) = F.mul G - F.mul H :=
  funext fun n => funext fun s => funext fun s'' => YMFlow.Lib.Series.mul_sub_eq F G H hG hH n s s''

theorem sub_mul_of (A B : TKer N S S') (C : TKer N S' S'') (hA : A.MulSummable C) (hB : B.MulSummable C) :
    (A - B).mul C = A.mul C - B.mul C := by
  funext n s s''
  unfold TKer.mul
  simp only [Pi.sub_apply, Matrix.sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact (summable_mat_of_mulSummable hA a b s s'').tsum_sub (summable_mat_of_mulSummable hB a b s s'')
  · simp

theorem neg_mul' (A : TKer N S S') (C : TKer N S' S'') : (-A).mul C = -A.mul C := by
  funext n s s''
  unfold TKer.mul
  simp only [Pi.neg_apply, Matrix.neg_mul, tsum_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-! ## Finite rows and columns of products -/

theorem mul_ne_zero_imp {F : TKer N S S'} {G : TKer N S' S''} {n : Fin 3} {s : S} {s'' : S''}
    (h : F.mul G n s s'' ≠ 0) : ∃ s', (∃ a, F a s s' ≠ 0) ∧ ∃ b, G b s' s'' ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  unfold TKer.mul
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs
  · refine (tsum_congr fun s' => ?_).trans tsum_zero
    by_cases h1 : F a s s' = 0
    · rw [h1, zero_mul]
    · rw [hc s' ⟨a, h1⟩ b, mul_zero]
  · rfl

theorem finite_mul_col {F : TKer N S S'} {G : TKer N S' S''}
    (hF : ∀ s', {s | ∃ a, F a s s' ≠ 0}.Finite) (hG : ∀ s'', {s' | ∃ b, G b s' s'' ≠ 0}.Finite) (s'' : S'') :
    {s | ∃ n, F.mul G n s s'' ≠ 0}.Finite :=
  ((hG s'').biUnion fun s' _ => hF s').subset fun _ ⟨_, hn⟩ => by
    obtain ⟨s', h1, h2⟩ := mul_ne_zero_imp hn
    exact Set.mem_biUnion h2 h1

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.KfB`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_fineX_le_of {b : ℕ} (hb : 0 < b) {X : Lie N} (hX : ‖X‖ ≤ 1) : ‖fineX b X‖ ≤ 1 := by
  unfold fineX
  have h1 := one_le_cast hb
  have h2 : ((b : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg X]

/-- **`𝒦` is symmetric** at every order. -/
theorem Kker_adj (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W X).adj = Kker W X := by
  funext n e e'
  show (Kker W X n e' e).transpose = Kker W X n e e'
  rw [YMFlow.Lib.Taylor.Kker_eq W hX, YMFlow.Lib.Taylor.Kker_eq W hX, ← YMFlow.Lib.Taylor.tcM_transpose]
  simp only [YMFlow.Lib.Critical.Kt_symm W X _ e' e]

theorem vd_sub {α : Type} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {u u' : α → T3} (h : Vd w u) (h' : Vd w u') :
    Vd w fun a => u a - u' a := fun K => by
  obtain ⟨C, hC, h1⟩ := h K
  obtain ⟨C', hC', h2⟩ := h' K
  refine ⟨C + C', by positivity, fun a => ?_⟩
  have hp := pow_nonneg (hw a) K
  calc n3 (u a - u' a) * w a ^ K ≤ (n3 (u a) + n3 (u' a)) * w a ^ K :=
        mul_le_mul_of_nonneg_right (n3_sub_le _ _) hp
    _ = n3 (u a) * w a ^ K + n3 (u' a) * w a ^ K := by ring1
    _ ≤ C + C' := add_le_add (h1 a) (h2 a)

/-- `1 + |x| ≤ 2(1 + |y|)(1 + ‖y - x‖)`. -/
theorem one_add_enorm4_le_mul (x y : Dir → ℝ) :
    1 + enorm4 x ≤ 2 * (1 + enorm4 y) * (1 + ‖y - x‖) := by
  have h1 : enorm4 x ≤ enorm4 y + enorm4 (x - y) := by
    have := YMFlow.Lib.Taylor.enorm4_add_le y (x - y)
    rwa [add_sub_cancel] at this
  have h2 : enorm4 (x - y) ≤ 2 * ‖y - x‖ := by
    refine YMFlow.Lib.Misc.enorm4_le_of (norm_nonneg _) fun i => ?_
    rw [← norm_sub_rev, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (x - y) i
  have hy := YMFlow.Lib.Misc.enorm4_nonneg y
  have hn := norm_nonneg (y - x)
  nlinarith [mul_nonneg hy hn]

/-- The entries of `𝒫𝒫` at the labels of a column. -/
theorem n3_PPk_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e'' : Link ℤ) (α β : LieIdx N) :
    n3 (tl (YMFlow.Lib.Critical.PPk W X).lab (e, α) (e'', β)) ≤
      9 * YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2) := by
  have h : ∀ n : Fin 3, |tl (YMFlow.Lib.Critical.PPk W X).lab (e, α) (e'', β) n| ≤
      3 * YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N) ^ 2) := fun n => by
    rw [tl_lab_apply]
    exact (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans (YMFlow.Lib.Critical.mx_PPk_le W hX n e e'')
  refine (n3_le_of _ _ h).trans (le_of_eq ?_)
  ring1

/-- **The columns of `𝒦` decay**, on sites with the positions `b⁻¹m_e`. -/
theorem cd_Kker (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {b : ℕ} (hb : 0 < b) {dS : SiteData (Link ℤ)}
    (hpos : ∀ e, dS.pos e = (b : ℝ)⁻¹ • midpt e) : CD dS (Kker W X) := by
  rintro ⟨e'', β⟩
  rw [YMFlow.Lib.Critical.Kker_split W hX, tl_sub]
  refine vd_sub (wS_nonneg dS) ?_ (vd_of_fin ?_ (wS_nonneg dS))
  · intro K
    set B := 1 + enorm4 (midpt e'')
    have hB : 1 ≤ B := by simp only [B]; linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e'')]
    have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
    have hm1 := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
    have hs := YMFlow.Lib.Taylor.summable_dom_weight W e'' (K + 4)
    set T := ∑' e, YMFlow.Lib.Taylor.dom W e'' e * (1 + ‖midpt e'' - midpt e‖) ^ (K + 4)
    set E := 9 * YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * B ^ 4 * (2 * B) ^ (K + 4)
    have hE : 0 ≤ E := by positivity
    refine ⟨E * T, mul_nonneg hE (tsum_nonneg fun e => mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg W e'' e)
      (by positivity)), fun p => ?_⟩
    obtain ⟨e, α⟩ := p
    set A := 1 + enorm4 (midpt e)
    have hA1 : 1 ≤ A := by simp only [A]; linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
    set d := 1 + ‖midpt e'' - midpt e‖
    have hd : 1 ≤ d := by simp only [d]; linarith [norm_nonneg (midpt e'' - midpt e)]
    have hdom := YMFlow.Lib.Taylor.dom_nonneg W e'' e
    have hAd : A ≤ 2 * B * d := one_add_enorm4_le_mul _ _
    have hw : wS dS (e, α) ≤ A := by
      unfold wS
      rw [hpos, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
      have := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
      have hi : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_cast hb)
      simp only [A]; nlinarith
    have hk : 1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt e'')| * YMFlow.Lib.Taylor.KA N ≤
        (1 + YMFlow.Lib.Taylor.KA N) * (A * B) ^ 2 := by
      have := abs_kU_le' (midpt e) (midpt e'')
      have h0 := abs_nonneg (YMFlow.Lib.Misc.kU (midpt e) (midpt e''))
      nlinarith [mul_nonneg h0 hKA]
    have hT : YMFlow.Lib.Taylor.dom W e'' e * d ^ (K + 4) ≤ T :=
      hs.le_tsum e fun e _ => mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg W e'' e) (by positivity)
    have hw0 : 0 ≤ wS dS (e, α) := wS_nonneg dS _
    calc n3 (tl (YMFlow.Lib.Critical.PPk W X).lab (e, α) (e'', β)) * wS dS (e, α) ^ K
        ≤ 9 * YMFlow.Lib.Taylor.dom W e'' e * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
            ((1 + YMFlow.Lib.Taylor.KA N) * (A * B) ^ 2) ^ 2) * A ^ K := by
          refine mul_le_mul ((n3_PPk_le W hX e e'' α β).trans ?_) (pow_le_pow_left₀ hw0 hw K) (by positivity)
            (by positivity)
          gcongr
      _ = 9 * YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * B ^ 4 *
            (YMFlow.Lib.Taylor.dom W e'' e * A ^ (K + 4)) := by ring1
      _ ≤ 9 * YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * B ^ 4 *
            (YMFlow.Lib.Taylor.dom W e'' e * (2 * B * d) ^ (K + 4)) := by
          gcongr
      _ = E * (YMFlow.Lib.Taylor.dom W e'' e * d ^ (K + 4)) := by rw [mul_pow (2 * B) d (K + 4)]; simp only [E]; ring1
      _ ≤ E * T := mul_le_mul_of_nonneg_left hT hE
  · refine ((YMFlow.Lib.Misc.sL e''.1 ∪ YMFlow.Lib.Misc.sL e''.tgt).finite_toSet.prod
      (Set.finite_univ (α := LieIdx N))).subset fun p hp => ?_
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hc
    refine hp (T3.ext fun n => ?_)
    rw [tl_lab_apply, YMFlow.Lib.Critical.DDk_zero X n hc]
    rfl

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Gal3`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## Finite balls of links and cells -/

theorem finite_link_ball {a : ℝ} (ha : 0 < a) (c : Dir → ℝ) (r : ℝ) :
    {e : Link ℤ | enorm4 (a • midpt e - c) ≤ r}.Finite := by
  set B : ℝ := (r + enorm4 c) / a + 1
  have hbox : {x : Pt ℤ | ∀ i, |(x i : ℝ)| ≤ B}.Finite := by
    refine (Set.Finite.pi (t := fun _ => Set.Icc (-⌈B⌉) ⌈B⌉) fun _ => Set.finite_Icc _ _).subset fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro i
    have h := abs_le.1 (hx i)
    have hB := Int.le_ceil B
    constructor
    · have : (-(⌈B⌉ : ℝ)) ≤ x i := by linarith
      exact_mod_cast this
    · have : (x i : ℝ) ≤ ⌈B⌉ := by linarith
      exact_mod_cast this
  refine (hbox.prod (Set.finite_univ (α := Dir))).subset fun e he => ⟨fun i => ?_, Set.mem_univ _⟩
  have h1 : |a * midpt e i - c i| ≤ r := by
    have := YMFlow.Lib.Misc.abs_le_enorm4 (a • midpt e - c) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.trans he
  have h2 : |c i| ≤ enorm4 c := YMFlow.Lib.Misc.abs_le_enorm4 c i
  have h3 : |midpt e i - (e.1 i : ℝ)| ≤ 1 := by
    have : midpt e i - (e.1 i : ℝ) = (1 / 2 : ℝ) * Pi.single (M := fun _ : Dir => ℝ) e.2 1 i := by
      simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [this, Pi.single_apply]
    split_ifs <;> norm_num
  have h4 : |midpt e i| ≤ (r + enorm4 c) / a := by
    rw [le_div_iff₀ ha]
    have : |a * midpt e i| ≤ r + enorm4 c := by
      calc |a * midpt e i| = |(a * midpt e i - c i) + c i| := by rw [sub_add_cancel]
        _ ≤ |a * midpt e i - c i| + |c i| := abs_add_le _ _
        _ ≤ r + enorm4 c := add_le_add h1 h2
    rwa [abs_mul, abs_of_pos ha, mul_comm] at this
  calc |((e.1 i : ℤ) : ℝ)| = |midpt e i - (midpt e i - e.1 i)| := by rw [sub_sub_cancel]
    _ ≤ |midpt e i| + |midpt e i - e.1 i| := abs_sub _ _
    _ ≤ B := by simp only [B]; linarith

/-! ## The finite rows and columns of `Q'`, `𝓘`, `𝓘₀` -/

section Fin

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem finite_Q_col (e : Link ℤ) : {f | ∃ b, QprimeKer K X b f e ≠ 0}.Finite :=
  (finite_QprimeKer_adj_row K X e).subset fun f ⟨b, hb⟩ =>
    ⟨b, by simp only [TKer.adj, ne_eq, Matrix.transpose_eq_zero]; exact hb⟩

theorem finite_Q_row (f : Link ℤ) : {e | ∃ b, QprimeKer K X b f e ≠ 0}.Finite :=
  (finite_QprimeKer_adj_col K X f).subset fun e ⟨b, hb⟩ =>
    ⟨b, by simp only [TKer.adj, ne_eq, Matrix.transpose_eq_zero]; exact hb⟩

theorem finite_QQ_col (f : Link ℤ) :
    {e | ∃ a, ((QprimeKer K X).adj.mul (QprimeKer K X)) a e f ≠ 0}.Finite :=
  finite_mul_col (finite_QprimeKer_adj_col K X) (finite_Q_col K X) f

theorem finite_I_col {I : TKer N (Link ℤ) (Link ℤ)} (hI : IsInterp K X I) (f : Link ℤ) :
    {e | ∃ a, I a e f ≠ 0}.Finite := by
  obtain ⟨r, hr⟩ := hI.1
  refine (finite_link_ball (inv_pos.2 (Nat.cast_pos.2 K.b_pos) : (0 : ℝ) < (K.b : ℝ)⁻¹) (midpt f) r).subset fun e ⟨a, ha⟩ => ?_
  by_contra h
  exact ha (hr a e f (lt_of_not_ge h))

end Fin

/-! ## `M = 𝒦_f + Q'*Q'` -/

section M

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}

theorem M_adj (hX : ‖X‖ ≤ 1) : (KfQ K W0 X).adj = KfQ K W0 X := by
  unfold KfQ
  rw [adj_add', Kker_adj _ (norm_fineX_le_of (hb0 K) hX), YMFlow.Lib.SUChart.adj_mul_Kernels,
    YMFlow.Lib.SUChart.adj_adj_Compositions]

theorem vd_add {α : Type} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {u u' : α → T3} (h : Vd w u) (h' : Vd w u') :
    Vd w fun a => u a + u' a := fun K => by
  obtain ⟨C, hC, h1⟩ := h K
  obtain ⟨C', hC', h2⟩ := h' K
  refine ⟨C + C', by positivity, fun a => ?_⟩
  have hp := pow_nonneg (hw a) K
  calc n3 (u a + u' a) * w a ^ K ≤ (n3 (u a) + n3 (u' a)) * w a ^ K :=
        mul_le_mul_of_nonneg_right (n3_add_le _ _) hp
    _ = n3 (u a) * w a ^ K + n3 (u' a) * w a ^ K := by ring1
    _ ≤ C + C' := add_le_add (h1 a) (h2 a)

theorem cdM (hX : ‖X‖ ≤ 1) : CD (fineLinkSites K.b) (KfQ K W0 X) := fun q => by
  unfold KfQ
  rw [tl_add]
  exact vd_add (wS_nonneg _)
    (cd_Kker W0.toLocalTerms (norm_fineX_le_of (hb0 K) hX) (hb0 K) (fun _ => rfl) q)
    (cd_of_fin (wS_nonneg _) (finite_QQ_col K X) q)

theorem rdM (hX : ‖X‖ ≤ 1) : RD (fineLinkSites K.b) (KfQ K W0 X) := by
  have := RD.adj (cdM K W0 hX)
  rwa [M_adj K W0 hX] at this

section G

variable {S : TKer N (Pt ℤ) (Pt ℤ)} {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go)
include hG

theorem Go_adj : Go.adj = Go := by
  funext n e e'
  exact (hG.1 n e' e).symm

theorem locGo : Loc (fineLinkSites K.b) (fineLinkSites K.b) Go := ll_of_exp hG.2.1

end G

variable {S : TKer N (Pt ℤ) (Pt ℤ)} (hX : ‖X‖ = 1)
  (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) (hS : IsGappedLapInv K X S)
include hX hKD hS

theorem M_mul_P : (KfQ K W0 X).mul ((fineD K.b X).mul (DcircPlus K X S)) = 0 := by
  rw [← assoc_dlg' (wL K) (wP K) (rdM K W0 hX.le) (locD K X) ((locDp hS).cd (wL K)).cg,
    KfQ_mul_fineD K W0 X hX hKD, zero_mul']

theorem P_mul_M : ((fineD K.b X).mul (DcircPlus K X S)).mul (KfQ K W0 X) = 0 := by
  have hDM : (fineD K.b X).adj.mul (KfQ K W0 X) = 0 := by
    have h := congrArg TKer.adj (KfQ_mul_fineD K W0 X hX hKD)
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, M_adj K W0 hX.le, adj_zero'] at h
  have hcg := (cdM K W0 hX.le).cg
  rw [assoc_dlg' (wP K) (wL K) ((locD K X).rd (wL K)) (locDp hS) hcg]
  unfold DcircPlus
  rw [assoc_dlg' (wP K) (wL K) ((locS hS).rd (wP K)) (locD K X).adj hcg, hDM, mul_zero', mul_zero']

theorem M_mul_Pi : (KfQ K W0 X).mul (PiCirc K X S) = KfQ K W0 X := by
  unfold PiCirc
  rw [mul_sub_of _ _ _ (mulSummable_of_finR _ _ finite_one_col)
      (nn_dg (wL K) (rdM K W0 hX.le) ((locP hS).cd (wL K)).cg).mulSummable,
    mul_one', M_mul_P K W0 hX hKD hS, sub_zero]

theorem Pi_mul_M : (PiCirc K X S).mul (KfQ K W0 X) = KfQ K W0 X := by
  unfold PiCirc
  rw [sub_mul_of _ _ _ (mulSummable_of_finL _ _ finite_one_row)
      (nn_dg (wL K) ((locP hS).rd (wL K)) (cdM K W0 hX.le).cg).mulSummable,
    one_mul', P_mul_M K W0 hX hKD hS, sub_zero]

/-- **`𝒦∘ = M`.** -/
theorem Kcirc_eq : Kcirc K W0 X S = KfQ K W0 X := by
  unfold Kcirc
  rw [M_mul_Pi K W0 hX hKD hS, Pi_mul_M K W0 hX hKD hS]

variable {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go)
include hG

theorem Go_mul_M : Go.mul (KfQ K W0 X) = PiCirc K X S := by
  have := hG.2.2.2.2.2.2.2
  rwa [Kcirc_eq K W0 hX hKD hS] at this

theorem M_mul_Go : (KfQ K W0 X).mul Go = PiCirc K X S := by
  have h := congrArg TKer.adj (Go_mul_M K W0 hX hKD hS hG)
  rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, M_adj K W0 hX.le, Go_adj K W0 hG, Pi_adj hS] at h

end M

/-! ## `Q'` against `P` and `Π` -/

section Q

theorem cgQadj {ε : ℝ} (K : Construction N ε) (X : Lie N) : CG (fineLinkSites K.b) (QprimeKer K X).adj :=
  (cd_of_fin (wS_nonneg _) (finite_QprimeKer_adj_col K X)).cg

variable {ε : ℝ} (K : Construction N ε) {X : Lie N} {S : TKer N (Pt ℤ) (Pt ℤ)} (hX : ‖X‖ = 1)
  (hS : IsGappedLapInv K X S)
include hX hS

theorem P_mul_Qadj : ((fineD K.b X).mul (DcircPlus K X S)).mul (QprimeKer K X).adj = 0 := by
  have hDQ : (fineD K.b X).adj.mul (QprimeKer K X).adj = 0 := by
    have h := congrArg TKer.adj (Q_mul_fineD K X hX)
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, adj_zero'] at h
  rw [assoc_dlg' (wP K) (wL K) ((locD K X).rd (wL K)) (locDp hS) (cgQadj K X)]
  unfold DcircPlus
  rw [assoc_dlg' (wP K) (wL K) ((locS hS).rd (wP K)) (locD K X).adj (cgQadj K X), hDQ, mul_zero',
    mul_zero']

theorem Pi_mul_Qadj : (PiCirc K X S).mul (QprimeKer K X).adj = (QprimeKer K X).adj := by
  unfold PiCirc
  rw [sub_mul_of _ _ _ (mulSummable_Qadj K X _) (mulSummable_Qadj K X _), one_mul', P_mul_Qadj K hX hS,
    sub_zero]

theorem Q_mul_P : (QprimeKer K X).mul ((fineD K.b X).mul (DcircPlus K X S)) = 0 := by
  rw [← assoc_dlg' (wL K) (wP K) (rd_of_fin (wS_nonneg _) (finite_Q_row K X)) (locD K X)
    ((locDp hS).cd (wL K)).cg, Q_mul_fineD K X hX, zero_mul']

end Q

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Gal4`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## `restrZ` and `𝒟_f` on internal functions -/

/-! ## `Ĩ` -/

section It

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}

theorem one_sub_Pi : TKer.one - PiCirc K X S = (fineD K.b X).mul (DcircPlus K X S) := by
  unfold PiCirc
  exact sub_sub_cancel _ _

theorem Itilde_eq : Itilde K X S Go I =
    Go.mul (QprimeKer K X).adj + ((fineD K.b X).mul (DcircPlus K X S)).mul I := by
  unfold Itilde
  rw [one_sub_Pi]

theorem cgI (hI : IsInterp K X I) : CD (fineLinkSites K.b) I := cd_of_fin (wS_nonneg _) (finite_I_col K X hI)

variable (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I)

include hS hG hI in
theorem cdIt : CD (fineLinkSites K.b) (Itilde K X S Go I) := fun q => by
  rw [Itilde_eq, tl_add]
  exact vd_add (wS_nonneg _)
    (CD.mul (wL K) (wL K) (locGo K W0 hG) (cd_of_fin (wS_nonneg _) (finite_QprimeKer_adj_col K X)) q)
    (CD.mul (wL K) (wL K) (locP hS) (cgI K hI) q)

variable (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

include hS hG hI hX hKD in
/-- **`MĨ = Q'*`.** -/
theorem M_mul_It : (KfQ K W0 X).mul (Itilde K X S Go I) = (QprimeKer K X).adj := by
  have hM := rdM K W0 hX.le
  have h1 := CD.mul (wL K) (wL K) (locGo K W0 hG) (cd_of_fin (wS_nonneg _) (finite_QprimeKer_adj_col K X))
  have h2 := CD.mul (wL K) (wL K) (locP hS) (cgI K hI)
  rw [Itilde_eq, YMFlow.Lib.Resolvent.mul_addF (nn_dg (wL K) hM h1.cg).mulSummable (nn_dg (wL K) hM h2.cg).mulSummable,
    ← assoc_dlg' (wL K) (wL K) hM (locGo K W0 hG) (cgQadj K X), M_mul_Go K W0 hX hKD hS hG,
    ← assoc_dlg' (wL K) (wL K) hM (locP hS) (cgI K hI).cg, M_mul_P K W0 hX hKD hS, zero_mul', add_zero,
    Pi_mul_Qadj K hX hS]

end It

/-! ## `Ĩ₀` -/

section I0

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}
  (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I)

variable (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

end I0

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Gal5`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

theorem mulSummable_neg {S S' S'' : Type} {F : TKer N S S'} {G : TKer N S' S''} (h : F.MulSummable G) :
    (-F).MulSummable G := fun a b s s'' α β => by
  simpa only [Pi.neg_apply, Matrix.neg_mul, Matrix.neg_apply] using (h a b s s'' α β).neg

section Block

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}
  (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I) (hX : ‖X‖ = 1)
  (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

include hS hG hI hX in
theorem sum_M_It : (KfQ K W0 X).MulSummable (Itilde K X S Go I) :=
  (nn_dg (wL K) (rdM K W0 hX.le) (cdIt K W0 hS hG hI).cg).mulSummable

include hS hG hI hX hKD in
theorem Kj_mul_XiC : (jointKker K W0 X).mul (XiC (Itilde K X S Go I)) =
    TKer.jcol 0 (TKer.one - (QprimeKer K X).mul (Itilde K X S Go I)) := by
  unfold XiC
  rw [(clause1 K W0 X hX).2, jblock_mul_jcol _ _ _ _ _ _ (sum_M_It K W0 hS hG hI hX)
      (mulSummable_of_finR _ _ finite_one_col) (mulSummable_neg (mulSummable_of_finL _ _ (finite_Q_row K X)))
      (mulSummable_of_finL _ _ finite_one_row),
    M_mul_It K W0 hS hG hI hX hKD, neg_mul' (QprimeKer K X).adj TKer.one,
    neg_mul' (QprimeKer K X) (Itilde K X S Go I), mul_one', one_mul', add_neg_cancel, neg_add_eq_sub]

include hS hI hX in
theorem Q_mul_It : (QprimeKer K X).mul (Itilde K X S Go I) = (QprimeKer K X).mul (Go.mul (QprimeKer K X).adj) := by
  rw [Itilde_eq, YMFlow.Lib.Resolvent.mul_addF (mulSummable_of_finL _ _ (finite_Q_row K X))
      (mulSummable_of_finL _ _ (finite_Q_row K X)),
    ← assoc_dlg' (wL K) (wL K) (rd_of_fin (wS_nonneg _) (finite_Q_row K X)) (locP hS) (cgI K hI).cg,
    Q_mul_P K hX hS, zero_mul', add_zero]

end Block

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Sym`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ' : JSpace}

/-! ## Columns on the joint space -/

/-! ## The inversion and the decay -/

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj)

/-- What clauses (3) and (4) give for joint data: the members of the class. -/
structure Mems (X : Lie N) (J : JointData N) : Prop where
  S : Gd X K.b .fineP .fineP J.So
  Si : J.So.CommInversion (finePtSites K.b) (finePtSites K.b)
  G : Gd X K.b .fineL .fineL J.Go
  Gi : J.Go.CommInversion (fineLinkSites K.b) (fineLinkSites K.b)

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.PairP`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N} {J : JointData N}

/-- What clauses (3)-(7) give for joint data. -/
structure Gap7 (X : Lie N) (J : JointData N) : Prop where
  hX : ‖X‖ = 1
  hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0
  hJ : J.ValidGap K W0 X
  hm : Mems K X J
  hv : TKer.one - (QprimeKer K X).mul (J.Go.mul (QprimeKer K X).adj) = Kker W0.toLocalTerms X

variable {K W0} (h : Gap7 K W0 X J)
include h

/-- `𝒦Ξ_c = (0, 𝒦_c)`. -/
theorem Gap7.k_xi : (jointKker K W0 X).mul (XiC (J.Itil K X)) = TKer.jcol 0 (Kker W0.toLocalTerms X) := by
  have e := Kj_mul_XiC K W0 h.hJ.1 h.hJ.2.1 h.hJ.2.2 h.hX h.hKD
  rw [Q_mul_It K h.hJ.1 h.hJ.2.2 h.hX, h.hv] at e
  exact e

end YMFlow.Lib.Resolvent

end
