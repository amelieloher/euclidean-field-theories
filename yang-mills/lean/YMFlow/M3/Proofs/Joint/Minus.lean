module

public import YMFlow.M3.Proofs.Joint.Gal6

/-!
# x.joint, helper: the algebra of the pair (e.minus) (B:410-415)

`Ξ_f = (1; Q')`, so `𝒢₋ = Ξ_f𝒢_fΞ_f* + (0,0;0,1) = (𝒢_f, 𝒢_fQ'*; Q'𝒢_f, Q'𝒢_fQ'* + 1)`. With
`𝒦 = (M, -Q'*; -Q', 1)`, `M = 𝒦_f + Q'*Q'` (clause (1)) and `𝒟 = (𝒟_f; 𝒟_c r) = (𝒟_f; Q'𝒟_f)` (clause (2)):
`𝒢₋𝒦 + 𝒟𝒩₋ = (𝒢_f𝒦_f + 𝒟_f𝒩_f, 0; Q'(𝒢_f𝒦_f + 𝒟_f𝒩_f) - Q', 1) = 1` by (e.kernelid) on the fine lattice, and
`𝒩₋𝒟 = 𝒩_f𝒟_f = 1`. Every reassociation has a factor `Q'` (finite rows and columns) at one end, or
`𝒢_f` (polynomial growth) against `𝒦_f` (decaying columns).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' S''' : Type}

/-! ## Products with a kernel of finite rows on the left -/

theorem n3_mm_finL_le {F : TKer N S S'} {B : S' × LieIdx N → S'' × LieIdx N → T3}
    (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) (p : S × LieIdx N) (q : S'' × LieIdx N) :
    n3 (mm (tl F.lab) B p q) ≤
      ∑ r ∈ ((hF p.1).prod (Set.finite_univ (α := LieIdx N))).toFinset, n3 (tl F.lab p r) * n3 (B r q) := by
  have h : mm (tl F.lab) B p q =
      ∑ r ∈ ((hF p.1).prod (Set.finite_univ (α := LieIdx N))).toFinset, tl F.lab p r * B r q :=
    tsum_eq_sum fun r hr => by rw [YMFlow.Lib.Resolvent.lab_zero_of_finL hF p r hr, zero_mul]
  rw [h]
  exact (n3_sum_le _ _).trans (Finset.sum_le_sum fun r _ => n3_mul_le _ _)

theorem nn_finL_mul {F : TKer N S S'} {G : TKer N S' S''} {H : TKer N S'' S'''}
    (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) (h : NN G H) : NN (F.mul G) H := fun p q => by
  rw [NN.mul_lab (YMFlow.Lib.Resolvent.nn_finL hF)]
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (n3_nonneg _) (n3_nonneg _))
    (fun r => mul_le_mul_of_nonneg_right (n3_mm_finL_le hF p r) (n3_nonneg _)) ?_
  simp only [Finset.sum_mul]
  refine summable_sum fun r' _ => ?_
  simpa only [mul_assoc] using (h r' q).mul_left (n3 (tl F.lab p r'))

/-- **`(FG)H = F(GH)`** when `F` has finite rows and `GH` converges absolutely. -/
theorem assoc_finL {F : TKer N S S'} {G : TKer N S' S''} {H : TKer N S'' S'''}
    (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) (h : NN G H) : (F.mul G).mul H = F.mul (G.mul H) :=
  YMFlow.Lib.Resolvent.assoc_of (YMFlow.Lib.Resolvent.nn_finL hF) h (nn_finL_mul hF h) (YMFlow.Lib.Resolvent.nn_finL hF) fun p q =>
    Trip.symm (trip_fin _ (fun r hr => YMFlow.Lib.Resolvent.lab_zero_of_finL hF p r hr) fun r' => by
      simpa only [tp, mul_comm] using h r' q)

theorem mulSummable_add_right {F : TKer N S S'} {G H : TKer N S' S''} (hG : F.MulSummable G)
    (hH : F.MulSummable H) : F.MulSummable (G + H) := fun a b s s'' α β => by
  simpa only [Pi.add_apply, Matrix.mul_add, Matrix.add_apply] using (hG a b s s'' α β).add (hH a b s s'' α β)

theorem mulSummable_neg_right {F : TKer N S S'} {G : TKer N S' S''} (h : F.MulSummable G) :
    F.MulSummable (-G) := fun a b s s'' α β => by
  simpa only [Pi.neg_apply, Matrix.mul_neg, Matrix.neg_apply] using (h a b s s'' α β).neg

theorem mulSummable_zero_left (G : TKer N S' S'') : (0 : TKer N S S').MulSummable G :=
  fun a b s s'' α β => by simp

/-! ## Products of two block kernels -/

theorem mulSummable_jblock_jblock {a b c d a' b' c' d' : TKer N (Link ℤ) (Link ℤ)}
    (h1 : a.MulSummable a') (h2 : b.MulSummable c') (h3 : a.MulSummable b') (h4 : b.MulSummable d')
    (h5 : c.MulSummable a') (h6 : d.MulSummable c') (h7 : c.MulSummable b') (h8 : d.MulSummable d') :
    (TKer.jblock a b c d).MulSummable (TKer.jblock a' b' c' d') := by
  intro m m' e e'' α β
  rcases e with e | e <;> rcases e'' with e'' | e''
  · exact summable_jlink (h1 m m' e e'' α β) (h2 m m' e e'' α β)
  · exact summable_jlink (h3 m m' e e'' α β) (h4 m m' e e'' α β)
  · exact summable_jlink (h5 m m' e e'' α β) (h6 m m' e e'' α β)
  · exact summable_jlink (h7 m m' e e'' α β) (h8 m m' e e'' α β)

/-- **`(a, b; c, d)(a', b'; c', d')`** in blocks. -/
theorem jblock_mul_jblock (a b c d a' b' c' d' : TKer N (Link ℤ) (Link ℤ))
    (h1 : a.MulSummable a') (h2 : b.MulSummable c') (h3 : a.MulSummable b') (h4 : b.MulSummable d')
    (h5 : c.MulSummable a') (h6 : d.MulSummable c') (h7 : c.MulSummable b') (h8 : d.MulSummable d') :
    (TKer.jblock a b c d).mul (TKer.jblock a' b' c' d') =
      TKer.jblock (a.mul a' + b.mul c') (a.mul b' + b.mul d') (c.mul a' + d.mul c') (c.mul b' + d.mul d') := by
  funext n e e''
  rcases e with e | e <;> rcases e'' with e'' | e''
  · exact YMFlow.Lib.Resolvent.mul_jlink_apply (TKer.jblock a b c d) (TKer.jblock a' b' c' d') n (.inl e) (.inl e'') (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h1 · · e e'')
      (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h2 · · e e'')
  · exact YMFlow.Lib.Resolvent.mul_jlink_apply (TKer.jblock a b c d) (TKer.jblock a' b' c' d') n (.inl e) (.inr e'') (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h3 · · e e'')
      (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h4 · · e e'')
  · exact YMFlow.Lib.Resolvent.mul_jlink_apply (TKer.jblock a b c d) (TKer.jblock a' b' c' d') n (.inr e) (.inl e'') (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h5 · · e e'')
      (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h6 · · e e'')
  · exact YMFlow.Lib.Resolvent.mul_jlink_apply (TKer.jblock a b c d) (TKer.jblock a' b' c' d') n (.inr e) (.inr e'') (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h7 · · e e'')
      (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h8 · · e e'')

/-! ## The pair (e.minus) -/

section Minus

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- **`𝒢₋` in blocks.** -/
theorem Gminus_eq (Gf : TKer N (Link ℤ) (Link ℤ)) :
    Gminus K X Gf = TKer.jblock Gf (Gf.mul (QprimeKer K X).adj) ((QprimeKer K X).mul Gf)
      ((QprimeKer K X).mul (Gf.mul (QprimeKer K X).adj) + TKer.one) := by
  unfold Gminus XiF
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one, mul_jrow, YMFlow.Lib.Resolvent.mul_one', jcol_mul_jrow, jblock_add]
  simp only [YMFlow.Lib.Resolvent.one_mul', add_zero]

theorem finite_restrZ_row (b : ℕ) (y : Pt ℤ) : {x | ∃ a, M3.Joint.restrZ (N := N) b a y x ≠ 0}.Finite :=
  (Set.finite_singleton (coarseZ b y)).subset fun x ⟨a, ha⟩ => by
    by_contra h
    exact ha (by simp only [M3.Joint.restrZ]; rw [if_neg fun h' => h h'.2])

theorem finite_jointD_row (s : JLink) :
    {x | ∃ a, TKer.jcol (Dker0 (fineX K.b X)) ((Dker0 X).mul (M3.Joint.restrZ K.b)) a s x ≠ 0}.Finite := by
  rcases s with e | f
  · exact finite_Dker0_row (fineX K.b X) e
  · exact finite_mul_row (finite_Dker0_row X) (finite_restrZ_row K.b) f

/-- `𝒢_f` (polynomial growth) against `𝒦_f` (decaying columns) converges absolutely. -/
theorem nn_Gf_Kf (hX : ‖X‖ = 1) {Gf : TKer N (Link ℤ) (Link ℤ)} (hGp : Gf.PolyGrowth linkSites linkSites) :
    NN Gf (Kker W0.toLocalTerms (fineX K.b X)) :=
  nn_gd isWt_link (fun p => (gg_of_poly hGp).row isWt_link p)
    (YMFlow.Lib.Resolvent.cd_Kker W0.toLocalTerms (YMFlow.Lib.Resolvent.norm_fineX_le_of (YMFlow.Lib.Resolvent.hb0 K) hX.le) (b := 1) one_pos (dS := linkSites)
      fun e => by simp [linkSites])

/-- The fine-coarse and coarse-coarse blocks of `𝒢₋` and their adjoints. -/
theorem Gminus_adj {Gf : TKer N (Link ℤ) (Link ℤ)} (hGs : ∀ n e e', Gf n e' e = (Gf n e e').transpose) :
    (Gminus K X Gf).adj = Gminus K X Gf := by
  have hGa : Gf.adj = Gf := by
    funext n e e'
    show (Gf n e' e).transpose = Gf n e e'
    rw [hGs, Matrix.transpose_transpose]
  rw [Gminus_eq, jblock_adj, YMFlow.Lib.Resolvent.adj_add', YMFlow.Lib.Resolvent.adj_one]
  simp only [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions, hGa]
  rw [assoc_finR (YMFlow.Lib.Resolvent.nn_finL (YMFlow.Lib.Resolvent.finite_Q_row K X)) (YMFlow.Lib.Resolvent.finite_QprimeKer_adj_col K X)]

/-- **The algebra of the pair (e.minus)**: everything of `IsPairS` for `(𝒢₋, 𝒩₋)` except the symmetries and the
growth of the two kernels, from (e.kernelid) of the fine families (`IsFundSol` for `X/b²` at one length). -/
theorem minus_alg (hX : ‖X‖ = 1) {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {Sf : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (hF : IsFundSol W0.toLocalTerms (fineX K.b X) G Sf) {R : ℝ} (hR : 2 ≤ R) :
    (∀ n e e', Gminus K X (G R) n e' e = (Gminus K X (G R) n e e').transpose) ∧
    (Gminus K X (G R)).MulSummable (jointKker K W0 X) ∧
    (jointDker K.b X (l := 0) ![]).MulSummable (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)) ∧
    (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)).MulSummable (jointDker K.b X (l := 0) ![]) ∧
    TKer.one.MulSummable (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)) ∧
    (Gminus K X (G R)).mul (jointKker K W0 X) +
        (jointDker K.b X (l := 0) ![]).mul (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)) = TKer.one ∧
    (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)).mul (jointDker K.b X (l := 0) ![]) = TKer.one ∧
    TKer.one.mul (Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj)) =
      Nminus ((Sf R).mul (Dker0 (fineX K.b X)).adj) := by
  obtain ⟨hGs, -, -, -, hGp, -, -, -, -, -, -, hND, hGK, -, -, -, -, hid2, hid1, -⟩ := hF.1 R hR
  have hKj := (YMFlow.Lib.Resolvent.clause1 K W0 X hX).2
  have hcl2 := (clause2 K X hX).2.2
  have hNN : NN (G R) (Kker W0.toLocalTerms (fineX K.b X)) := nn_Gf_Kf K W0 X hX hGp
  have hGsym := Gminus_adj K X hGs
  rw [Gminus_eq] at hGsym
  rw [YMFlow.Lib.Ward.jointDker_eq, Gminus_eq, hKj]
  unfold Nminus
  set Gf := G R
  set Nf := (Sf R).mul (Dker0 (fineX K.b X)).adj
  set Q := QprimeKer K X
  set Df := Dker0 (fineX K.b X)
  set Kf := Kker W0.toLocalTerms (fineX K.b X)
  set DcR := (Dker0 X).mul (M3.Joint.restrZ K.b)
  have hQr := YMFlow.Lib.Resolvent.finite_Q_row K X
  have hQc := YMFlow.Lib.Resolvent.finite_Q_col K X
  have hQac := YMFlow.Lib.Resolvent.finite_QprimeKer_adj_col K X
  have hQQc := YMFlow.Lib.Resolvent.finite_QQ_col K X
  have hM : KfQ K W0 X = Kf + Q.adj.mul Q := rfl
  -- the reassociations
  have e1 : (Gf.mul Q.adj).mul Q = Gf.mul (Q.adj.mul Q) := assoc_finR (YMFlow.Lib.Resolvent.nn_finR hQac) hQc
  have e2 : (Q.mul Gf).mul Kf = Q.mul (Gf.mul Kf) := assoc_finL hQr hNN
  have e3 : (Q.mul Gf).mul (Q.adj.mul Q) = Q.mul (Gf.mul (Q.adj.mul Q)) := assoc_finL hQr (YMFlow.Lib.Resolvent.nn_finR hQQc)
  have e4 : (Q.mul (Gf.mul Q.adj)).mul Q = Q.mul ((Gf.mul Q.adj).mul Q) := assoc_finL hQr (YMFlow.Lib.Resolvent.nn_finR hQc)
  have e5 : (Q.mul Gf).mul Q.adj = Q.mul (Gf.mul Q.adj) := assoc_finR (YMFlow.Lib.Resolvent.nn_finL hQr) hQac
  have e6 : DcR.mul Nf = Q.mul (Df.mul Nf) := by
    rw [← hcl2]
    exact assoc_finL hQr (YMFlow.Lib.Resolvent.nn_finL (finite_Dker0_row _))
  -- the summabilities of the blocks
  have sGM : Gf.MulSummable (KfQ K W0 X) := mulSummable_add_right hGK (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQQc)
  have sQGM : (Q.mul Gf).MulSummable (KfQ K W0 X) :=
    mulSummable_add_right (nn_finL_mul hQr hNN).mulSummable (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQQc)
  have s2 : (Gf.mul Q.adj).MulSummable (-Q) := mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQc)
  have s3 : Gf.MulSummable (-Q.adj) := mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQac)
  have s4 : (Gf.mul Q.adj).MulSummable TKer.one := YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ YMFlow.Lib.Resolvent.finite_one_col
  have s6 : (Q.mul (Gf.mul Q.adj) + TKer.one).MulSummable (-Q) :=
    mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQc)
  have s7 : (Q.mul Gf).MulSummable (-Q.adj) := mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQac)
  have s8 : (Q.mul (Gf.mul Q.adj) + TKer.one).MulSummable TKer.one := YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ YMFlow.Lib.Resolvent.finite_one_col
  refine ⟨fun n e e' => ?_, mulSummable_jblock_jblock sGM s2 s3 s4 sQGM s6 s7 s8,
    YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (finite_jointD_row K X), mulSummable_jrow_jcol hND (mulSummable_zero_left _),
    YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row, ?_, ?_, YMFlow.Lib.Resolvent.one_mul' _⟩
  · have h := congrFun (congrFun (congrFun hGsym n) e) e'
    simp only [TKer.adj] at h
    rw [← h, Matrix.transpose_transpose]
  · -- `𝒢₋𝒦 + 𝒟𝒩₋ = 1`
    rw [jcol_mul_jrow, YMFlow.Lib.Resolvent.mul_zero', YMFlow.Lib.Resolvent.mul_zero', jblock_mul_jblock _ _ _ _ _ _ _ _ sGM s2 s3 s4 sQGM s6 s7 s8,
      jblock_add, one_eq_jblock]
    have hff : Gf.mul (KfQ K W0 X) + (Gf.mul Q.adj).mul (-Q) + Df.mul Nf = TKer.one := by
      rw [hM, YMFlow.Lib.Resolvent.mul_addF hGK (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQQc), mul_neg', e1, ← hid1]
      abel
    have hfc : Gf.mul (-Q.adj) + (Gf.mul Q.adj).mul TKer.one + 0 = 0 := by
      rw [mul_neg', YMFlow.Lib.Resolvent.mul_one']
      abel
    have hcf : (Q.mul Gf).mul (KfQ K W0 X) + (Q.mul (Gf.mul Q.adj) + TKer.one).mul (-Q) + DcR.mul Nf = 0 := by
      rw [hM, YMFlow.Lib.Resolvent.mul_addF (nn_finL_mul hQr hNN).mulSummable (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQQc), e2, e3,
        YMFlow.Lib.Resolvent.add_mul_of _ _ _ (mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hQc))
        (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row), mul_neg',
        mul_neg', e4, e1, YMFlow.Lib.Resolvent.one_mul', e6]
      have h1 : Q.mul (Gf.mul Kf) + Q.mul (Df.mul Nf) = Q := by
        rw [← YMFlow.Lib.Resolvent.mul_addF (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ hQr) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ hQr), hid1, YMFlow.Lib.Resolvent.mul_one']
      calc _ = Q.mul (Gf.mul Kf) + Q.mul (Df.mul Nf) - Q := by abel
        _ = 0 := by rw [h1, sub_self]
    have hcc : (Q.mul Gf).mul (-Q.adj) + (Q.mul (Gf.mul Q.adj) + TKer.one).mul TKer.one + 0 = TKer.one := by
      rw [mul_neg', YMFlow.Lib.Resolvent.mul_one', e5]
      abel
    rw [hff, hfc, hcf, hcc]
  · -- `𝒩₋𝒟 = 1`
    rw [jrow_mul_jcol _ _ _ _ hND (mulSummable_zero_left _), YMFlow.Lib.Resolvent.zero_mul', add_zero, hid2]

end Minus

end YMFlow.M3.Proofs.Joint
