module

public import YMFlow.M3.Proofs.Graphs.LogM
public import YMFlow.M3.Proofs.Graphs.Cov2

/-!
# x.graphs, stage 6r: the vertices of the fine lattice

The family `mV` of the vertices of the fine lattice: symmetric in the slots (`mV_sym`), covariant under the translations by `bℤ⁴`
(`mV_cov`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) [Nontrivial (CV N)]

/-- The vertices of the fine lattice. -/
def mV : VFam (FLab N)
  | .phi, d, is => vPhi K W0 X d is
  | .w1, d, is => vW K W1.toLocalTerms X d is
  | .logh, d, is => vH K H X d is
  | .logdet, d, is => mLd K X d is
  | .w2, _, _ => 0

/-! ## Symmetry -/

omit [Nontrivial (CV N)] in
theorem dM_perm {d : ℕ} {js js' : Fin d → FLab N} (h : (List.ofFn js).Perm (List.ofFn js')) (k : FLab N) (φ : GLab N) :
    dM K.b X js k φ = dM K.b X js' k φ := by
  have hg := gvf_one (fineX K.b X)
  unfold dM
  rw [dV_one, dV_one]
  refine congrArg tT (funext fun t => ?_)
  unfold vDl
  exact YMFlow.Lib.Taylor.dD_perm _ (h.map dL) 0 (loc_slice_smooth (GVF.loc_dep k.1 φ t k.2) (hg.loc_sm k.1 φ t k.2) _ _)

theorem mLd_swap (i j : FLab N) : mLd K X 2 ![i, j] = mLd K X 2 ![j, i] := by
  rw [mLd_two, mLd_two]
  refine congrArg₂ (· + ·) (congrArg Neg.neg (tsum_congr fun p => congrArg _ ?_)) ?_
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs
    · rfl
    · exact dM_perm K X (by simpa using List.Perm.swap j i []) _ _
  · let e : GLab N × FLab N × GLab N × FLab N ≃ GLab N × FLab N × GLab N × FLab N :=
      ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun p => ?_
    show (mN K X).m p.2.2.1 p.2.2.2 * vD1 K X i p.2.2.2 p.1 * (mN K X).m p.1 p.2.1 * vD1 K X j p.2.1 p.2.2.1 = _
    show _ = (mN K X).m p.1 p.2.1 * vD1 K X j p.2.1 p.2.2.1 * (mN K X).m p.2.2.1 p.2.2.2 * vD1 K X i p.2.2.2 p.1
    ring

omit [Nontrivial (CV N)] in
theorem ofFn_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (is : Fin d → FLab N) : (List.ofFn fun r => is (σ r)).Perm (List.ofFn is) :=
  σ.ofFn_comp_perm is

/-- **The vertices are symmetric.** -/
theorem mV_sym (κ : VKind) (d : ℕ) (σ : Equiv.Perm (Fin d)) (is : Fin d → FLab N) :
    mV K W0 W1 H X κ d (fun r => is (σ r)) = mV K W0 W1 H X κ d is := by
  cases κ with
  | phi =>
    cases d with
    | zero => exact congrArg _ (funext fun r => r.elim0)
    | succ l => exact fine_perm K W0 X _ _ (ofFn_perm σ is)
  | w1 => exact congrArg tT (funext fun t => PhL_perm _ _ (ofFn_perm σ is) t)
  | w2 => rfl
  | logh =>
    cases d with
    | zero => exact congrArg _ (funext fun r => r.elim0)
    | succ l => exact tT_congr (((frg_haar H (fineX K.b X)).ev_lt).mono fun t ht => tsum_congr fun p =>
        YMFlow.Lib.Taylor.dD_perm _ ((ofFn_perm σ is).map dL) 0 ((frg_haar H (fineX K.b X)).smL_term p ht _ _))
  | logdet =>
    show mLd K X d _ = mLd K X d _
    match d, σ, is with
    | 0, _, _ => rfl
    | 1, σ, is => exact congrArg _ (funext fun r => congrArg is (Subsingleton.elim _ _))
    | 2, σ, is =>
      have e : ∀ f : Fin 2 → FLab N, f = ![f 0, f 1] := fun f => by funext r; fin_cases r <;> rfl
      rw [e fun r => is (σ r)]
      have h : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
        have h1 : σ 0 ≠ σ 1 := fun q => absurd (σ.injective q) (by decide)
        omega
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ← e is]
      · rw [h1, h2, mLd_swap, ← e is]
    | (d + 3), _, _ => rfl

/-! ## Covariance -/

/-- The translation of the links by `bu`. -/
def shL (b : ℕ) (u : Pt ℤ) (e : Link ℤ) : Link ℤ := linkSites.shift (coarseZ b u) e

/-- The phases of the translation by `bu` at a link. -/
def Eb (u : Pt ℤ) (e : Link ℤ) : CM N := eM (fineX K.b X) (coarseZ K.b u) (midpt e)

/-- The phases at a point. -/
def Ep (u : Pt ℤ) (x : Pt ℤ) : CM N := eM (fineX K.b X) (coarseZ K.b u) (ptR x)

omit [Nontrivial (CV N)] in
theorem dM_shift (v : Pt ℤ) {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x : Pt ℤ) (a β : LieIdx N) :
    dM K.b X (fun r => (linkSites.shift v (js r).1, (js r).2)) (linkSites.shift v e, a) (ptSites.shift v x, β) =
      ∑ a', ∑ d', ∑ γ : Fin d → LieIdx N, (eM (fineX K.b X) v (midpt e) a' a * (eM (fineX K.b X) v (ptR x) d' β *
        ∏ r, eM (fineX K.b X) v (midpt (js r).1) (γ r) (js r).2)) * dM K.b X (fun r => ((js r).1, γ r)) (e, a') (x, d') := by
  have h := (vok_DVert (N := N) (fineX K.b X) d (dS := lpSites) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).cv ()
    v (mkS e x fun r => (js r).1) (Fin.cons a (Fin.cons β fun r => (js r).2))
  have e1 : (fun r => (lpSites.shift v (mkS e x (fun r => (js r).1) r), (Fin.cons a (Fin.cons β fun r => (js r).2) : Fin (d + 2) → LieIdx N) r)) =
      fun r => (mkS (linkSites.shift v e) (ptSites.shift v x) (fun r => linkSites.shift v (js r).1) r,
        (Fin.cons a (Fin.cons β fun r => (js r).2) : Fin (d + 2) → LieIdx N) r) := by
    funext r
    refine Prod.ext ?_ rfl
    refine Fin.cases rfl (fun r => ?_) r
    exact Fin.cases rfl (fun r => rfl) r
  rw [e1, dSlots_mk, sum_cons2] at h
  refine h.trans (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun γ _ => ?_)
  rw [dSlots_mk, Fin.prod_univ_succ, Fin.prod_univ_succ]
  rfl

theorem mN_shift (h : mK K W0 X ≫ mD K.b X = 0) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG : IsTreeInv0 K W0 X G0) (u : Pt ℤ) (x : Pt ℤ)
    (e : Link ℤ) : NM K X (ptSites.shift (coarseZ K.b u) x) (shL K.b u e) = (Ep K X u x).transpose * NM K X x e * Eb K X u e := by
  have h1 := blk_of_itw (sok_pt.bij _).1 (sy_pair hG h (sy_mag K W0 X u)).2 x e
  have h2 : (Eb K X u e).transpose * Eb K X u e = 1 := eM_transpose_mul _ _ _
  have h3 : NM K X (ptSites.shift (coarseZ K.b u) x) (shL K.b u e) * (Eb K X u e).transpose = (Ep K X u x).transpose * NM K X x e := h1
  rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The blocks of the translated sites are rotated. -/
theorem br_shift (h : mK K W0 X ≫ mD K.b X = 0) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG : IsTreeInv0 K W0 X G0) (u : Pt ℤ) :
    BR (fun x e => NM K X (ptSites.shift (coarseZ K.b u) x) (shL K.b u e)) (NM K X)
      (fun _ js e x => DM K X (fun r => (shL K.b u (js r).1, (js r).2)) (shL K.b u e) (ptSites.shift (coarseZ K.b u) x))
      (fun _ js => DM K X js) (Ep K X u) (Eb K X u) where
  nn x e := mN_shift K W0 X h hG u x e
  dd d js e x := by
    funext a β
    rw [Matrix.sum_apply]
    refine (dM_shift K X (coarseZ K.b u) js e x a β).trans ?_
    rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, blk_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => ?_
    show _ = _ * (Eb K X u e a' a * Ep K X u x d' β * dM K.b X _ (e, a') (x, d'))
    unfold Eb Ep
    ring
  rr e := eM_mul_transpose _ _ _
  pp x := eM_mul_transpose _ _ _

theorem sum_eQ (e : Link ℤ) (f : Pt ℤ → T3) : ∑ x ∈ eQ e, f x = f e.1 + f e.tgt := by
  unfold eQ
  refine Finset.sum_pair fun q => ?_
  have h := congrFun q e.2
  simp [Link.tgt, unit] at h

theorem shL_ends (b : ℕ) (u : Pt ℤ) (e : Link ℤ) : (shL b u e).1 = ptSites.shift (coarseZ b u) e.1 ∧
    (shL b u e).tgt = ptSites.shift (coarseZ b u) e.tgt := by
  refine ⟨rfl, ?_⟩
  show e.1 + coarseZ b u + _ = e.1 + _ + coarseZ b u
  exact add_right_comm _ _ _

omit [Nontrivial (CV N)] in
theorem sum_eQ_shift (u : Pt ℤ) (e : Link ℤ) (f : Pt ℤ → T3) :
    ∑ x ∈ eQ (shL K.b u e), f x = ∑ x ∈ eQ e, f (ptSites.shift (coarseZ K.b u) x) := by
  rw [sum_eQ, sum_eQ, (shL_ends K.b u e).1, (shL_ends K.b u e).2]

omit [Nontrivial (CV N)] in
theorem coarse_shift (u x : Pt ℤ) : InCoarseZ K.b (ptSites.shift (coarseZ K.b u) x) ↔ InCoarseZ K.b x := inCoarseZ_add fun i => ⟨u i, rfl⟩

omit [Nontrivial (CV N)] in
theorem T1_shift (NN : Pt ℤ → Link ℤ → CM N) (DD : Link ℤ → Pt ℤ → CM N) (u : Pt ℤ) (e : Link ℤ) : T1 K.b NN DD (shL K.b u e) =
    T1 K.b (fun x e => NN (ptSites.shift (coarseZ K.b u) x) (shL K.b u e)) (fun e x => DD (shL K.b u e) (ptSites.shift (coarseZ K.b u) x)) e := by
  unfold T1
  rw [sum_eQ_shift]
  simp only [coarse_shift]

omit [Nontrivial (CV N)] in
theorem T2_shift (NN : Pt ℤ → Link ℤ → CM N) (DD DD' : Link ℤ → Pt ℤ → CM N) (u : Pt ℤ) (e e' : Link ℤ) :
    T2 K.b NN DD DD' (shL K.b u e) (shL K.b u e') =
    T2 K.b (fun x e => NN (ptSites.shift (coarseZ K.b u) x) (shL K.b u e)) (fun e x => DD (shL K.b u e) (ptSites.shift (coarseZ K.b u) x))
      (fun e x => DD' (shL K.b u e) (ptSites.shift (coarseZ K.b u) x)) e e' := by
  unfold T2
  rw [sum_eQ_shift]
  simp only [sum_eQ_shift, coarse_shift]

/-- The number of slots of a vertex which occurs in the graphs with lines. -/
def okD : VKind → ℕ → Prop
  | .logdet, d => d = 1 ∨ d = 2
  | .w2, _ => False
  | _, d => d ≠ 0

/-- **The vertices are covariant under the translations by `bℤ⁴`.** -/
theorem mV_cov (h : mK K W0 X ≫ mD K.b X = 0) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG : IsTreeInv0 K W0 X G0) (u : Pt ℤ) (κ : VKind)
    (d : ℕ) (hd : okD κ d) (is : Fin d → FLab N) : mV K W0 W1 H X κ d (fun r => (shL K.b u (is r).1, (is r).2)) =
      ∑ β : Fin d → LieIdx N, (∏ r, Eb K X u (is r).1 (β r) (is r).2) * mV K W0 W1 H X κ d fun r => ((is r).1, β r) := by
  cases κ with
  | phi =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have h1 := (vok_jointPhiVert K X W0 l).cv () u (fun r => .inl (is r).1) fun r => (is r).2
    show T3.mk (finePhiVert K W0 X _) = ∑ β : Fin (l + 1) → LieIdx N, _ * T3.mk (finePhiVert K W0 X _)
    simp only [fine_joint]
    refine h1.trans (Finset.sum_congr rfl fun β _ => congrArg₂ _ (Finset.prod_congr rfl fun r _ => ?_) rfl)
    unfold Eb
    show _ = tT fun t => _
    exact congrArg tT (funext fun t => by rw [phT_fine (YMFlow.Lib.Misc.K_b_pos K)]; rfl)
  | w1 =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact (vok_PhL W1.toLocalTerms (fineX K.b X) l).cv () (coarseZ K.b u) (fun r => (is r).1) fun r => (is r).2
  | w2 => exact hd.elim
  | logh =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact ((frg_haar H (fineX K.b X)).vok sok_link l).cv () (coarseZ K.b u) (fun r => (is r).1) fun r => (is r).2
  | logdet =>
    refine Eq.trans ?_ ((br_shift K W0 X h hG u).ld K.b hd is)
    rcases hd with rfl | rfl
    · exact congrArg Neg.neg (T1_shift K _ _ u (is 0).1)
    · refine congrArg₂ (· + ·) (congrArg Neg.neg (T1_shift K _ _ u (is 0).1)) ((T2_shift K _ _ _ u (is 0).1 (is 1).1).trans ?_)
      have e : ∀ p : FLab N, (fun r => (shL K.b u ((![p] : Fin 1 → FLab N) r).1, ((![p] : Fin 1 → FLab N) r).2)) = ![(shL K.b u p.1, p.2)] := fun p => by
        funext r; rw [Subsingleton.elim r 0]; rfl
      simp only [e]

end YMFlow.M3.Proofs.Graphs
