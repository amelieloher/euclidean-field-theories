module

public import YMFlow.M3.Proofs.Kernels.HypS
public import YMFlow.M3.Proofs.Kernels.SymG

/-!
# l.kernels, helper: the symmetries of `Gs` at order zero

The kernel `p₀` is invariant under the permutations and the reflections (with the signs) and is a multiple of `1` on
the colours. Its symbol, the inverse symbol and the functions `Gs 0` have the same properties.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The action of `T` on cells and types. -/
structure ActD (T : LSym) (A : SgPerm) (θ : Equiv.Perm (Option Dir)) (s : Option Dir → ℝ) : Prop where
  ty : ∀ u, (T.act u).2 = θ u.2
  pos : ∀ u, padL.pos (T.act u) = A.lin (padL.pos u)
  sg : ∀ u, T.sU u = s u.2
  sq : ∀ o, s o * s o = 1

lemma LSym.act_surj (T : LSym) (u : Us) : ∃ w, T.act w = u := by
  obtain ⟨x, o⟩ := u
  cases o with
  | none =>
    refine ⟨eP (T.rP.symm x), ?_⟩
    show eP (T.rP (T.rP.symm x)) = _
    rw [Equiv.apply_symm_apply]; rfl
  | some i =>
    refine ⟨eL (T.rL.symm (x, i)), ?_⟩
    show eL (T.rL (T.rL.symm (x, i))) = _
    rw [Equiv.apply_symm_apply]; rfl

section Sym

variable {T : LSym} {A : SgPerm} {θ : Equiv.Perm (Option Dir)} {s : Option Dir → ℝ} (D : ActD T A θ s)

include D

/-- The map of the cells. -/
def cellM (T : LSym) (o o' : Option Dir) (y : Pt ℤ) : Pt ℤ := (T.act (0, o)).1 - (T.act (-y, o')).1

lemma ActD.uU_cellM (o o' : Option Dir) (y : Pt ℤ) : uU (θ o) (θ o') (cellM T o o' y) = A.lin (uU o o' y) := by
  have e1 := D.pos (0, o)
  have e2 := D.pos (-y, o')
  have h1 := D.ty (0, o)
  have h2 := D.ty (-y, o')
  have e3 : uU o o' y = padL.pos (0, o) - padL.pos (-y, o') := by
    show ptR y + offU o - offU o' = (ptR 0 + offU o) - (ptR (-y) + offU o')
    rw [Lib.Misc.ptR_zero, Lib.Misc.ptR_neg]; abel
  rw [e3, map_sub, ← e1, ← e2]
  show ptR ((T.act (0, o)).1 - (T.act (-y, o')).1) + offU (θ o) - offU (θ o') =
    (ptR (T.act (0, o)).1 + offU (T.act (0, o)).2) - (ptR (T.act (-y, o')).1 + offU (T.act (-y, o')).2)
  rw [h1, h2, ptR_sub]; abel

lemma ActD.bij (o o' : Option Dir) : Function.Bijective (cellM T o o') := by
  constructor
  · intro y y' h
    have h1 := D.uU_cellM o o' y
    rw [h, D.uU_cellM o o' y'] at h1
    have h2 := A.lin.injective h1
    have h3 : ptR y' + offU o - offU o' = ptR y + offU o - offU o' := h2
    funext a
    have h4 := congrFun (add_right_cancel (sub_left_injective h3)) a
    have h5 : ((y' a : ℤ) : ℝ) = ((y a : ℤ) : ℝ) := h4
    exact_mod_cast h5.symm
  · intro z
    obtain ⟨w, hw⟩ := T.act_surj ((T.act (0, o)).1 - z, θ o')
    have h1 : w.2 = o' := θ.injective (by rw [← D.ty w, hw])
    refine ⟨-w.1, ?_⟩
    have h2 : ((- -w.1, o') : Us) = w := by rw [neg_neg, ← h1]
    show (T.act (0, o)).1 - (T.act (- -w.1, o')).1 = z
    rw [h2, hw]; exact sub_sub_cancel _ _

/-- **The symbol of an invariant kernel.** -/
lemma ActD.symU {f : Us → Us → LieEnd N} (hf : TIK padL padL f)
    (hi : ∀ u u', f (T.act u) (T.act u') = (T.sU u * T.sU u') • f u u') (k : Dir → ℝ) (P P' : Ui N) :
    symU f (A.lin k) (θ P.1, P.2) (θ P'.1, P'.2) = ((s P.1 * s P'.1 : ℝ) : ℂ) * symU f k P P' := by
  rw [symU_apply, symU_apply]
  unfold symb
  rw [← (Equiv.ofBijective _ (D.bij P.1 P'.1)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [Equiv.ofBijective_apply, D.uU_cellM, A.kdot_lin, ← mul_assoc]
  congr 1
  have h1 := hf (T.act (0, P.1)) (T.act (-y, P'.1))
  rw [hi, D.sg, D.sg] at h1
  have h2 : padL.ty (T.act (0, P.1)) = θ P.1 := D.ty _
  have h3 : padL.ty (T.act (-y, P'.1)) = θ P'.1 := D.ty _
  rw [h2, h3] at h1
  show ((f (padL.site 0 (θ P.1)) (padL.site (-((T.act (0, P.1)).1 - (T.act (-y, P'.1)).1)) (θ P'.1)) P.2 P'.2 : ℝ) : ℂ) =
    _ * ((f (0, P.1) (-y, P'.1) P.2 P'.2 : ℝ) : ℂ)
  rw [neg_sub]
  have h4 := congrFun (congrFun h1 P.2) P'.2
  rw [Matrix.smul_apply, smul_eq_mul] at h4
  rw [← ofReal_mul, h4]; rfl

/-- The inverse symbol. -/
lemma ActD.ghat {X : Lie N} {p : ℕ → Us → Us → LieEnd N} (hf : TIK padL padL (p 0))
    (hi : ∀ u u', p 0 (T.act u) (T.act u') = (T.sU u * T.sU u') • p 0 u u') (k : Dir → ℝ) (P P' : Ui N) :
    ghat X p 0 (A.lin k) (θ P.1, P.2) (θ P'.1, P'.2) = ((s P.1 * s P'.1 : ℝ) : ℂ) * ghat X p 0 k P P' := by
  let Θ : Ui N ≃ Ui N := θ.prodCongr (Equiv.refl _)
  let E : Matrix (Ui N) (Ui N) ℂ := Matrix.diagonal fun P => (s P.1 : ℂ)
  have hE : E * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext P
    rw [← ofReal_mul, D.sq, ofReal_one]
  have hE' : E⁻¹ = E := Matrix.inv_eq_left_inv hE
  have h1 : (symF p 0 (A.lin k)).submatrix Θ Θ = E * symF p 0 k * E := by
    refine Matrix.ext fun P P' => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    show Kernels.symU (p 0) (A.lin k) (θ P.1, P.2) (θ P'.1, P'.2) = _
    rw [D.symU hf hi]; push_cast
    show _ = (s P.1 : ℂ) * Kernels.symU (p 0) k P P' * (s P'.1 : ℂ)
    ring
  have h2 : (Ring.inverse (symF p 0 (A.lin k))).submatrix Θ Θ = E * Ring.inverse (symF p 0 k) * E := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.inv_submatrix_equiv, h1,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, hE', mul_assoc]
  have h3 := congrFun (congrFun h2 P) P'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  refine (show _ = _ from h3).trans ?_
  push_cast
  show (s P.1 : ℂ) * Ring.inverse (symF p 0 k) P P' * (s P'.1 : ℂ) = _ * Ring.inverse (symF p 0 k) P P'
  ring

lemma ActD.mem {o o' : Option Dir} {d : Dir → ℝ} (hd : d ∈ cosU o o') : A.lin d ∈ cosU (θ o) (θ o') := by
  obtain ⟨y, rfl⟩ := hd
  exact ⟨cellM T o o' y, (D.uU_cellM o o' y).symm⟩

lemma ActD.lg0 (X : Lie N) (o o' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) :
    LG X 0 (θ o, α) (θ o', β) (A.lin d) = ((s o * s o' : ℝ) : ℂ) * LG X 0 (o, α) (o', β) d := by
  simp only [LG, rad, A.esq_lin]
  by_cases ho : o = o'
  · subst ho
    rw [D.sq, ofReal_one, one_mul]
    congr 1
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply_ne fun h => ho (θ.injective (congrArg Prod.fst h)),
      Matrix.one_apply_ne fun h => ho (congrArg Prod.fst h)]; ring

/-- **`Gs 0` is invariant.** -/
theorem ActD.gs {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N} (S : SymP X p) (hχ : IsCutoff χ)
    (C : Corr χ X p F h) (R : ℝ)
    (hi : ∀ u u', p 0 (T.act u) (T.act u') = (T.sU u * T.sU u') • p 0 u u') (o o' : Option Dir) (α β : LieIdx N)
    {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    Gs χ X p h R 0 (θ o) (θ o') α β (A.lin d) = ((s o * s o' : ℝ) : ℂ) * Gs χ X p h R 0 o o' α β d := by
  have := C.sym hχ S.near (Nat.zero_le 2) (ι := Bool) (fun b => if b then 1 else -((s o * s o' : ℝ) : ℂ))
    (fun b => if b then (θ o, α) else (o, α))
    (fun b => if b then (θ o', β) else (o', β)) (fun b => if b then A else idP) (latInv_coset padL padL o o')
    (fun b d hd => by
      cases b
      · exact (lin_idP d).symm ▸ hd
      · exact D.mem hd) (fun k _ => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP]
      rw [D.ghat (S.tik 0) hi k (o, α) (o', β)]; ring) (fun d _ => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP]
      rw [D.lg0 X o o' α β d]; ring) d hd
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lin_idP] at this
  simp only [Gs, PL, add_zero]
  linear_combination this

end Sym

/-! ## The colours -/

lemma kf0_colour {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N} (S : SymP X p) (hχ : IsCutoff χ)
    (C : Corr χ X p F h) (hs : ∀ u u', ∃ r : ℝ, p 0 u u' = r • (1 : LieEnd N)) (M : LieEnd N) (o o' : Option Dir)
    (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    ∑ γ, (M α γ : ℂ) * Kf χ X p h 0 o o' γ β d = ∑ γ, (M γ β : ℂ) * Kf χ X p h 0 o o' α γ d := by
  refine kf_cm S.near hχ C (Nat.zero_le 2) o o' α β (fun k hk => ?_) (fun d => ?_) hd
  · have h1 : Commute (tenM (fun _ => 1) M) (symF p 0 k) := commute_symU (S.mom 0) _ (fun u u' => by
      obtain ⟨r, hr⟩ := hs u u'
      rw [one_smul, one_smul, hr, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) k
    have h2 : Commute (tenM (fun _ => 1) M) (ghat X p 0 k) := commute_inverse h1 (S.near.sd.2.2.2.1 k hk)
    have h3 := congrFun (congrFun h2.eq (o, α)) (o', β)
    rwa [sum_tenM_left, sum_tenM_right] at h3
  · simp only [LG]
    by_cases ho : o = o'
    · subst ho
      simp only [Matrix.one_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero]
      simp
    · refine (Finset.sum_eq_zero fun γ _ => ?_).trans (Finset.sum_eq_zero fun γ _ => ?_).symm <;>
        rw [Matrix.one_apply_ne fun h => ho (congrArg Prod.fst h)] <;> ring

/-- **`Gs 0` is a multiple of `1` on the colours.** -/
theorem gs0_colour {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N} (S : SymP X p) (hχ : IsCutoff χ)
    (C : Corr χ X p F h) (R : ℝ) (hs : ∀ u u', ∃ r : ℝ, p 0 u u' = r • (1 : LieEnd N)) (o o' : Option Dir)
    {d : Dir → ℝ} (hd : d ∈ cosU o o') :
    ∃ r : ℂ, ∀ α β, Gs χ X p h R 0 o o' α β d = if α = β then r else 0 := by
  have e : ∀ α β, Gs χ X p h R 0 o o' α β d = Kf χ X p h 0 o o' α β d := fun α β => by simp only [Gs, PL, add_zero]
  have hk := fun M α β => kf0_colour S hχ C hs M o o' α β hd
  have h1 : ∀ α β, Kf χ X p h 0 o o' β β d = Kf χ X p h 0 o o' α α d := fun α β => by
    have := hk (Matrix.single α β 1) α β
    simpa [Matrix.single_apply, ite_and, apply_ite ofReal] using this
  rcases isEmpty_or_nonempty (LieIdx N) with hE | ⟨⟨γ⟩⟩
  · exact ⟨0, fun α => (hE.false α).elim⟩
  refine ⟨Kf χ X p h 0 o o' γ γ d, fun α β => ?_⟩
  rw [e]
  by_cases hab : α = β
  · subst hab; rw [if_pos rfl, h1 γ α]
  · rw [if_neg hab]
    have := hk (Matrix.single α α 1) α β
    simpa [Matrix.single_apply, hab, apply_ite ofReal] using this

/-! ## The permutations and the reflections -/

/-- The signed permutation of `π`. -/
def permA (π : Equiv.Perm Dir) : SgPerm := ⟨fun _ => 1, π.symm, fun _ => Or.inl rfl⟩

/-- The signed permutation of a reflection. -/
def reflA (k : Dir) : SgPerm := ⟨fun a => if a = k then -1 else 1, 1, fun a => by by_cases h : a = k <;> simp [h]⟩

lemma act_perm (π : Equiv.Perm Dir) (u : Us) : (permLS π).act u = padS.perm π u := by
  obtain ⟨x, o⟩ := u
  cases o <;> rfl

lemma act_refl (k : Dir) (u : Us) : (reflLS k).act u = padS.refl k u := by
  obtain ⟨x, o⟩ := u
  cases o with
  | none =>
    show ((reflPt k x, none) : Us) = (Function.update x k (-x k) - (if none = some k then unit k else 0), none)
    rw [if_neg (by simp), sub_zero]; rfl
  | some i =>
    show ((reflPt k x - (if i = k then unit k else 0), some i) : Us) =
      (Function.update x k (-x k) - (if some i = some k then unit k else 0), some i)
    simp only [Option.some.injEq]; rfl

lemma sU_refl (k : Dir) (u : Us) : (reflLS k).sU u = padS.reflSign k u := by
  obtain ⟨x, o⟩ := u
  cases o with
  | none => show (1 : ℝ) = if none = some k then -1 else 1; rw [if_neg (by simp)]
  | some i =>
    show (if i = k then (-1 : ℝ) else 1) = if some i = some k then -1 else 1
    simp only [Option.some.injEq]

lemma sU_perm (π : Equiv.Perm Dir) (u : Us) : (permLS π).sU u = 1 := by
  obtain ⟨x, o⟩ := u
  cases o <;> rfl

lemma actD_perm (π : Equiv.Perm Dir) : ActD (permLS π) (permA π) (Equiv.optionCongr π) fun _ => 1 where
  ty u := by rw [act_perm]; rfl
  pos u := by
    rw [act_perm]
    obtain ⟨x, o⟩ := u
    funext a
    rw [SgPerm.lin_apply]
    show ((x (π.symm a) : ℤ) : ℝ) + offU (o.map π) a = 1 * (((x (π.symm a) : ℤ) : ℝ) + offU o (π.symm a))
    rw [one_mul]
    congr 1
    cases o with
    | none => rfl
    | some i =>
      show ((1 / 2 : ℝ) • Pi.single (π i) (1 : ℝ) : Dir → ℝ) a = ((1 / 2 : ℝ) • Pi.single i (1 : ℝ) : Dir → ℝ) (π.symm a)
      simp only [Pi.smul_apply, Pi.single_apply, Equiv.symm_apply_eq]
  sg := sU_perm π
  sq _ := one_mul 1

lemma actD_refl (k : Dir) : ActD (reflLS k) (reflA k) 1 fun o => if o = some k then -1 else 1 where
  ty u := by rw [act_refl]; rfl
  pos u := by
    rw [act_refl]
    obtain ⟨x, o⟩ := u
    funext a
    rw [SgPerm.lin_apply]
    show (((Function.update x k (-x k) - (if o = some k then unit k else 0) : Pt ℤ) a : ℤ) : ℝ) + offU o a =
      (if a = k then -1 else 1) * (((x a : ℤ) : ℝ) + offU o a)
    cases o with
    | none =>
      rw [if_neg (by simp), sub_zero]
      by_cases h : a = k
      · subst h; simp [offU]
      · simp [offU, h]
    | some i =>
      by_cases h : a = k <;> by_cases h' : i = k
      · subst h; subst h'
        simp [offU, unit]; ring
      · subst h; simp [offU, h', Ne.symm h']
      · subst h'; simp [offU, h, unit]
      · simp [offU, h, h']
  sg u := sU_refl k u
  sq o := by split_ifs <;> norm_num

end YMFlow.M3.Proofs.Kernels
