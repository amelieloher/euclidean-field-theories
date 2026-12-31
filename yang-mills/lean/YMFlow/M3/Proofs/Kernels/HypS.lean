module

public import YMFlow.M3.Proofs.Kernels.Intw

/-!
# l.kernels, helper: the symmetries of `ℤ⁴` at order zero

`H(0)(ρe,ρe') = σ(e)σ(e')H(0)(e,e')` for the permutations and the reflections (the symmetry of the local action, as for
the inversion in the helper Sp.Inv, at the flat field); with the same property of `𝒟𝒟*` and `𝒟*𝒟` the kernel `pU 0` is
invariant with the signs of `padS`, and it is a multiple of `1` on the colours.
-/

@[expose] public section

noncomputable section

open Set Complex

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A symmetry of links and points with signs. -/
structure LSym where
  rL : Link ℤ ≃ Link ℤ
  rP : Pt ℤ ≃ Pt ℤ
  sn : Link ℤ → ℝ
  sn_sq : ∀ e, sn e * sn e = 1
  sg : ∀ e x, Lib.Taylor.sg (rL e) (rP x) = sn e * Lib.Taylor.sg e x

section HS

variable (Θ : Sym ℤ) (T : LSym)
  (hp : ∀ (B : Field ℤ (Lie N)) (f : Link ℤ), Θ.pull (expMul B 1) f = expSU (T.sn f • B (T.rL f)))

include hp

lemma pull_one' : Θ.pull (1 : Field ℤ (SU N)) = 1 := by
  funext f
  have := hp 0 f
  rw [Lib.Taylor.expMul_zero, Pi.zero_apply, smul_zero, Lib.SUChart.expSU_zero'] at this
  exact this

lemma pull_z2 (s : ℝ) (e e' : Link ℤ) (v w : Lie N) : Θ.pull (expMul (s • Lib.Taylor.z2 (T.rL e) (T.rL e') v w) 1) =
    expMul (s • Lib.Taylor.z2 e e' (T.sn e • v) (T.sn e' • w)) 1 := by
  funext f
  rw [hp]
  show _ = expSU ((s • Lib.Taylor.z2 e e' (T.sn e • v) (T.sn e' • w)) f) * 1
  rw [mul_one]
  congr 1
  have h : ∀ (g : Link ℤ) (u : Lie N), T.sn f • atLink (T.rL g) u (T.rL f) = atLink g (T.sn g • u) f := fun g u => by
    by_cases hg : f = g
    · subst hg; simp [atLink]
    · have hg' : T.rL f ≠ T.rL g := fun h => hg (T.rL.injective h)
      simp [atLink, hg, hg']
  simp only [Lib.Taylor.z2, Pi.smul_apply, Pi.add_apply, smul_add, ← h]
  rw [smul_comm s, smul_comm s]

lemma Q_sym (W : LocalAction N c Cj) (e e' : Link ℤ) (v w : Lie N) :
    Lib.Taylor.Qf W.toLocalTerms 0 0 (T.rL e) (T.rL e') v w = Lib.Taylor.Qf W.toLocalTerms 0 0 e e' (T.sn e • v) (T.sn e' • w) := by
  unfold Lib.Taylor.Qf
  rw [Lib.Laplace.magField_zero, ← Lib.Taylor.iteratedDeriv_diff, ← Lib.Taylor.iteratedDeriv_diff]
  congr 1
  funext s
  rw [← W.symm Θ _ _ (Lib.Taylor.finDiff_z2 1 s (T.rL e) (T.rL e') v w), pull_z2 Θ T hp, pull_one' Θ T hp]

lemma HS_sym (W : LocalAction N c Cj) (e e' : Link ℤ) (α β : LieIdx N) :
    Lib.Laplace.HS W.toLocalTerms (T.rL e) (T.rL e') (lieBasis N α) (lieBasis N β) =
      T.sn e * T.sn e' * Lib.Laplace.HS W.toLocalTerms e e' (lieBasis N α) (lieBasis N β) := by
  have h0 : ‖(0 : Lie N)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have h1 := Lib.Taylor.polar W.toLocalTerms h0 0 (T.rL e) (T.rL e') (lieBasis N α) (lieBasis N β)
  have h2 := Lib.Taylor.polar W.toLocalTerms h0 0 e e' (T.sn e • lieBasis N α) (T.sn e' • lieBasis N β)
  rw [Q_sym Θ T hp, Q_sym Θ T hp, Q_sym Θ T hp, smul_zero, smul_zero, ← h2, Lib.Laplace.magField_zero] at h1
  have h3 := mul_left_cancel₀ (two_ne_zero) h1
  refine Eq.trans h3 ?_
  unfold Lib.Laplace.HS
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hm : ∀ (r : ℝ) (Y : Lie N), r • Y = matAct (r • (1 : LieEnd N)) Y := fun r Y => by
    rw [Lib.SUChart.matAct_smul_left, Lib.SUChart.matAct_one]
  rw [hm, hm, Lib.Taylor.hess2_mat (Lib.Taylor.hT_dep _ p) (Lib.Taylor.hT_smooth _ p), Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul,
    mul_comm (T.sn e')]
  rfl

end HS

/-! ## `𝒟𝒟*` and `𝒟*𝒟` -/

lemma sg_notMem {f : Link ℤ} {x : Pt ℤ} (hx : x ∉ ({f.1, f.tgt} : Finset (Pt ℤ))) : Lib.Taylor.sg f x = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [Lib.Taylor.sg, hx.1, hx.2]

lemma DDs_fin (e e' : Link ℤ) : Lib.Laplace.DDs e e' = ∑ᶠ x, Lib.Taylor.sg e x * Lib.Taylor.sg e' x :=
  (finsum_eq_sum_of_support_subset _ fun x hx => by
    by_contra hc
    exact hx (by beta_reduce; rw [sg_notMem hc, zero_mul])).symm

lemma lapS_fin (y z : Pt ℤ) : lapS y z = ∑ᶠ e, Lib.Taylor.sg e y * Lib.Taylor.sg e z := by
  rw [← sum_Sx]
  exact (finsum_eq_sum_of_support_subset _ fun e he => by
    by_contra hc
    exact he (by beta_reduce; rw [Lib.Taylor.sg_eq_zero (f := e) (x := z) hc, mul_zero])).symm

lemma LSym.DDs (T : LSym) (e e' : Link ℤ) : Lib.Laplace.DDs (T.rL e) (T.rL e') = T.sn e * T.sn e' * Lib.Laplace.DDs e e' := by
  rw [DDs_fin, DDs_fin, ← finsum_comp_equiv T.rP, mul_finsum']
  · exact finsum_congr fun x => by rw [T.sg, T.sg]; ring
  · refine (Finset.finite_toSet ({e.1, e.tgt} : Finset (Pt ℤ))).subset fun x hx => ?_
    by_contra hc
    exact hx (by beta_reduce; rw [sg_notMem hc, zero_mul])

lemma LSym.lapS (T : LSym) (y z : Pt ℤ) : Kernels.lapS (T.rP y) (T.rP z) = Kernels.lapS y z := by
  rw [lapS_fin, lapS_fin, ← finsum_comp_equiv T.rL]
  refine finsum_congr fun e => ?_
  rw [T.sg, T.sg]
  linear_combination (Lib.Taylor.sg e y * Lib.Taylor.sg e z) * T.sn_sq e

/-! ## The permutations and the reflections -/

lemma sg_same (P : Pt ℤ ≃ Pt ℤ) {e f : Link ℤ} (h1 : f.1 = P e.1) (h2 : f.tgt = P e.tgt) (x : Pt ℤ) :
    Lib.Taylor.sg f (P x) = Lib.Taylor.sg e x := by
  unfold Lib.Taylor.sg; rw [h1, h2]; simp only [P.injective.eq_iff]

lemma sg_swap (P : Pt ℤ ≃ Pt ℤ) {e f : Link ℤ} (h1 : f.1 = P e.tgt) (h2 : f.tgt = P e.1) (x : Pt ℤ) :
    Lib.Taylor.sg f (P x) = -Lib.Taylor.sg e x := by
  unfold Lib.Taylor.sg; rw [h1, h2]; simp only [P.injective.eq_iff]; ring

/-- The symmetry given by a permutation. -/
def permLS (π : Equiv.Perm Dir) : LSym where
  rL := (Lib.Torus.permPt π).prodCongr π
  rP := Lib.Torus.permPt π
  sn _ := 1
  sn_sq _ := one_mul 1
  sg e x := by
    rw [one_mul]
    exact sg_same (Lib.Torus.permPt π) (e := e) rfl (by
      show Lib.Torus.permPt π e.1 + unit (π e.2) = Lib.Torus.permPt π (e.1 + unit e.2)
      rw [Lib.Torus.permPt_add, Lib.Torus.permPt_unit]) x

/-- The reflection of the coordinate `k` of the points. -/
def reflPt (k : Dir) : Pt ℤ ≃ Pt ℤ where
  toFun x := Function.update x k (-x k)
  invFun x := Function.update x k (-x k)
  left_inv x := by simp
  right_inv x := by simp

lemma reflPt_apply (k : Dir) (x : Pt ℤ) (a : Dir) : reflPt k x a = if a = k then -x a else x a := by
  show Function.update x k (-x k) a = _
  by_cases h : a = k
  · subst h; simp
  · simp [h]

lemma reflPt_add (k : Dir) (x y : Pt ℤ) : reflPt k (x + y) = reflPt k x + reflPt k y := by
  funext a
  simp only [reflPt_apply, Pi.add_apply]
  split_ifs <;> ring

lemma reflPt_unit (k i : Dir) : reflPt k (unit i) = if i = k then -unit k else unit i := by
  funext a
  rw [reflPt_apply]
  by_cases h : i = k
  · subst h
    by_cases h' : a = i
    · subst h'; simp
    · simp [h', unit]
  · by_cases h' : a = k
    · subst h'; simp [h, unit, Ne.symm h]
    · simp [h, h']

/-- The reflection of the links. -/
def reflL (k : Dir) (e : Link ℤ) : Link ℤ := (reflPt k e.1 - (if e.2 = k then unit k else 0), e.2)

lemma reflL_reflL (k : Dir) (e : Link ℤ) : reflL k (reflL k e) = e := by
  refine Prod.ext ?_ rfl
  show reflPt k (reflPt k e.1 - if e.2 = k then unit k else 0) - (if e.2 = k then unit k else 0) = e.1
  have h1 : ∀ x y : Pt ℤ, reflPt k (x - y) = reflPt k x - reflPt k y := fun x y => by
    rw [eq_sub_iff_add_eq, ← reflPt_add, sub_add_cancel]
  rw [h1, show reflPt k (reflPt k e.1) = e.1 from (reflPt k).left_inv e.1]
  split_ifs
  · rw [reflPt_unit, if_pos rfl]; abel
  · rw [show reflPt k (0 : Pt ℤ) = 0 by funext a; simp [reflPt_apply]]; abel

/-- The symmetry given by a reflection. -/
def reflLS (k : Dir) : LSym where
  rL := Function.Involutive.toPerm (reflL k) (reflL_reflL k)
  rP := reflPt k
  sn e := if e.2 = k then -1 else 1
  sn_sq e := by split_ifs <;> norm_num
  sg e x := by
    by_cases h : e.2 = k
    · rw [if_pos h, neg_one_mul]
      refine sg_swap (reflPt k) (e := e) ?_ ?_ x
      · show reflPt k e.1 - (if e.2 = k then unit k else 0) = reflPt k (e.1 + unit e.2)
        rw [reflPt_add, reflPt_unit, if_pos h, if_pos h]; abel
      · show reflPt k e.1 - (if e.2 = k then unit k else 0) + unit e.2 = reflPt k e.1
        rw [if_pos h, h]; abel
    · rw [if_neg h, one_mul]
      refine sg_same (reflPt k) (e := e) ?_ ?_ x
      · show reflPt k e.1 - (if e.2 = k then unit k else 0) = reflPt k e.1
        rw [if_neg h, sub_zero]
      · show reflPt k e.1 - (if e.2 = k then unit k else 0) + unit e.2 = reflPt k (e.1 + unit e.2)
        rw [reflPt_add, reflPt_unit, if_neg h, if_neg h, sub_zero]

lemma pull_perm (π : Equiv.Perm Dir) (B : Field ℤ (Lie N)) (f : Link ℤ) :
    (⟨π, fun _ => false, 0⟩ : Sym ℤ).pull (expMul B 1) f = expSU ((permLS π).sn f • B ((permLS π).rL f)) := by
  have h : (⟨π, fun _ => false, 0⟩ : Sym ℤ).applyLink f = ((permLS π).rL f, true) := by
    show (((Sym.apply _ f.1, π f.2), true) : Link ℤ × Bool) = _
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext k
    show (if false = true then (-1 : ℤ) else 1) * f.1 (π.symm k) + 0 = f.1 (π.symm k)
    simp
  unfold Sym.pull
  rw [h, if_pos rfl]
  show expSU (B _) * 1 = expSU ((1 : ℝ) • B _)
  rw [mul_one, one_smul]

lemma pull_refl (a : Dir) (B : Field ℤ (Lie N)) (f : Link ℤ) :
    (⟨1, fun k => decide (k = a), 0⟩ : Sym ℤ).pull (expMul B 1) f = expSU ((reflLS a).sn f • B ((reflLS a).rL f)) := by
  have ha : (⟨1, fun k => decide (k = a), 0⟩ : Sym ℤ).apply f.1 = reflPt a f.1 := by
    funext k
    show (if decide (k = a) = true then (-1 : ℤ) else 1) * f.1 k + 0 = _
    rw [reflPt_apply]
    by_cases h : k = a <;> simp [h]
  have h : (⟨1, fun k => decide (k = a), 0⟩ : Sym ℤ).applyLink f =
      ((reflLS a).rL f, !decide (f.2 = a)) := by
    show (if decide (f.2 = a) = true then ((Sym.apply _ f.1 - unit f.2, f.2), false) else ((Sym.apply _ f.1, f.2), true))
      = ((reflPt a f.1 - (if f.2 = a then unit a else 0), f.2), !decide (f.2 = a))
    rw [ha]
    by_cases h : f.2 = a
    · simp [h]
    · simp [h]
  unfold Sym.pull
  rw [h]
  show (if (!decide (f.2 = a)) = true then expSU (B _) * 1 else (expSU (B _) * 1)⁻¹) =
    expSU ((if f.2 = a then (-1 : ℝ) else 1) • B _)
  by_cases h : f.2 = a
  · simp [h, Lib.SUChart.expSU_neg]
  · simp [h]

/-! ## `pU` at order zero -/

variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The action of the symmetry on `Us`. -/
def LSym.act (T : LSym) (u : Us) : Us :=
  match u.2 with
  | some i => eL (T.rL (u.1, i))
  | none => eP (T.rP u.1)

/-- The signs on `Us`. -/
def LSym.sU (T : LSym) (u : Us) : ℝ :=
  match u.2 with
  | some i => T.sn (u.1, i)
  | none => 1

lemma HS_diag (Fd : M2.PertFlow K q) (e e' : Link ℤ) (γ δ : LieIdx N) :
    Lib.Laplace.HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N γ) =
      Lib.Laplace.HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N δ) (lieBasis N δ) := by
  obtain ⟨c', C, hc', hb⟩ := Lib.Laplace.kseq_limit Fd
  rw [← sub_eq_zero]
  refine Lib.Laplace.eq_zero_of_exp (A := 2 * C) hc' fun m => ?_
  have h : ∀ γ : LieIdx N, |Kseq K.params m e e' - Lib.Laplace.HS (Fd.Winf 0).toLocalTerms e e' (lieBasis N γ) (lieBasis N γ)| ≤
      C * Real.exp (-(c' * m)) := fun γ => by
    have h1 := (hb m e γ γ).1
    have h2 : _ ≤ ∑' e', _ := h1.le_tsum e' fun _ _ => abs_nonneg _
    have h3 := h2.trans (hb m e γ γ).2
    rwa [if_pos rfl, mul_one] at h3
  have h1 := abs_le.1 (h γ)
  have h2 := abs_le.1 (h δ)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `𝒦` and `𝒟𝒟*` at order zero on the links. -/
lemma pU0_LL (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (x x' : Pt ℤ) (i j : Dir) (α β : LieIdx N) :
    pU W X 0 (x, some i) (x', some j) α β = Lib.Laplace.HS W (x, i) (x', j) (lieBasis N α) (lieBasis N β) +
      Lib.Laplace.DDs (x, i) (x', j) * (1 : LieEnd N) α β := by
  rw [pU_LL W X (Nat.zero_le 2)]
  exact Lib.Laplace.cf_zero W hX (x, i) (x', j) α β

/-- `pU 0` is a multiple of the identity on the colours. -/
lemma pU0_scalar (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (u u' : Us) :
    ∃ r : ℝ, pU (Fd.Winf 0).toLocalTerms X 0 u u' = r • (1 : LieEnd N) := by
  obtain ⟨x, o⟩ := u
  obtain ⟨x', o'⟩ := u'
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨lapS x x', by rw [pU_PP, if_pos rfl]⟩
    | some j => exact ⟨0, by rw [pU_PL, zero_smul]⟩
  | some i =>
    cases o' with
    | none => exact ⟨0, by rw [pU_LP, zero_smul]⟩
    | some j =>
      rcases isEmpty_or_nonempty (LieIdx N) with hE | ⟨⟨γ⟩⟩
      · exact ⟨0, by ext α; exact (hE.false α).elim⟩
      refine ⟨Lib.Laplace.HS (Fd.Winf 0).toLocalTerms (x, i) (x', j) (lieBasis N γ) (lieBasis N γ) + Lib.Laplace.DDs (x, i) (x', j), ?_⟩
      ext α β
      rw [pU0_LL _ hX, Matrix.smul_apply, smul_eq_mul]
      by_cases h : α = β
      · subst h; rw [HS_diag Fd _ _ α γ, Matrix.one_apply_eq]; ring
      · rw [Lib.Laplace.HS_offdiag Fd _ _ h, Matrix.one_apply_ne h]; ring

/-- The invariance of `pU 0`. -/
lemma pU0_sym (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (Θ : Sym ℤ) (T : LSym)
    (hp : ∀ (B : Field ℤ (Lie N)) (f : Link ℤ), Θ.pull (expMul B 1) f = expSU (T.sn f • B (T.rL f))) (u u' : Us) :
    pU W.toLocalTerms X 0 (T.act u) (T.act u') = (T.sU u * T.sU u') • pU W.toLocalTerms X 0 u u' := by
  obtain ⟨x, o⟩ := u
  obtain ⟨x', o'⟩ := u'
  cases o with
  | none =>
    cases o' with
    | none =>
      show pU _ X 0 (T.rP x, none) (T.rP x', none) = (1 * 1 : ℝ) • _
      rw [pU_PP, pU_PP, T.lapS, one_mul, one_smul]
    | some j =>
      show pU _ X 0 (T.rP x, none) ((T.rL (x', j)).1, some (T.rL (x', j)).2) = _
      rw [pU_PL, pU_PL, smul_zero]
  | some i =>
    cases o' with
    | none =>
      show pU _ X 0 ((T.rL (x, i)).1, some (T.rL (x, i)).2) (T.rP x', none) = _
      rw [pU_LP, pU_LP, smul_zero]
    | some j =>
      show pU _ X 0 ((T.rL (x, i)).1, some (T.rL (x, i)).2) ((T.rL (x', j)).1, some (T.rL (x', j)).2) =
        (T.sn (x, i) * T.sn (x', j)) • _
      ext α β
      rw [Matrix.smul_apply, pU0_LL _ hX, pU0_LL _ hX]
      show Lib.Laplace.HS _ (T.rL (x, i)) (T.rL (x', j)) _ _ + Lib.Laplace.DDs (T.rL (x, i)) (T.rL (x', j)) * _ = _
      rw [HS_sym Θ T hp, T.DDs, smul_eq_mul]; ring

end YMFlow.M3.Proofs.Kernels
