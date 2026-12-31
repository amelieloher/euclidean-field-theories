module

public import YMFlow.M2.Proofs.OnEvent.TaylorOp
public import YMFlow.M2.Proofs.OnEvent.FormalT
public import YMFlow.M2.Proofs.OnEvent.ExactT
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Taylor.Taylor38

/-!
# OnEvent: the Taylor expansion of `D_{b_l}⋯D_{b_1}1` at `Q = Q(exp(sA))` (09:336-343)

`ℒ(B, Q) = s^{-2} Σ_f ρ(exp(sB_f)Q_f⁻¹)`. With `Q_f = q_f(exp(sA))` the derivatives of `ℒ` in `B` are, up to
`O(s^{n+1})` times a power of the size of the fields, the truncated series of the derivatives of
`Y_0 + sY_1 + ⋯`; so the operators are those of the formal averages.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.Lib.Series YMFlow.Lib.Poly YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {Lc Lf : ℕ+}

/-! ## The polynomials -/

/-- `½ Σ_b λ_b²`. -/
def y0q (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) : MvPolynomial (Sl Lc Lf N) ℝ :=
  MvPolynomial.C (1 / 2) * ∑ b : Cs Lc N, lamT T b ^ 2

/-- The series `Y_0 + sY_1 + ⋯`, the part of `Y_0` which depends on `B`. -/
def yt (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (k : ℕ) :
    MvPolynomial (Sl Lc Lf N) ℝ := if k = 0 then y0q T else y k

/-- Iterated derivatives in the coarse variables. -/
def itP : List (Cs Lc N) → MvPolynomial (Sl Lc Lf N) ℝ → MvPolynomial (Sl Lc Lf N) ℝ
  | [], p => p
  | b :: L, p => MvPolynomial.pderiv (Sum.inr b.1, b.2) (itP L p)

theorem pderiv_lamT (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (b b' : Cs Lc N) :
    MvPolynomial.pderiv (Sum.inr b.1, b.2) (lamT T b') = if b' = b then 1 else 0 := by
  have h : ∀ x, MvPolynomial.pderiv (Sum.inr b.1, b.2)
      (MvPolynomial.C (T b'.1 x) * MvPolynomial.X (Sum.inl x, b'.2) : MvPolynomial (Sl Lc Lf N) ℝ) = 0 := fun x => by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]
  rw [lamT, map_sub, map_sum, Finset.sum_eq_zero fun x _ => h x, sub_zero]
  split_ifs with hb
  · rw [hb, MvPolynomial.pderiv_X_self]
  · exact MvPolynomial.pderiv_X_of_ne fun h => hb (by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2)

theorem pderiv_y0q (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (b : Cs Lc N) :
    MvPolynomial.pderiv (Sum.inr b.1, b.2) (y0q T) = lamT T b := by
  have h : ∀ b', MvPolynomial.pderiv (Sum.inr b.1, b.2) (lamT T b' ^ 2) =
      if b' = b then MvPolynomial.C 2 * lamT T b else 0 := fun b' => by
    rw [pow_two, MvPolynomial.pderiv_mul, pderiv_lamT]
    split_ifs with hb
    · rw [hb, show (2 : ℝ) = 1 + 1 by norm_num, map_add, MvPolynomial.C_1]; ring
    · ring
  rw [y0q, MvPolynomial.pderiv_C_mul, map_sum, Finset.sum_congr rfl fun b' _ => h b', Finset.sum_ite_eq' univ b,
    if_pos (mem_univ _), ← mul_assoc, ← MvPolynomial.C_mul]
  norm_num

/-- The series of the iterated derivatives. -/
def Lam (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (L : List (Cs Lc N)) :
    PowerSeries (MvPolynomial (Sl Lc Lf N) ℝ) := PowerSeries.mk fun k => itP L (yt T y k)

theorem Dl_fdT {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    {T : Link (Torus Lc) → Link (Torus Lf) → ℝ} {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}
    (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (L : List (Cs Lc N)) (hL : L.length ≤ 3) :
    (fdT R y).Dl L = dop (Lam T y) L := by
  refine Dl_eq_dop (fdT R y) (Lam T y) (fun a => ?_) (fun b L _ => ?_) L hL
  · ext1 k
    simp only [Lam, PowerSeries.coeff_mk, FormalData.Ls, map_add, coeff_liftS, itP, yt, ySer, PowerSeries.coeff_C, fdT]
    split_ifs with hk
    · rw [pderiv_y0q, map_zero, add_zero]
    · rw [zero_add]
  · ext1 k
    simp only [Lam, PowerSeries.coeff_mk, coeff_liftS, itP, fdT]

/-- The derivative of a polynomial in the coarse field. -/
theorem hasFDerivAt_fP (p : MvPolynomial (Sl Lc Lf N) ℝ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    ∃ D : Field (Torus Lc) (Lie N) →L[ℝ] ℝ, HasFDerivAt (fun B => fP p A B) D B ∧
      ∀ b : Cs Lc N, D (vC b) = fP (MvPolynomial.pderiv (Sum.inr b.1, b.2) p) A B := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, fun b => by simp [fP]⟩
    simp only [fP, MvPolynomial.eval_C]
    exact hasFDerivAt_const c B
  | add p q hp hq =>
    obtain ⟨D, hD, hD'⟩ := hp
    obtain ⟨G, hG, hG'⟩ := hq
    refine ⟨D + G, ?_, fun b => by rw [_root_.add_apply, hD', hG']; simp [fP]⟩
    simp only [fP, map_add]
    exact hD.add hG
  | mul_X p a hp =>
    obtain ⟨D, hD, hD'⟩ := hp
    obtain ⟨x | f, α⟩ := a
    · have e : (fun B => fP (p * MvPolynomial.X (Sum.inl x, α)) A B) =
          fun B => fP p A B * inner ℝ (lieBasis N α) (A x) := by funext B; simp [fP, cW_apply_inl]
      refine ⟨inner ℝ (lieBasis N α) (A x) • D, by rw [e]; exact hD.mul_const _, fun b => ?_⟩
      rw [_root_.smul_apply, hD', smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp)]
      simp [fP, cW_apply_inl, mul_comm]
    · have e : (fun B => fP (p * MvPolynomial.X (Sum.inr f, α)) A B) =
          fun B => fP p A B * inner ℝ (lieBasis N α) (B f) := by funext B; simp [fP, cW_apply_inr]
      set G : Field (Torus Lc) (Lie N) →L[ℝ] ℝ := (innerSL ℝ (lieBasis N α)).comp (ContinuousLinearMap.proj f) with hG
      have h1 : HasFDerivAt (fun B : Field (Torus Lc) (Lie N) => inner ℝ (lieBasis N α) (B f)) G B := G.hasFDerivAt
      refine ⟨_, by rw [e]; exact hD.mul h1, fun b => ?_⟩
      have h2 : G (vC b) = if (Sum.inr b.1, b.2) = ((Sum.inr f, α) : Sl Lc Lf N) then 1 else 0 := by
        change inner ℝ (lieBasis N α) (vC b f) = _
        rw [vC, atLink]
        by_cases hf : b.1 = f
        · rw [hf, Pi.single_eq_same, (lieBasis N).inner_eq_ite]
          by_cases hα : α = b.2
          · rw [if_pos hα, if_pos (by rw [hα])]
          · rw [if_neg hα, if_neg (by simp [Ne.symm hα])]
        · rw [Pi.single_eq_of_ne (Ne.symm hf), inner_zero_right, if_neg (by simp [hf])]
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, hD', h2, MvPolynomial.pderiv_mul]
      by_cases h : (Sum.inr b.1, b.2) = ((Sum.inr f, α) : Sl Lc Lf N)
      · rw [if_pos h, h, MvPolynomial.pderiv_X_self]
        simp only [fP, map_add, map_mul, map_one, MvPolynomial.eval_X, cW_apply_inr, smul_eq_mul]
        ring
      · rw [if_neg h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
        simp only [fP, map_add, map_mul, map_zero, MvPolynomial.eval_X, cW_apply_inr, smul_eq_mul]
        ring

theorem fP_itP (p : MvPolynomial (Sl Lc Lf N) ℝ) (A : Field (Torus Lf) (Lie N)) (L : List (Cs Lc N)) :
    (fun B => fP (itP L p) A B) = itD vC (fun B => fP p A B) L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    funext B
    obtain ⟨D, hD, hD'⟩ := hasFDerivAt_fP (itP L p) A B
    simp only [itD, ← ih]
    rw [hD.fderiv, hD', itP]

/-! ## The derivatives of `Y_k` in the coarse field -/

theorem contDiff_tC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} (hh : Sm0 h) (k : ℕ) {n : ℕ} :
    ContDiff ℝ (n : WithTop ℕ∞) (tC k h) := by
  have e : tC k h = fun x => iteratedFDeriv ℝ k h 0 (fun _ => x) / (k.factorial : ℝ) := by
    funext x; exact taylorCoeff_ray (hh.nat k)
  rw [e]
  exact ((iteratedFDeriv ℝ k h 0).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).div_const _

/-- The polynomials `y` are the vertices `Y_k`, `k ≥ 1`, on the fields which vanish on the tree. -/
def IsY (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) : Prop :=
  ∀ k, 1 ≤ k → ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT K.b e → A e = 0) →
    fP (y k) A B = torusYj K W H k A B

theorem sm0_gt (K : Construction N ε) (i : Dir) : Sm0 (YMFlow.Lib.Torus.gt K i) := YMFlow.Lib.Torus.contDiffAt_gt K i

theorem sm0_gt_ellR (K : Construction N ε) (f : Link (Torus Lc)) :
    Sm0 (fun Q : EF N Lf Lc => YMFlow.Lib.Torus.gt K f.2 (ellR K f Q)) := by
  have h := sm0_gt K f.2
  rw [Sm0, ← map_zero (ellR K f : EF N Lf Lc →L[ℝ] _)] at h
  exact h.comp 0 (ellR K f : EF N Lf Lc →L[ℝ] _).contDiff.contDiffAt

/-- The dependence of `Y_k` on the coarse field. -/
theorem Yj_split (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hb : (Lf : ℕ) = K.b * Lc) (k : ℕ) (A : Field (Torus Lf) (Lie N)) : ∃ a : ℝ, ∀ B : Field (Torus Lc) (Lie N),
    torusYj K W H k A B = ∑ f, tC (k + 2) (YMFlow.Lib.Torus.gt K f.2) (ellR K f (A, B)) + a := by
  obtain ⟨r, hr, Λ, -, hg⟩ := good_all (Cj := Cj) K H hc (k + 2)
  have e' : Link (Torus Lf) := ((0 : Pt (Torus Lf)), (0 : Dir))
  have hW : ContDiffAt ℝ (k + 2 : ℕ) (FW (W 0) (Lf := Lf) (Lc := Lc)) 0 :=
    (hg (W 0) Lf Lc hb e').2.1.smooth 0 (by simpa using hr)
  have hray : ∀ (B : Field (Torus Lc) (Lie N)) {F : EF N Lf Lc → ℝ}, ContDiffAt ℝ (k + 2 : ℕ) F 0 →
      ContDiffAt ℝ (k + 2 : ℕ) (fun σ : ℝ => F (σ • ((A, B) : EF N Lf Lc))) 0 := fun B F hF =>
    ContDiffAt.comp (0 : ℝ) (by rwa [zero_smul]) (contDiffAt_id.smul contDiffAt_const)
  refine ⟨taylorCoeff (k + 2) (fun σ => FW (W 0) (σ • ((A, 0) : EF N Lf Lc))) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ k + 2),
        taylorCoeff (k + 2 - 2 * h) (fun σ => FW (W h) (σ • ((A, 0) : EF N Lf Lc))) -
      taylorCoeff k (fun σ => FJ K.b H (σ • ((A, 0) : EF N Lf Lc))), fun B => ?_⟩
  have e1 : (fun σ : ℝ => FPhi K (W 0) (σ • ((A, B) : EF N Lf Lc))) = fun σ =>
      FW (W 0) (σ • ((A, B) : EF N Lf Lc)) +
        ∑ f, YMFlow.Lib.Torus.gt K f.2 (ellR K f (σ • ((A, B) : EF N Lf Lc))) := by
    funext σ
    rw [FPhi_eq]
    change _ + rhoSum K _ = _
    rw [rhoSum, Finset.sum_congr rfl fun f _ => rho_eq_gt K f _]
  have h2 : ∀ f : Link (Torus Lc), ContDiffAt ℝ (k + 2 : ℕ)
      (fun σ : ℝ => YMFlow.Lib.Torus.gt K f.2 (ellR K f (σ • ((A, B) : EF N Lf Lc)))) 0 := fun f =>
    hray B (F := fun Q => YMFlow.Lib.Torus.gt K f.2 (ellR K f Q)) ((sm0_gt_ellR K f).nat _)
  rw [yj_eq K W H k A B, e1, YMFlow.Lib.Torus.taylorCoeff_fun_add (hray B hW) (ContDiffAt.sum fun f _ => h2 f),
    YMFlow.Lib.Torus.taylorCoeff_fun_sum _ fun f _ => h2 f]
  have e2 : ∀ f : Link (Torus Lc), taylorCoeff (k + 2)
      (fun σ : ℝ => YMFlow.Lib.Torus.gt K f.2 (ellR K f (σ • ((A, B) : EF N Lf Lc)))) =
      tC (k + 2) (YMFlow.Lib.Torus.gt K f.2) (ellR K f (A, B)) := fun f => by
    simp only [map_smul, tC]
  rw [Finset.sum_congr rfl fun f _ => e2 f]
  change _ + _ + _ - _ = _
  have e3 : ∀ (w : Fin (q + 1)) (σ : ℝ), FW (W w) (σ • ((A, B) : EF N Lf Lc)) = FW (W w) (σ • ((A, 0) : EF N Lf Lc)) :=
    fun _ _ => rfl
  have e4 : ∀ σ : ℝ, FJ K.b H (σ • ((A, B) : EF N Lf Lc)) = FJ K.b H (σ • ((A, 0) : EF N Lf Lc)) := fun _ => rfl
  simp only [e3, e4]
  ring

/-- The direction of `b` read by the `ρ`-term of `f`. -/
def wR (K : Construction N ε) (f : Link (Torus Lc)) (b : Cs Lc N) : Cc K × Lie N := (0, vC b f)

theorem wR_ne (f : Link (Torus Lc)) (b : Cs Lc N) (h : f ≠ b.1) : wR K f b = 0 := by
  simp [wR, vC, atLink, Pi.single_eq_of_ne h]

theorem itD_ellR {g : Cc K × Lie N → ℝ} (A : Field (Torus Lf) (Lie N)) (f : Link (Torus Lc)) (L : List (Cs Lc N))
    (B : Field (Torus Lc) (Lie N)) (hg : ContDiffAt ℝ L.length g (ellR K f (A, B))) :
    itD vC (fun B => g (ellR K f ((A, B) : EF N Lf Lc))) L B = itD (wR K f) g L (ellR K f (A, B)) := by
  have e : ∀ B : Field (Torus Lc) (Lie N), ellR K f ((A, B) : EF N Lf Lc) =
      ellR K f ((A, 0) : EF N Lf Lc) + ((ellR K f : EF N Lf Lc →L[ℝ] _).comp (ContinuousLinearMap.inr ℝ _ _)) B := by
    intro B
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  have h := itD_comp_affine (v := vC) ((ellR K f : EF N Lf Lc →L[ℝ] _).comp (ContinuousLinearMap.inr ℝ _ _))
    (ellR K f ((A, 0) : EF N Lf Lc)) (h := g) (x := B) L (by rwa [← e])
  simp only [← e] at h
  exact h

/-- **The coefficients of the series of the derivatives of `Y_0 + sY_1 + ⋯`.** -/
theorem eval_Lam (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c)
    (W : Fin (q + 1) → LocalAction N c Cj) (hb : (Lf : ℕ) = K.b * Lc) {y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ}
    (hy : IsY K W H y) (L : List (Cs Lc N)) (hL : L ≠ []) (k : ℕ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    PowerSeries.coeff k (PowerSeries.map (MvPolynomial.eval (cW A B)) (Lam (TbT K.params Lc Lf) y L)) =
      ∑ f, itD (wR K f) (tC (k + 2) (YMFlow.Lib.Torus.gt K f.2)) L (ellR K f (A, B)) := by
  obtain ⟨a, ha⟩ := Yj_split (Lc := Lc) (K := K) H hc W hb k A
  have h0 : ∃ a : ℝ, ∀ B, fP (yt (TbT K.params Lc Lf) y k) A B =
      ∑ f, tC (k + 2) (YMFlow.Lib.Torus.gt K f.2) (ellR K f (A, B)) + a := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨a - (∑ e, ∑ e', perKern Lf Lf (W 0).kernel e e' * inner ℝ (A e) (A e')) / 2, fun B => ?_⟩
      have h1 := ha B
      rw [Y0_eq_Y0K hD K W H A B hA, Y0K] at h1
      have h2 : fP (yt (TbT K.params Lc Lf) y 0) A B =
          (∑ f, ‖B f - ∑ e, TbT K.params Lc Lf f e • A e‖ ^ 2) / 2 := by
        rw [yt, if_pos rfl, y0q, fP, map_mul, MvPolynomial.eval_C, map_sum, Fintype.sum_prod_type, one_div,
          inv_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← (lieBasis N).sum_sq_norm_inner_right]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_pow, Real.norm_eq_abs, sq_abs, lamT, map_sub, map_sum, inner_sub_right, inner_sum]
        simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, cW_apply_inl, cW_apply_inr, inner_smul_right]
      rw [h2]
      linarith
    · exact ⟨a, fun B => by rw [yt, if_neg hk, hy k (by omega) A B hA, ha B]⟩
  obtain ⟨a', ha'⟩ := h0
  have hs : ∀ f : Link (Torus Lc), ContDiffAt ℝ L.length
      (fun B : Field (Torus Lc) (Lie N) => tC (k + 2) (YMFlow.Lib.Torus.gt K f.2) (ellR K f ((A, B) : EF N Lf Lc))) B :=
    fun f => (contDiff_tC (sm0_gt K f.2) (k + 2)).contDiffAt.comp B
      ((ellR K f : EF N Lf Lc →L[ℝ] _).contDiff.contDiffAt.comp B (contDiffAt_const.prodMk contDiffAt_id))
  have hconst : itD vC (fun _ : Field (Torus Lc) (Lie N) => a') L B = 0 := by
    obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
    have : ∀ L' : List (Cs Lc N), ∃ a'' : ℝ, itD vC (fun _ : Field (Torus Lc) (Lie N) => a') L' = fun _ => a'' := by
      intro L'
      induction L' with
      | nil => exact ⟨a', rfl⟩
      | cons b L' ih =>
        obtain ⟨a'', h⟩ := ih
        exact ⟨0, by funext x; simp only [itD, h, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]⟩
    obtain ⟨a'', h⟩ := this L'
    simp only [itD, h, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]
  rw [PowerSeries.coeff_map, Lam, PowerSeries.coeff_mk]
  change (fun B => fP (itP L (yt (TbT K.params Lc Lf) y k)) A B) B = _
  rw [fP_itP, funext ha', itD_add L (ContDiffAt.sum fun f _ => hs f) contDiffAt_const, hconst, add_zero,
    itD_sum _ L fun f _ => hs f]
  exact Finset.sum_congr rfl fun f _ => itD_ellR A f L B (contDiff_tC (sm0_gt K f.2) (k + 2)).contDiffAt

/-! ## The derivatives of the `ρ`-terms -/

theorem gt_zero (K : Construction N ε) (i : Dir) : YMFlow.Lib.Torus.gt K i 0 = 0 := by
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  have h2 : K.q i (expMul (extendZero (XB K) (0 : Cc K × Lie N).1) 1) = 1 := by
    have : expMul (extendZero (XB K) (0 : Cc K × Lie N).1) 1 = (1 : Field ℤ (SU N)) := by
      funext e
      simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
    rw [this, YMFlow.Lib.Misc.q_one]
  unfold YMFlow.Lib.Torus.gt
  rw [h2, Prod.snd_zero, YMFlow.Lib.SUChart.expSU_zero', inv_one, mul_one, rho_one_Plaquette hN]

theorem fderiv_gt_zero (K : Construction N ε) (i : Dir) : fderiv ℝ (YMFlow.Lib.Torus.gt K i) 0 = 0 := by
  have hmin : IsLocalMin (YMFlow.Lib.Torus.gt K i) 0 := Filter.Eventually.of_forall fun Q => by
    rw [gt_zero]
    exact (rho_mem_Icc _).1
  exact hmin.fderiv_eq_zero

/-- The derivatives of `gt` in the coarse variable. -/
def Gt (K : Construction N ε) (i : Dir) (αs : List (LieIdx N)) : Cc K × Lie N → ℝ :=
  itD (fun α => ((0 : Cc K), lieBasis N α)) (YMFlow.Lib.Torus.gt K i) αs

theorem itD_wR (f : Link (Torus Lc)) (g : Cc K × Lie N → ℝ) {L : List (Cs Lc N)} (hL : ∀ b ∈ L, b.1 = f) :
    itD (wR K f) g L = itD (fun α => ((0 : Cc K), lieBasis N α)) g (L.map Prod.snd) := by
  rw [itD_map]
  refine itD_congr_dir g fun b hb => ?_
  simp only [wR, vC, atLink, hL b hb, Pi.single_eq_same]

/-- Constants uniform in a finite set. -/
theorem unif_finite {α : Type*} (S : Set α) (hS : S.Finite) (Q : α → ℝ → ℝ → Prop)
    (hm : ∀ a r r' M M', r' ≤ r → M ≤ M' → Q a r M → Q a r' M') (h : ∀ a ∈ S, ∃ r : ℝ, 0 < r ∧ ∃ M, Q a r M) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ a ∈ S, Q a r M := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, 1, le_rfl, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨r, hr, M, hM, h1⟩ := ih fun a ha => h a (Set.mem_insert_of_mem _ ha)
    obtain ⟨r', hr', M', h2⟩ := h a (Set.mem_insert _ _)
    refine ⟨min r r', lt_min hr hr', max M M', hM.trans (le_max_left _ _), fun b hb => ?_⟩
    rcases Set.mem_insert_iff.1 hb with rfl | hb
    · exact hm _ _ _ _ _ (min_le_right _ _) (le_max_right _ _) h2
    · exact hm _ _ _ _ _ (min_le_left _ _) (le_max_left _ _) (h1 b hb)

theorem unif_Gt (K : Construction N ε) (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ (i : Dir) (αs : List (LieIdx N)), αs.length ≤ 3 → ∀ z, ‖z‖ < r → ∀ k ≤ n,
      ContDiffAt ℝ (k : WithTop ℕ∞) (Gt K i αs) z ∧ ‖iteratedFDeriv ℝ k (Gt K i αs) z‖ ≤ M := by
  obtain ⟨r, hr, M, hM, h⟩ := unif_finite (Set.univ ×ˢ {αs : List (LieIdx N) | αs.length ≤ 3})
    (Set.finite_univ.prod (List.finite_length_le _ 3))
    (fun (a : Dir × List (LieIdx N)) r M => ∀ z, ‖z‖ < r → ∀ k ≤ n,
      ContDiffAt ℝ (k : WithTop ℕ∞) (Gt K a.1 a.2) z ∧ ‖iteratedFDeriv ℝ k (Gt K a.1 a.2) z‖ ≤ M)
    (fun a r r' M M' hr hM h z hz k hk => ⟨(h z (hz.trans_le hr) k hk).1, (h z (hz.trans_le hr) k hk).2.trans hM⟩)
    (fun a _ => by
      obtain ⟨r, hr, M, -, h⟩ := local_bound n (((sm0_gt K a.1).itD (v := fun α => ((0 : Cc K), lieBasis N α)) a.2).nat n)
      exact ⟨r, hr, M, fun z hz k hk => ⟨(h z hz).1.of_le (by exact_mod_cast hk), (h z hz).2 k hk⟩⟩)
  exact ⟨r, hr, M, hM, fun i αs hα => h (i, αs) ⟨trivial, hα⟩⟩

/-- The Taylor expansion of `s^{l-2}G(sz)`, with all remainders. -/
theorem abs_taylor_shift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {r M ρ : ℝ} (n l : ℕ)
    (hl : 1 ≤ l) (hl3 : l ≤ 3) (hG : ∀ z, ‖z‖ < r → ∀ k ≤ n + 3,
      ContDiffAt ℝ (k : WithTop ℕ∞) G z ∧ ‖iteratedFDeriv ℝ k G z‖ ≤ M) (hG0 : l = 1 → G 0 = 0) (z : E) (hM : 0 ≤ M)
    (hρ : 1 ≤ ρ) (hz : ‖z‖ ≤ ρ) {s : ℝ} (hs : 0 < s) (hsr : s * ρ < r) :
    |(s⁻¹) ^ 2 * (s ^ l * G (s • z)) - ∑ k ∈ range (n + 1), s ^ k * (if k + 2 < l then 0 else tC (k + 2 - l) G z)| ≤
      M * ρ ^ (n + 2) * s ^ (n + 1) := by
  have hsz : s * ‖z‖ < r := (mul_le_mul_of_nonneg_left hz hs.le).trans_lt hsr
  have hT : ∀ m ≤ n + 2, |G (s • z) - ∑ k ∈ range m, s ^ k * tC k G z| ≤ M * ρ ^ (n + 2) * s ^ m := by
    intro m hm
    have hp : ‖z‖ ^ m ≤ ρ ^ (n + 2) := (pow_le_pow_left₀ (norm_nonneg _) hz m).trans (pow_le_pow_right₀ hρ hm)
    rcases m with _ | m
    · have h0 := (hG (s • z) (by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hs]) 0 (Nat.zero_le _)).2
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      rw [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      exact h0.trans (le_mul_of_one_le_right hM (one_le_pow₀ hρ))
    · refine (abs_taylor_ray_le m (fun y hy => hG y hy (m + 1) (by omega)) z hs hsz).trans ?_
      calc M * (s ^ (m + 1) * ‖z‖ ^ (m + 1)) ≤ M * (s ^ (m + 1) * ρ ^ (n + 2)) := by gcongr
        _ = _ := by ring
  have key : ∀ m, l + m = n + 3 → (s⁻¹) ^ 2 * (s ^ l * G (s • z)) -
      (s⁻¹) ^ 2 * (s ^ l * ∑ k ∈ range m, s ^ k * tC k G z) =
        (s⁻¹) ^ 2 * s ^ l * (G (s • z) - ∑ k ∈ range m, s ^ k * tC k G z) := fun m _ => by ring
  have hfin : ∀ m, l + m = n + 3 → |(s⁻¹) ^ 2 * s ^ l * (G (s • z) - ∑ k ∈ range m, s ^ k * tC k G z)| ≤
      M * ρ ^ (n + 2) * s ^ (n + 1) := fun m hm => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hT m (by omega)) (by positivity)).trans (le_of_eq ?_)
    have : s ^ l * s ^ m = s ^ 2 * s ^ (n + 1) := by rw [← pow_add, ← pow_add, hm]; congr 1; ring
    calc (s⁻¹) ^ 2 * s ^ l * (M * ρ ^ (n + 2) * s ^ m) = (s⁻¹) ^ 2 * (M * ρ ^ (n + 2)) * (s ^ l * s ^ m) := by ring
      _ = (s⁻¹ * s) ^ 2 * (M * ρ ^ (n + 2) * s ^ (n + 1)) := by rw [this]; ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne']; ring
  suffices H : ∃ m, l + m = n + 3 ∧ ∑ k ∈ range (n + 1), s ^ k * (if k + 2 < l then 0 else tC (k + 2 - l) G z) =
      (s⁻¹) ^ 2 * (s ^ l * ∑ k ∈ range m, s ^ k * tC k G z) by
    obtain ⟨m, hm, e⟩ := H
    rw [e, key m hm]
    exact hfin m hm
  have hi : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  obtain rfl | rfl | rfl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · refine ⟨n + 2, by ring, ?_⟩
    rw [Finset.sum_range_succ' _ (n + 1), tC_zero, hG0 rfl, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_neg (by omega), show k + 2 - 1 = k + 1 by omega]
    calc _ = (s⁻¹ * s) ^ 2 * (s ^ k * tC (k + 1) G z) := by rw [hi]; ring
      _ = _ := by ring
  · refine ⟨n + 1, by ring, ?_⟩
    rw [← mul_assoc, ← mul_pow, hi, one_pow, one_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [if_neg (by omega), show k + 2 - 2 = k by omega]
  · refine ⟨n, by ring, ?_⟩
    rw [Finset.sum_range_succ' _ n, if_pos (by omega), mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_neg (by omega), show k + 1 + 2 - 3 = k by omega]
    calc _ = (s⁻¹ * s) ^ 2 * (s ^ (k + 1) * tC k G z) := by rw [hi]; ring
      _ = _ := by ring

theorem norm_ellR_apply_le (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ) (hB : ‖B f‖ ≤ ρ) : ‖ellR K f ((A, B) : EF N Lf Lc)‖ ≤ ρ := by
  rw [ellR_apply, Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hρ).2 fun e => hA _) hB

/-- **The exact derivatives of `ℒ`.** -/
theorem pdL_ellB (Y : Link (Torus Lc) → Prop) {s β : ℝ} (V₀ Q : Field (Torus Lc) (SU N)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (L : List (Cs Lc N)) (hL : L ≠ []) (hY : ∀ b ∈ L, Y b.1)
    (hQ : ∀ f, Y f → Q f = K.qLocal (expField (s • A)) f)
    (hg : ∀ f, ContDiffAt ℝ L.length (YMFlow.Lib.Torus.gt K f.2) (s • ellR K f ((A, B) : EF N Lf Lc))) :
    pdL (ellB Y s β V₀) vC L (B, jmS Q) =
      β * ∑ f, s ^ L.length * itD (wR K f) (YMFlow.Lib.Torus.gt K f.2) L (s • ellR K f ((A, B) : EF N Lf Lc)) := by
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  have hs : ∀ (f : Link (Torus Lc)) (n : ℕ), ContDiff ℝ (n : WithTop ℕ∞)
      (fun B : Field (Torus Lc) (Lie N) => rhoE (ent1 (wB Y s V₀ B f), jmS Q f)) := fun f n => by
    have := (contDiff_ent1_wB (n := (n : ℕ∞)) Y s V₀ f).prodMk
      (contDiff_const (c := jmS Q f) (𝕜 := ℝ) (E := Field (Torus Lc) (Lie N)) (n := ((n : ℕ∞) : WithTop ℕ∞)))
    exact contDiff_rhoE.comp this
  rw [pdL_eq (cInf_ellB Y s β V₀)]
  simp only [ellB]
  rw [itD_const_mul β L (ContDiff.sum fun f _ => hs f _).contDiffAt, itD_sum _ L fun f _ => (hs f _).contDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hall : ∀ b ∈ L, b.1 = f
  · have hYf : Y f := by
      obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
      rw [← hall b List.mem_cons_self]; exact hY b List.mem_cons_self
    have e : (fun B : Field (Torus Lc) (Lie N) => rhoE (ent1 (wB Y s V₀ B f), jmS Q f)) =
        fun B => (fun z => YMFlow.Lib.Torus.gt K f.2 (s • z)) (ellR K f ((A, B) : EF N Lf Lc)) := by
      funext B
      have h := rho_eq_gt K f (s • ((A, B) : EF N Lf Lc))
      rw [map_smul] at h
      simp only
      rw [← h, jmS, rhoE_eq hN, wB, if_pos hYf, hQ f hYf]
      rfl
    have hc : ContDiffAt ℝ L.length (fun z => YMFlow.Lib.Torus.gt K f.2 (s • z)) (ellR K f ((A, B) : EF N Lf Lc)) :=
      ContDiffAt.comp (g := YMFlow.Lib.Torus.gt K f.2) (f := fun z => s • z) _ (hg f)
        (contDiff_const_smul s).contDiffAt
    rw [e, itD_ellR A f L B hc, itD_scale s L (hg f)]
  · push Not at hall
    obtain ⟨b, hb, hbf⟩ := hall
    have h0 : wR K f b = 0 := wR_ne f b (Ne.symm hbf)
    rw [itD_eq_zero ⟨b, hb, h0⟩, mul_zero]
    set ψ : Lie N → ℝ := fun X => rhoE (ent1 (wB Y s V₀ (fun _ => X) f), jmS Q f) with hψ
    have hc : ContDiff ℝ L.length ψ := (hs f _).comp (contDiff_pi.2 fun _ => contDiff_id)
    have e := itD_comp_affine (v := vC (N := N)) (ContinuousLinearMap.proj f : Field (Torus Lc) (Lie N) →L[ℝ] Lie N) 0
      (h := ψ) (x := B) L hc.contDiffAt
    have h1 : (ContinuousLinearMap.proj f : Field (Torus Lc) (Lie N) →L[ℝ] Lie N) (vC b) = 0 := by
      change vC b f = 0
      rw [vC, atLink, Pi.single_eq_of_ne (Ne.symm hbf)]
    rw [itD_eq_zero (v := fun i => (ContinuousLinearMap.proj f : Field (Torus Lc) (Lie N) →L[ℝ] Lie N) (vC i))
      ⟨b, hb, h1⟩] at e
    refine Eq.trans ?_ e
    congr 1
    funext B
    simp [hψ, wB]

/-- **The derivatives of `ℒ` are close to the truncated series.** -/
theorem ap_pdL (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ (Lf Lc : ℕ+), (Lf : ℕ) = K.b * Lc → ∀ (W : Fin (q + 1) → LocalAction N c Cj)
      (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ), IsY K W H y → ∀ (Y : Link (Torus Lc) → Prop) (s ρ : ℝ), 0 < s → 1 ≤ ρ →
      s * ρ < r → ∀ (V₀ Q : Field (Torus Lc) (SU N)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
      (∀ f, Y f → Q f = K.qLocal (expField (s • A)) f) → ∀ L : List (Cs Lc N), L ≠ [] → L.length ≤ 3 → (∀ b ∈ L, Y b.1) →
      Ap s n (M * ρ ^ (n + 2)) (pdL (ellB Y s ((s⁻¹) ^ 2) V₀) vC L (B, jmS Q))
        (PowerSeries.map (MvPolynomial.eval (cW A B)) (Lam (TbT K.params Lc Lf) y L)) := by
  obtain ⟨r, hr, M, hM, hG⟩ := unif_Gt K (n + 3)
  refine ⟨r, hr, M, hM, fun Lf Lc hb W y hy Y s ρ hs hρ hsr V₀ Q A B hA hAρ hBρ hQ L hL hL3 hY => ?_⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hz : ∀ f, ‖ellR K f ((A, B) : EF N Lf Lc)‖ ≤ ρ := fun f =>
    norm_ellR_apply_le f A B (zero_le_one.trans hρ) hAρ (hBρ f)
  have hsz : ∀ f, ‖s • ellR K f ((A, B) : EF N Lf Lc)‖ < r := fun f => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hz f) hs.le).trans_lt hsr
  have hlen : 1 ≤ L.length := List.length_pos_iff.2 hL
  have hex := pdL_ellB (K := K) (β := (s⁻¹) ^ 2) Y V₀ Q A B L hL hY hQ
    fun f => (hG f.2 [] (by simp) _ (hsz f) L.length (by omega)).1
  have hco := fun k => eval_Lam hD H hc W hb hy L hL k A B hA
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  set L := b :: L' with hLdef
  -- only the term of the first link
  have hoff : ∀ f, f ≠ b.1 → ∀ g : Cc K × Lie N → ℝ, itD (wR K f) g L = fun _ => 0 := fun f hf g =>
    itD_eq_zero ⟨b, List.mem_cons_self, wR_ne f b hf⟩
  rw [Finset.sum_eq_single b.1 (fun f _ hf => by rw [hoff f hf, mul_zero]) (by simp)] at hex
  have hco' := fun k => (hco k).trans (Finset.sum_eq_single b.1 (fun f _ hf => by rw [hoff f hf]) (by simp))
  by_cases hall : ∀ a ∈ L, a.1 = b.1
  · rw [itD_wR b.1 _ hall] at hex
    simp only [itD_wR (K := K) b.1 _ hall] at hco'
    set αs := L.map Prod.snd with hαs
    have hαl : αs.length = L.length := by simp [hαs]
    have hcoef : ∀ k, PowerSeries.coeff k (PowerSeries.map (MvPolynomial.eval (cW A B)) (Lam (TbT K.params Lc Lf) y L)) =
        if k + 2 < L.length then 0 else tC (k + 2 - L.length) (Gt K b.1.2 αs) (ellR K b.1 (A, B)) := by
      intro k
      rw [hco' k]
      split_ifs with hk
      · rw [itD_tC_lt (sm0_gt K b.1.2) αs (k + 2) (by omega)]
      · have h := itD_tC (v := fun α => ((0 : Cc K), lieBasis N α)) (sm0_gt K b.1.2) αs (k + 2 - L.length)
        rw [show k + 2 - L.length + αs.length = k + 2 by omega] at h
        rw [h]; rfl
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hcoef k]
      split_ifs with hk2
      · rw [abs_zero]; positivity
      · obtain ⟨h1, h2⟩ := hG b.1.2 αs (by omega) 0 (by simpa using hr) (k + 2 - L.length) (by omega)
        refine (abs_tC_le h1 h2 _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hz _) _).trans (pow_le_pow_right₀ hρ (by omega))
    · rw [hex]
      simp only [evn, hcoef]
      refine abs_taylor_shift_le n L.length hlen hL3 (fun z hz k hk => hG b.1.2 αs (by omega) z hz k hk) (fun h1 => ?_)
        (ellR K b.1 (A, B)) hM0 hρ (hz _) hs hsr
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hαl.trans h1)
      rw [ha]
      simp only [Gt, itD, fderiv_gt_zero, _root_.zero_apply]
  · push Not at hall
    obtain ⟨a, ha, hab⟩ := hall
    have hz0 : ∀ g : Cc K × Lie N → ℝ, itD (wR K b.1) g L = fun _ => 0 := fun g =>
      itD_eq_zero ⟨a, ha, wR_ne b.1 a (Ne.symm hab)⟩
    simp only [hz0, mul_zero] at hex hco'
    refine ⟨fun k _ => by rw [hco' k, abs_zero]; positivity, ?_⟩
    rw [hex]
    simp only [evn, hco', mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

/-- **The operators at `Q(exp(sA))` are those of the formal averages**, up to `O(s^{n+1})`. -/
theorem ap_DLx (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ (Lf Lc : ℕ+), (Lf : ℕ) = K.b * Lc → ∀ (W : Fin (q + 1) → LocalAction N c Cj)
      (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ), IsY K W H y → ∀ (Y : Link (Torus Lc) → Prop) (s ρ : ℝ), 0 < s → s ≤ 1 →
      1 ≤ ρ → s * ρ < r → ∀ (V₀ Q : Field (Torus Lc) (SU N)) (A : Field (Torus Lf) (Lie N))
      (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
      (∀ f, Y f → Q f = K.qLocal (expField (s • A)) f) → ∀ L : List (Cs Lc N), L.length ≤ 3 → (∀ b ∈ L, Y b.1) →
      Ap s n (M * ρ ^ (3 * (n + 2))) (DLx (ellB Y s ((s⁻¹) ^ 2) V₀) vC L (B, jmS Q))
        (PowerSeries.map (MvPolynomial.eval (cW A B)) (dop (Lam (TbT K.params Lc Lf) y) L)) := by
  obtain ⟨r, hr, M, hM, h⟩ := ap_pdL (K := K) (Cj := Cj) (q := q) hD H hc n
  refine ⟨r, hr, 30 * ((n : ℝ) + 1) ^ 4 * M ^ 3, ?_,
    fun Lf Lc hb W y hy Y s ρ hs hs1 hρ hsr V₀ Q A B hA hAρ hBρ hQ L hL3 hY => ?_⟩
  · have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have h2 : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM
    nlinarith
  rw [DLx_eq_dop (cInf_ellB Y s _ V₀) vC _ L hL3, map_dop]
  have hP : 1 ≤ M * ρ ^ (n + 2) := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hρ)
  -- the polynomial only uses sublists of `L`
  classical
  have hsub : ∀ {R : Type} [CommRing R] (ℓ ℓ' : List (Cs Lc N) → R), (∀ L', L' ≠ [] → L'.length ≤ 3 →
      (∀ b ∈ L', b ∈ L) → ℓ L' = ℓ' L') → dop ℓ L = dop ℓ' L := by
    intro R _ ℓ ℓ' he
    rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
    · rfl
    · simp only [dop]; rw [he [c] (by simp) (by simp) (by simp)]
    · simp only [dop]
      rw [he [c] (by simp) (by simp) (by simp), he [b] (by simp) (by simp) (by simp),
        he [c, b] (by simp) (by simp) (by simp)]
    · simp only [dop]
      rw [he [c] (by simp) (by simp) (by simp), he [b] (by simp) (by simp) (by simp),
        he [a] (by simp) (by simp) (by simp), he [c, b] (by simp) (by simp) (by simp),
        he [c, a] (by simp) (by simp) (by simp), he [b, a] (by simp) (by simp) (by simp),
        he [c, b, a] (by simp) (by simp) (by simp)]
    · rfl
  set ℓ := fun L' => pdL (ellB Y s ((s⁻¹) ^ 2) V₀) vC L' (B, jmS Q)
  set F := fun L' => PowerSeries.map (MvPolynomial.eval (cW A B)) (Lam (TbT K.params Lc Lf) y L')
  rw [hsub ℓ (fun L' => if ∀ b ∈ L', b ∈ L then ℓ L' else 0) fun L' _ _ h' => (if_pos h').symm,
    hsub F (fun L' => if ∀ b ∈ L', b ∈ L then F L' else 0) fun L' _ _ h' => (if_pos h').symm]
  refine (Ap.dop hs.le hs1 hP L hL3 fun L' h1 h2 => ?_).mono hs.le (le_of_eq (by ring))
  split_ifs with h3
  · exact h Lf Lc hb W y hy Y s ρ hs hρ hsr V₀ Q A B hA hAρ hBρ hQ L' h1 h2 fun b hb => hY b (h3 b hb)
  · refine ⟨fun k _ => by rw [map_zero, abs_zero]; linarith, ?_⟩
    simp only [evn, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

end YMFlow.M2.Proofs.OnEvent
