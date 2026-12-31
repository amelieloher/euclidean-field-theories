module

public import YMFlow.M3.Proofs.Joint.Mem
public import YMFlow.M3.Proofs.Joint.Clause2
public import YMFlow.Lib.SUChart.PJ3
public import YMFlow.Lib.Torus.Torus04
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# x.joint, helper: `Q'` in transport frames

Near `t = 0` the value of `Q'` in transport frames at the coarse link `f` and the fine link `e` is
`D_i(e - b x_f) exp(a(f,e) t ad_X)`, `i` the direction of `f` and `D_i(e')` the matrix of the derivative of
`log(q_i(·)q_i(U)⁻¹)` at `U = U^{(t/b²)}` in the link `e'` (`frame_Q`). The gauge covariance of `q_i` gives the magnetic
translations and `ad_X`, and `q_inv` the inversion; `Q'` has finite range, so it is in the class `YMFlow.Lib.Resolvent.Gd`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open scoped Topology Matrix.Norms.Frobenius
open Filter YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (QprimeKer_eq_zero contDiffAt_qEntry eventually_differentiableAt_Lq eventually_hq hasDerivAt_qLine qMat qMat_tcM qPt tcM_mul_sum_at transField_single)

variable {N : ℕ} {ε : ℝ}

/-- The matrix of the derivative of `q_i` at `U` in the link `e`. -/
def dqE (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (e : Link ℤ) : LieEnd N := fun α β =>
  inner ℝ (lieBasis N α) (dq K U i (atLink e (lieBasis N β)))

theorem dqE_mul (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (e : Link ℤ) (M : LieEnd N) (α β : LieIdx N) :
    (dqE K U i e * M) α β = inner ℝ (lieBasis N α) (dq K U i (atLink e (matAct M (lieBasis N β)))) := by
  rw [Matrix.mul_apply, ← dq_basis]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [YMFlow.Lib.Misc.inner_matAct]
  simp [YMFlow.Lib.SUChart.Colour.inner_basis]

theorem mul_dqE (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (e : Link ℤ) (M M' : LieEnd N)
    (α β : LieIdx N) : (M * (dqE K U i e * M')) α β =
      inner ℝ (lieBasis N α) (matAct M (dq K U i (atLink e (matAct M' (lieBasis N β))))) := by
  rw [Matrix.mul_apply, YMFlow.Lib.Misc.inner_matAct]
  exact Finset.sum_congr rfl fun l _ => by rw [dqE_mul]

/-- `dq` at a gauge transform by powers of `exp X`. -/
theorem dqE_gauge (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) < K.δ₀) (X : Lie N)
    (φ : Pt ℤ → ℝ) (i : Dir) (e : Link ℤ) : dqE K (gaugeAct (fun x => expSU (φ x • X)) U) i e =
      Ex X (φ 0) * (dqE K U i e * Ex X (-φ e.1)) := by
  ext α β
  rw [mul_dqE]
  show inner ℝ _ (dq K _ i (atLink e _)) = _
  rw [dq_gauge K U hU, expSU_inv, adSU_expSU_eq, adSU_expSU_eq]

/-! ## The background field -/

section Bg
variable (K : Construction N ε) (X : Lie N)

/-- The fine background field. -/
abbrev Ub (t : ℝ) : Field ℤ (SU N) := magField (fineX K.b X) t

theorem eventually_small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v p, absSU (hol (translate v (Ub K X t)) p) < K.δ₀ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hδ := half_pos K.δ₀_pos
  obtain ⟨η, hη, h⟩ := exists_absSU_expSU_lt hN hδ
  have hc : Tendsto (fun t : ℝ => t • fineX K.b X) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun t : ℝ => t • fineX K.b X := continuous_id.smul continuous_const
    have := hc'.tendsto 0
    simp only [zero_smul] at this
    exact this
  filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 hη)] with t ht v p
  have h1 := hol_translate_magField hN _ t (K.δ₀ / 2) hδ.le (h _ (by simpa using ht)).le v p
  linarith [K.δ₀_pos]

theorem translate_zero' {G : Type} (U : Link ℤ → G) : translate (0 : Pt ℤ) U = U := by
  funext e; simp [translate]

theorem dqE_translate {t : ℝ} (ht : ∀ v p, absSU (hol (translate v (Ub K X t)) p) < K.δ₀) (v : Pt ℤ) (i : Dir)
    (e : Link ℤ) : dqE K (translate v (Ub K X t)) i e =
      dqE K (Ub K X t) i e * Ex (fineX K.b X) (t * (v 0 : ℝ) * (e.1 1 : ℝ)) := by
  have h0 := ht 0
  rw [translate_zero'] at h0
  rw [translate_magField]
  have h1 := dqE_gauge K (Ub K X t) h0 (fineX K.b X) (fun x => -(t * (v 0 : ℝ) * (x 1 : ℝ))) i e
  refine h1.trans ?_
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, neg_zero, Ex_zero, Matrix.one_mul, neg_neg]

theorem dqE_comm {t : ℝ} (ht : ∀ v p, absSU (hol (translate v (Ub K X t)) p) < K.δ₀) (i : Dir) (e : Link ℤ)
    (r : ℝ) : Ex (fineX K.b X) r * dqE K (Ub K X t) i e = dqE K (Ub K X t) i e * Ex (fineX K.b X) r := by
  have h0 := ht 0
  rw [translate_zero'] at h0
  have h1 := dqE_gauge K (Ub K X t) h0 (fineX K.b X) (fun _ => r) i e
  rw [gauge_const_magField] at h1
  conv_rhs => rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Ex_neg_mul, Matrix.mul_one]

/-! ## The inversion -/

theorem skewL_star (D : Mat N) : skewL N (star D) = -skewL N D := by
  rw [skewL_apply_Mixed, skewL_apply_Mixed]
  apply Subtype.ext
  show (2⁻¹ : ℂ) • (star D - star (star D)) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (star D - star (star D)).trace)) • 1 =
    -((2⁻¹ : ℂ) • (D - star D) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (D - star D).trace)) • 1)
  have h : star D - star (star D) = -(D - star D) := by rw [star_star]; abel
  rw [h, Matrix.trace_neg, smul_neg, mul_neg, mul_neg, neg_smul]
  abel

/-- `logSU` of the inverse of a curve through `1`. -/
theorem hasDerivAt_logSU_inv {V : ℝ → SU N} {D : Mat N} (h1 : V 0 = 1)
    (hV : HasDerivAt (fun s => ((V s : SU N) : Mat N)) D 0) :
    HasDerivAt (fun s => logSU (V s)⁻¹) (-skewL N D) 0 := by
  rw [← skewL_star]
  exact hasDerivAt_logSU_CovOps (V := fun s => (V s)⁻¹) (by rw [h1, _root_.inv_one]) hV.star

/-- The image of the link `e` under `x ↦ -x + b e_i`. -/
def iotaB (b : ℕ) (i : Dir) (e : Link ℤ) : Link ℤ := (-e.1 + coarseZ b (unit i) - unit e.2, e.2)

theorem iotaB_iotaB (b : ℕ) (i : Dir) (e : Link ℤ) : iotaB b i (iotaB b i e) = e := by
  refine Prod.ext ?_ rfl
  simp only [iotaB]
  abel

theorem invB_expMul (b : ℕ) (i : Dir) (U : Field ℤ (SU N)) (e : Link ℤ) (Z : Lie N) (s : ℝ) :
    YMFlow.Lib.Torus.invB b i (expMul (s • atLink (iotaB b i e) Z) U) =
      expMul (s • atLink e (-adSU (U (iotaB b i e))⁻¹ Z)) (YMFlow.Lib.Torus.invB b i U) := by
  funext l
  have e0 : ∀ W : Field ℤ (SU N), YMFlow.Lib.Torus.invB b i W l = (W (iotaB b i l))⁻¹ := fun W => by
    rw [YMFlow.Lib.Torus.invB, YMFlow.Lib.Torus.invSym_pull]; rfl
  rw [e0]
  simp only [expMul, Pi.smul_apply, atLink, e0]
  by_cases h : l = e
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_inv_rev, smul_neg, ← adSU_smul, ← adSU_neg, expSU_adSU, inv_inv,
      expSU_inv, neg_smul]
    group
  · have h' : iotaB b i l ≠ iotaB b i e := fun h' => h (by rw [← iotaB_iotaB b i l, h', iotaB_iotaB])
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', smul_zero, expSU_zero', one_mul, one_mul]

theorem dq_inv (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) < K.δ₀) (i : Dir)
    (hι : ∀ p, absSU (hol (YMFlow.Lib.Torus.invB K.b i U) p) < K.δ₀) (hq : K.q i U = 1) (e : Link ℤ) (Z : Lie N) :
    dq K (YMFlow.Lib.Torus.invB K.b i U) i (atLink e (adSU (U (iotaB K.b i e))⁻¹ Z)) =
      dq K U i (atLink (iotaB K.b i e) Z) := by
  set Y := -adSU (U (iotaB K.b i e))⁻¹ Z
  have h1 := hasDerivAt_dq K (YMFlow.Lib.Torus.invB K.b i U) (fun p => (hι p).le) i (atLink e Y)
  have h2 := hasDerivAt_logSU_inv (V := fun s => K.q i (expMul (s • atLink (iotaB K.b i e) Z) U) * (K.q i U)⁻¹)
    (by rw [YMFlow.Lib.Misc.expMul_zero_smul, mul_inv_cancel])
    ((hasDerivAt_q K U (fun p => (hU p).le) i (atLink (iotaB K.b i e) Z)).mul_const
      (star ((K.q i U : SU N) : Mat N)))
  have hev : (fun s : ℝ => logSU (K.q i (expMul (s • atLink e Y) (YMFlow.Lib.Torus.invB K.b i U)) *
      (K.q i (YMFlow.Lib.Torus.invB K.b i U))⁻¹)) =ᶠ[𝓝 0]
      fun s => logSU (K.q i (expMul (s • atLink (iotaB K.b i e) Z) U) * (K.q i U)⁻¹)⁻¹ := by
    filter_upwards [eventually_hol_small U hU (iotaB K.b i e) Z,
      eventually_hol_small (YMFlow.Lib.Torus.invB K.b i U) hι e Y] with s hs hs'
    rw [← invB_expMul] at hs' ⊢
    rw [YMFlow.Lib.Torus.q_inv K _ i (fun p => (hs p).le) (fun p => (hs' p).le),
      YMFlow.Lib.Torus.q_inv K U i (fun p => (hU p).le) (fun p => (hι p).le), hq]
    simp
  have h3 := (h1.congr_of_eventuallyEq hev.symm).unique h2
  have h4 : atLink e Y = (-1 : ℝ) • atLink e (adSU (U (iotaB K.b i e))⁻¹ Z) := by
    funext l
    simp only [Pi.smul_apply, atLink, Pi.single_apply]
    split_ifs <;> simp [Y]
  rw [h4, dq_smul, neg_one_smul] at h3
  exact neg_injective h3

theorem Ub_eq_one (t : ℝ) (i : Dir) : magField X t ((0 : Pt ℤ), i) = 1 := by
  rw [YMFlow.Lib.Misc.magField_th1]
  have h : YMFlow.Lib.Laplace.th1 ((0 : Pt ℤ), i) = 0 := by simp [YMFlow.Lib.Laplace.th1]
  rw [h, mul_zero, zero_smul, expSU_zero']

/-- `t` near `0`: small plaquettes and `q_i(U^{(t/b²)}) = 1` at the links from `0`. -/
structure GoodT (t : ℝ) : Prop where
  small : ∀ v p, absSU (hol (translate v (Ub K X t)) p) < K.δ₀
  q1 : ∀ i, K.q i (Ub K X t) = 1

theorem eventually_goodT (hX : ‖X‖ = 1) : ∀ᶠ t in 𝓝 (0 : ℝ), GoodT K X t := by
  filter_upwards [eventually_small K X, eventually_all.2 fun i => eventually_hq K X hX ((0 : Pt ℤ), i)] with t h1 h2
  refine ⟨h1, fun i => ?_⟩
  have h := h2 i
  have h0 : coarseZ K.b (0 : Pt ℤ) = 0 := by funext k; simp [coarseZ]
  rw [h0, translate_zero', Ub_eq_one] at h
  exact h

theorem dqE_iota {t : ℝ} (ht : GoodT K X t) (i : Dir) (e : Link ℤ) :
    dqE K (Ub K X t) i (iotaB K.b i e) = dqE K (Ub K X t) i e *
      Ex (fineX K.b X) (-(t * ((coarseZ K.b (unit i) : Pt ℤ) 0 : ℝ) * (e.1 1 : ℝ)) -
        t * YMFlow.Lib.Laplace.th1 (iotaB K.b i e)) := by
  have h0 := ht.small 0
  rw [translate_zero'] at h0
  set Y := fineX K.b X
  set a : ℝ := t * ((coarseZ K.b (unit i) : Pt ℤ) 0 : ℝ) with ha
  have hB : YMFlow.Lib.Torus.invB K.b i (Ub K X t) = gaugeAct (fun x : Pt ℤ => expSU ((a * (x 1 : ℝ) + 0) • Y)) (Ub K X t) := by
    rw [YMFlow.Lib.Torus.invB_magField, ← gaugeAct_magField Y t a 0]
    rfl
  have hι : ∀ p, absSU (hol (YMFlow.Lib.Torus.invB K.b i (Ub K X t)) p) < K.δ₀ := fun p => by
    rw [hB, YMFlow.Lib.Haar.absSU_hol_gauge]; exact h0 p
  have h1 := dqE_gauge K (Ub K X t) h0 Y (fun x => a * (x 1 : ℝ) + 0) i e
  rw [← hB] at h1
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, Ex_zero, Matrix.one_mul] at h1
  rw [sub_eq_add_neg, Ex_add, ← Matrix.mul_assoc, ← h1]
  ext α β
  rw [dqE_mul, ← adSU_expSU_eq]
  show inner ℝ _ (dq K _ i (atLink (iotaB K.b i e) _)) = _
  have e5 : Ub K X t (iotaB K.b i e) = expSU ((t * YMFlow.Lib.Laplace.th1 (iotaB K.b i e)) • Y) :=
    YMFlow.Lib.Misc.magField_th1 _ _ _
  rw [← dq_inv K (Ub K X t) h0 i hι (ht.q1 i) e, e5, expSU_inv]

/-! ## The frame form -/

theorem Ex_fineX (r : ℝ) : Ex (fineX K.b X) r = Ex X (YMFlow.Lib.Gaussian.cb K.b * r) := by
  unfold Ex fineX
  rw [adMat_smul, smul_smul, mul_comm]

/-- The exponent of `Q'` in transport frames. -/
def aQ (b : ℕ) (f e : Link ℤ) : ℝ :=
  YMFlow.Lib.Misc.kU ((b : ℝ)⁻¹ • midpt e) (midpt f) + YMFlow.Lib.Misc.kU (midpt f) (ptR f.1) +
    ((b : ℝ)⁻¹) ^ 2 * (YMFlow.Lib.Misc.kU (ptR e.1) (midpt e) +
      (b : ℝ) * (f.1 0 : ℝ) * ((e.1 1 : ℝ) - b * (f.1 1 : ℝ)))

/-- The displacement of the fine link from the start of the coarse link. -/
def relL (b : ℕ) (f e : Link ℤ) : Link ℤ := (e.1 - coarseZ b f.1, e.2)

theorem qMat_eq {t : ℝ} (ht : GoodT K X t) (f e : Link ℤ)
    (hq : K.q f.2 (translate (coarseZ K.b f.1) (Ub K X t)) = magField X t f)
    (hD : DifferentiableAt ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)) :
    qMat K X f e t = Upsilon X t (midpt f) (ptR f.1) *
      (dqE K (translate (coarseZ K.b f.1) (Ub K X t)) f.2 (relL K.b f e) *
        Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) := by
  ext α β
  rw [mul_dqE]
  set Z := matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (lieBasis N β)
  have h1 := hasDerivAt_qLine K X f e t (lieBasis N α) (lieBasis N β) hD
  have h2 := hasDerivAt_dq K (translate (coarseZ K.b f.1) (Ub K X t)) (fun p => (ht.small _ p).le) f.2
    (atLink (relL K.b f e) Z)
  set L : Lie N →L[ℝ] ℝ := (innerSL ℝ (lieBasis N α)).comp (matActLin (Upsilon X t (midpt f) (ptR f.1)))
  have h3 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  refine h1.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  have e1 : YMFlow.Lib.Misc.tl (coarseZ K.b f.1) (relL K.b f e) = e :=
    Prod.ext (sub_add_cancel e.1 _) rfl
  have e2 : translate (coarseZ K.b f.1) (atLink e Z) = atLink (relL K.b f e) Z := by
    conv_lhs => rw [← e1]
    exact translate_atLink _ _ _
  have e3 : coarseQ K (transField (fineX K.b X) t (0 + s • atLink e (lieBasis N β))) f =
      K.q f.2 (expMul (s • atLink (relL K.b f e) Z) (translate (coarseZ K.b f.1) (Ub K X t))) := by
    rw [transField_single, ← e2]
    rfl
  show inner ℝ _ (matAct _ (logSU (coarseQ K _ f * (magField X t f)⁻¹))) =
    inner ℝ _ (matAct _ (logSU (K.q f.2 (expMul _ _) * (K.q f.2 _)⁻¹)))
  rw [e3, hq]

/-- **`Q'` in transport frames** for `t` near `0`. -/
theorem frame_Q (hX : ‖X‖ = 1) (f e : Link ℤ) : ∀ᶠ t in 𝓝 (0 : ℝ),
    Upsilon X t ((fineLinkSites K.b).pos e) (midpt f) * qMat K X f e t =
      dqE K (Ub K X t) f.2 (relL K.b f e) * Ex X (aQ K.b f e * t) := by
  have hb : (K.b : ℝ) ≠ 0 := by have := K.three_le_b; positivity
  filter_upwards [eventually_goodT K X hX, eventually_hq K X hX f, eventually_differentiableAt_Lq K X f] with t h1 h2 h3
  have hEx : ∀ r, Ex X r = Ex (fineX K.b X) ((K.b : ℝ) ^ 2 * r) := fun r => by
    rw [Ex_fineX]; congr 1; unfold YMFlow.Lib.Gaussian.cb; field_simp
  rw [qMat_eq K X h1 f e h2 h3, dqE_translate K X h1.small, Upsilon_eq_Ex, Upsilon_eq_Ex, Upsilon_eq_Ex, hEx, hEx, hEx,
    Matrix.mul_assoc, ← Ex_add, ← Matrix.mul_assoc, ← Ex_add, ← Matrix.mul_assoc, dqE_comm K X h1.small,
    Matrix.mul_assoc, ← Ex_add]
  congr 2
  unfold aQ YMFlow.Lib.Misc.kU
  simp only [relL, coarseZ, Pi.sub_apply, fineLinkSites, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

end Bg

/-! ## The coefficients in transport frames -/

theorem tcM_mul_at {F G : ℝ → LieEnd N} (hF : ∀ α β, ContDiffAt ℝ 2 (fun t => F t α β) 0)
    (hG : ∀ α β, ContDiffAt ℝ 2 (fun t => G t α β) 0) {n : ℕ} (hn : n ≤ 2) :
    tcM n (fun t => F t * G t) = ∑ a ∈ Finset.range (n + 1), tcM a F * tcM (n - a) G := by
  have h := tcM_mul_sum_at (Finset.univ : Finset Unit) (fun t _ => F t) (fun t _ => G t) (fun _ => hF) (fun _ => hG) hn
  simpa using h

theorem tcM_mul_const_at {G : ℝ → LieEnd N} (hG : ∀ α β, ContDiffAt ℝ 2 (fun t => G t α β) 0) (A : LieEnd N) {n : ℕ}
    (hn : n ≤ 2) : A * tcM n G = tcM n (fun t => A * G t) ∧ tcM n G * A = tcM n (fun t => G t * A) := by
  have hA : ∀ α β, ContDiffAt ℝ 2 (fun _ : ℝ => A α β) 0 := fun _ _ => contDiffAt_const
  have hc : ∀ a, tcM a (fun _ => A) = if a = 0 then A else 0 := fun a => tcM_const A a
  constructor
  · rw [tcM_mul_at hA hG hn, Finset.sum_eq_single 0 (fun a _ ha => by rw [hc, if_neg ha, Matrix.zero_mul])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h), hc, if_pos rfl, Nat.sub_zero]
  · rw [tcM_mul_at hG hA hn, Finset.sum_eq_single n (fun a ha h => by
      rw [hc, if_neg (by have := Finset.mem_range.1 ha; omega), Matrix.mul_zero])
      (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h), Nat.sub_self, hc, if_pos rfl]

theorem commute_of_Ex {X : Lie N} {M : LieEnd N} (h : ∀ r, Ex X r * M = M * Ex X r) : adMat X * M = M * adMat X := by
  refine intw_of_conj X _ fun r => ?_
  have e1 : ∀ r, Ead X r = Ex X r := fun r => adSUMat_expSU_Scaling X r
  rw [e1, h r, Matrix.mul_assoc, Ex_transpose, Ex_mul_neg, Matrix.mul_one]

/-- A kernel whose coefficients in transport frames commute with `ad_X` commutes with `ad_X`. -/
theorem commColourX_of_fc {S S' : Type} {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {F : TKer N S S'}
    (h : ∀ (j : Fin 3) s s', adMat X * fc X dS dS' F j s s' = fc X dS dS' F j s s' * adMat X) : F.CommColourX X := by
  rw [← YMFlow.Lib.Resolvent.ofFrame_frPoly X dS dS' F]
  refine YMFlow.Lib.Torus.commColourX_ofFrame _ _ (YMFlow.Lib.Resolvent.smM_frPoly X dS dS' F) fun t s s' => ?_
  unfold YMFlow.Lib.Resolvent.frPoly
  exact Commute.sum_left _ _ _ fun j _ => Commute.smul_left (h j s s').symm _

/-- The inversion symmetry from the coefficients in transport frames. -/
theorem ci_of_fc {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (hp : ∀ s, dS.pos (dS.inv s) = -dS.pos s) (hp' : ∀ s, dS'.pos (dS'.inv s) = -dS'.pos s)
    (h : ∀ (j : Fin 3) s s', (dS.invSign s * dS'.invSign s') • fc X dS dS' F j (dS.inv s) (dS'.inv s') =
      fc X dS dS' F j s s') : F.CommInversion dS dS' := by
  intro n s s'
  rw [← YMFlow.Lib.Resolvent.ofFrame_frPoly X dS dS' F]
  have key : ∀ t, (dS.invSign s * dS'.invSign s') • YMFlow.Lib.Resolvent.frPoly X dS dS' F t (dS.inv s) (dS'.inv s') =
      YMFlow.Lib.Resolvent.frPoly X dS dS' F t s s' := fun t => by
    unfold YMFlow.Lib.Resolvent.frPoly
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, h]
  ext α β
  show _ * taylorCoeff n _ = taylorCoeff n _
  rw [← taylorCoeff_const_mul]
  congr 1
  funext t
  rw [hp, hp', Upsilon_neg_neg, ← key t, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- The coordinates `0`, `1` of a unit vector. -/
theorem unit_cases (i : Dir) : (i ≠ 1 ∧ (unit i : Pt ℤ) 1 = 0) ∨
    (i = 1 ∧ (unit i : Pt ℤ) 0 = 0 ∧ (unit i : Pt ℤ) 1 = 1) := by
  fin_cases i <;> decide

theorem single_unit (i k : Dir) : (Pi.single i (1 : ℝ) : Dir → ℝ) k = ((unit i : Pt ℤ) k : ℝ) := by
  simp only [unit, Pi.single_apply]
  split_ifs <;> simp

theorem aQ_inv {b : ℕ} (hb : (b : ℝ) ≠ 0) (f e : Link ℤ) (t : ℝ) :
    YMFlow.Lib.Gaussian.cb b * (-(t * ((coarseZ b (unit f.2) : Pt ℤ) 0 : ℝ) * ((relL b f e).1 1 : ℝ)) -
      t * YMFlow.Lib.Laplace.th1 (iotaB b f.2 (relL b f e))) +
        aQ b (-f.1 - unit f.2, f.2) (-e.1 - unit e.2, e.2) * t = aQ b f e * t := by
  unfold aQ YMFlow.Lib.Misc.kU YMFlow.Lib.Gaussian.cb YMFlow.Lib.Laplace.th1
  simp only [midpt, ptR, coarseZ, relL, iotaB, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    single_unit]
  push_cast
  have u0 : (unit (1 : Dir) : Pt ℤ) 0 = 0 := by decide
  have u1 : (unit (1 : Dir) : Pt ℤ) 1 = 1 := by decide
  rcases unit_cases f.2 with ⟨-, h2⟩ | ⟨-, h2, h3⟩ <;> rcases unit_cases e.2 with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩ <;>
    simp only [*, if_true, if_false] <;> push_cast <;> field_simp <;> ring

section Mem
variable (K : Construction N ε) {X : Lie N} (hX : ‖X‖ = 1)
include hX

/-- The value of `Q'` in transport frames. -/
theorem fc_Q (j : Fin 3) (f e : Link ℤ) : fc X linkSites (fineLinkSites K.b) (QprimeKer K X) j f e =
    tcM j (fun t => dqE K (Ub K X t) f.2 (relL K.b f e) * Ex X (aQ K.b f e * t)) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  rw [← YMFlow.Lib.Resolvent.tcM_congr (frame_Q K X hX f e) j]
  have hU : ∀ α β, ContDiffAt ℝ 2 (fun t => Upsilon X t ((fineLinkSites K.b).pos e) (midpt f) α β) 0 := fun α β =>
    (smM_Upsilon X _ _ α β).contDiffAt
  have hq : ∀ α β, ContDiffAt ℝ 2 (fun t => qMat K X f e t α β) 0 := fun α β => contDiffAt_qEntry K X f e _ _ 2
  have hv : ∀ α β, ContDiffAt ℝ 2 (fun t => (QprimeKer K X).eval t f e α β) 0 := fun α β =>
    (smM_eval (QprimeKer K X) f e α β).contDiffAt
  show tcM j (fun t => Upsilon X t ((fineLinkSites K.b).pos e) (midpt f) * (QprimeKer K X).eval t f e) = _
  rw [tcM_mul_at hU hv hj, tcM_mul_at hU hq hj]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have h1 := tcM_eval_Scaling (QprimeKer K X) f e ⟨j - a, by omega⟩
  exact h1.trans (qMat_tcM K X ⟨j - a, by omega⟩ f e)

theorem Q_col : (QprimeKer K X).CommColourX X := by
  refine commColourX_of_fc linkSites (fineLinkSites K.b) fun j f e => ?_
  have hj : (j : ℕ) ≤ 2 := by omega
  have hs : ∀ α β, ContDiffAt ℝ 2 (fun t => (Upsilon X t ((fineLinkSites K.b).pos e) (midpt f) * qMat K X f e t) α β) 0 :=
    fun α β => by
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun γ _ => (smM_Upsilon X _ _ α γ).contDiffAt.mul (contDiffAt_qEntry K X f e _ _ 2)
  rw [fc_Q K hX, ← YMFlow.Lib.Resolvent.tcM_congr (frame_Q K X hX f e) j, (tcM_mul_const_at hs (adMat X) hj).1,
    (tcM_mul_const_at hs (adMat X) hj).2]
  refine YMFlow.Lib.Resolvent.tcM_congr ?_ j
  filter_upwards [frame_Q K X hX f e, eventually_goodT K X hX] with t h1 h2
  rw [h1]
  have hb : (K.b : ℝ) ≠ 0 := by have := K.three_le_b; positivity
  refine commute_of_Ex fun r => ?_
  have hr : Ex X r = Ex (fineX K.b X) ((K.b : ℝ) ^ 2 * r) := by
    rw [Ex_fineX]; congr 1; unfold YMFlow.Lib.Gaussian.cb; field_simp
  rw [← Matrix.mul_assoc, hr, dqE_comm K X h2.small, ← hr, Matrix.mul_assoc, Matrix.mul_assoc, ← Ex_add, ← Ex_add,
    add_comm]

theorem Q_mag : (QprimeKer K X).CommMagnetic X linkSites (fineLinkSites K.b) := by
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  have hb0 : (K.b : ℝ) ≠ 0 := by positivity
  refine YMFlow.Lib.Resolvent.commMagnetic_of_fc (YMFlow.Lib.Resolvent.pos_shift .coarseL hb)
    (YMFlow.Lib.Resolvent.pos_shift .fineL hb) (Q_col K hX) fun j u f e => ?_
  show fc X linkSites (fineLinkSites K.b) _ j (linkSites.shift u f) ((fineLinkSites K.b).shift u e) =
    fc X linkSites (fineLinkSites K.b) _ j f e
  rw [fc_Q K hX, fc_Q K hX]
  have e1 : relL K.b (linkSites.shift u f) ((fineLinkSites K.b).shift u e) = relL K.b f e := by
    refine Prod.ext ?_ rfl
    funext i
    show e.1 i + K.b * u i - K.b * (f.1 i + u i) = e.1 i - K.b * f.1 i
    ring
  have e2 : aQ K.b (linkSites.shift u f) ((fineLinkSites K.b).shift u e) = aQ K.b f e := by
    show aQ K.b (f.1 + u, f.2) (e.1 + coarseZ K.b u, e.2) = _
    unfold aQ YMFlow.Lib.Misc.kU
    simp only [midpt, ptR, coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [e1, e2]
  rfl

theorem gd_Q : YMFlow.Lib.Resolvent.Gd X K.b .coarseL .fineL (QprimeKer K X) := by
  classical
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  have hb0 : (K.b : ℝ) ≠ 0 := by positivity
  set g : Dir → Link ℤ → ℝ := fun i l => enorm4 (midpt ((0 : Pt ℤ), i) - (K.b : ℝ)⁻¹ • midpt l)
  refine ⟨Q_mag K hX, Q_col K hX, expDecay_of_range (κ := .coarseL) (κ' := .fineL)
    (r := ∑ i, ∑ l ∈ XB K, g i l) hb (Q_mag K hX) (Q_col K hX) fun n f e h => ?_⟩
  refine QprimeKer_eq_zero K X n f e fun he => ?_
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
  refine absurd h (not_lt.2 ?_)
  have e1 : linkSites.pos f - (fineLinkSites K.b).pos (l.1 + coarseZ K.b f.1, l.2) =
      midpt ((0 : Pt ℤ), f.2) - (K.b : ℝ)⁻¹ • midpt l := by
    funext i
    show midpt f i - (K.b : ℝ)⁻¹ * midpt (l.1 + coarseZ K.b f.1, l.2) i = midpt ((0 : Pt ℤ), f.2) i - (K.b : ℝ)⁻¹ * midpt l i
    simp only [midpt, ptR, coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    field_simp
    ring
  show enorm4 (linkSites.pos f - (fineLinkSites K.b).pos (l.1 + coarseZ K.b f.1, l.2)) ≤ _
  rw [e1]
  have hg : ∀ i l, 0 ≤ g i l := fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _
  exact (Finset.single_le_sum (f := g f.2) (fun l _ => hg _ l) hl).trans
    (Finset.single_le_sum (f := fun i => ∑ l ∈ XB K, g i l) (fun i _ => Finset.sum_nonneg fun l _ => hg i l)
      (Finset.mem_univ f.2))

theorem Q_inv : (QprimeKer K X).CommInversion linkSites (fineLinkSites K.b) := by
  have hb0 : (K.b : ℝ) ≠ 0 := by have := K.three_le_b; positivity
  have hp : ∀ e, (fineLinkSites K.b).pos ((fineLinkSites K.b).inv e) = -(fineLinkSites K.b).pos e := fun e => by
    show (K.b : ℝ)⁻¹ • linkSites.pos (linkSites.inv e) = -((K.b : ℝ)⁻¹ • linkSites.pos e)
    rw [YMFlow.Lib.Misc.pos_inv_link, smul_neg]
  refine ci_of_fc (X := X) YMFlow.Lib.Misc.pos_inv_link hp fun j f e => ?_
  have hs : linkSites.invSign f * (fineLinkSites K.b).invSign e = 1 := by
    show (-1 : ℝ) * -1 = 1
    norm_num
  rw [hs, one_smul, fc_Q K hX, fc_Q K hX]
  refine YMFlow.Lib.Resolvent.tcM_congr ?_ j
  filter_upwards [eventually_goodT K X hX] with t ht
  have e1 : relL K.b (linkSites.inv f) ((fineLinkSites K.b).inv e) = iotaB K.b f.2 (relL K.b f e) := by
    refine Prod.ext ?_ rfl
    funext i
    show -e.1 i - (unit e.2 : Pt ℤ) i - K.b * (-f.1 i - (unit f.2 : Pt ℤ) i) =
      -(e.1 i - K.b * f.1 i) + K.b * (unit f.2 : Pt ℤ) i - (unit e.2 : Pt ℤ) i
    ring
  rw [e1]
  show dqE K (Ub K X t) f.2 _ * _ = _
  rw [dqE_iota K X ht, Ex_fineX, Matrix.mul_assoc, ← Ex_add]
  congr 2
  show _ + aQ K.b (-f.1 - unit f.2, f.2) (-e.1 - unit e.2, e.2) * t = aQ K.b f e * t
  exact aQ_inv hb0 f e t

end Mem

end YMFlow.M3.Proofs.Joint
