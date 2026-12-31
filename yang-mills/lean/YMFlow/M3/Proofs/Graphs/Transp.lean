module

public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.M3.Proofs.Graphs.Rot
public import YMFlow.M3.Proofs.Graphs.Vert

/-!
# x.graphs, stage 6e: the local vertices at `Ũ^{(t)}` in the transport coordinates

`Ũ^{(t)}` is the transform of `U^{(t/b²)}` by a gauge transformation which is one on `bℤ⁴`, so `exp(A)Ũ^{(t)}` is the transform of the field
with the transport coordinates `M_t(e)A_e`, `M_t(e) = exp(t c_e ad_X)` (`expMul_tilde`). The vertices of `Φ`, of `W_{∞,1}` and of
`-log 𝔥` are the vertices of the fine lattice with the matrix `Rt` at every slot (`tr_phi`, `tr_w1`, `tr_logh`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI extK tTerm trA phB)
open YMFlow.Lib.SUChart (Ex matActLin)
open scoped Classical Topology

variable {N : ℕ} {ε c c₁ c₂ : ℝ} {Cj Cj₁ Cj₂ : ℕ → ℝ}

theorem map_dL_ofFn' {S : Type} {m : ℕ} (cfg : Fin m → S × LieIdx N) :
    (List.ofFn cfg).map dL = List.ofFn fun r => ((cfg r).1, lieBasis N (cfg r).2) := by
  rw [List.map_ofFn]; rfl

/-! ## The rotation of the colours at a link -/

/-- The exponent of the rotation at the link `e`. -/
def cLk (b : ℕ) (e : Link ℤ) : ℝ :=
  ((1 / 2 : ℝ) * (midpt e 0 + ptR e.1 0) * (ptR e.1 1 - midpt e 1) - phB b e.1) / (b : ℝ) ^ 2

/-- The rotation of the colours at the link `e`. -/
def RM (b : ℕ) (X : Lie N) (t : ℝ) (e : Link ℤ) : LieEnd N := Ex X (cLk b e * t)

/-- The gauge transformation of `Ũ^{(t)}`. -/
def gB (b : ℕ) (X : Lie N) (t : ℝ) : Gauge ℤ N := cellTreeGaugeZ b (magField X (t / (b : ℝ) ^ 2))

theorem gB_eq (b : ℕ) (X : Lie N) (t : ℝ) (x : Pt ℤ) : gB b X t x = expSU ((t / (b : ℝ) ^ 2 * phB b x) • X) :=
  YMFlow.Lib.Taylor.cellTreeGaugeZ_magField b X _ x

/-- It is one on `bℤ⁴`. -/
theorem gB_coarse (b : ℕ) (X : Lie N) (t : ℝ) (y : Pt ℤ) : gB b X t (coarseZ b y) = 1 := by
  rw [gB_eq, phB, show coarseZ b y 1 % (b : ℤ) = 0 from Int.mul_emod_right _ _, Int.cast_zero, mul_zero, mul_zero, YMFlow.Lib.SUChart.expSU_smul_zero]

/-- The transport coordinates of a rotated field. -/
theorem trA_RM {b : ℕ} (hb : 0 < b) (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    trA (fineX b X) t (fun e => matActLin (RM b X t e) (A e)) e = adSU (gB b X t e.1)⁻¹ (A e) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [gB_eq, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.adSU_expSU_eq]
  show matAct (Upsilon (fineX b X) t (ptR e.1) (midpt e)) (matAct (RM b X t e) (A e)) = _
  rw [← YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.SUChart.Upsilon_eq_Ex]
  set r : ℝ := (1 / 2 : ℝ) * (ptR e.1 0 + midpt e 0) * (midpt e 1 - ptR e.1 1) * t with hr
  have h1 : Ex (fineX b X) r = Ex X (r / (b : ℝ) ^ 2) := by
    rw [← Ex_fineX hb X (r / (b : ℝ) ^ 2)]; congr 1; field_simp
  rw [h1, RM, ← YMFlow.Lib.SUChart.Ex_add]
  congr 2
  rw [cLk, hr]; field_simp; ring

/-- **`exp(A)Ũ^{(t)}` in the transport coordinates.** -/
theorem expMul_tilde {b : ℕ} (hb : 0 < b) (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) :
    expMul A (magTilde b X t) = gaugeAct (gB b X t) (transField (fineX b X) t fun e => matActLin (RM b X t e) (A e)) := by
  have h : magTilde b X t = gaugeAct (gB b X t) (magField (fineX b X) t) := by rw [magField_fine]; rfl
  rw [h, YMFlow.Lib.SUChart.expMul_gaugeAct, YMFlow.Lib.Taylor.transField_eq]
  exact congrArg _ (congrArg₂ _ (funext fun e => (trA_RM hb X t A e).symm) rfl)

theorem tilde_gauge {b : ℕ} (X : Lie N) (t : ℝ) : magTilde b X t = gaugeAct (gB b X t) (magField (fineX b X) t) := by
  rw [magField_fine]; rfl

/-- The rotation as a matrix of power series in `t`. -/
def Rt (b : ℕ) (X : Lie N) (e : Link ℤ) (β α : LieIdx N) : T3 := tT fun t => RM b X t e β α

theorem cd_RM (b : ℕ) (X : Lie N) (e : Link ℤ) (β α : LieIdx N) : ContDiff ℝ 2 fun t => RM b X t e β α :=
  YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) (cLk b e) β α

theorem Rt_orth (b : ℕ) (X : Lie N) (e : Link ℤ) (a a' : LieIdx N) : ∑ γ, Rt b X e a γ * Rt b X e a' γ = if a = a' then 1 else 0 := by
  have h1 : ∀ t, ∑ γ, RM b X t e a γ * RM b X t e a' γ = if a = a' then 1 else 0 := fun t => by
    have h := congrFun (congrFun (YMFlow.Lib.SUChart.Ex_mul_neg X (cLk b e * t)) a) a'
    rw [← YMFlow.Lib.SUChart.Ex_transpose, Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  unfold Rt
  rw [Finset.sum_congr rfl fun γ _ => (tT_mul (cd_RM b X e a γ).contDiffAt (cd_RM b X e a' γ).contDiffAt).symm,
    ← tT_sum _ _ fun γ => ((cd_RM b X e a γ).mul (cd_RM b X e a' γ)).contDiffAt]
  simp only [h1]
  rw [tT_const]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The Taylor coefficients of a rotated vertex. -/
theorem tT_rot (b : ℕ) (X : Lie N) {d : ℕ} (is : Fin d → FLab N) {f : ℝ → ℝ} {g : (Fin d → LieIdx N) → ℝ → ℝ}
    (hg : ∀ β, ContDiffAt ℝ 2 (g β) 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), f t = ∑ β : Fin d → LieIdx N, (∏ r, RM b X t (is r).1 (β r) (is r).2) * g β t) :
    tT f = ∑ β : Fin d → LieIdx N, (∏ r, Rt b X (is r).1 (β r) (is r).2) * tT (g β) := by
  have hp : ∀ β : Fin d → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, RM b X t (is r).1 (β r) (is r).2 := fun β =>
    contDiff_prod fun r _ => cd_RM b X _ _ _
  rw [tT_congr h, tT_sum _ _ fun β => (hp β).contDiffAt.mul (hg β)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (hp β).contDiffAt (hg β), tT_prod _ fun r => cd_RM b X _ _ _]
  rfl

/-! ## `W_{∞,1}` -/

section W1

variable (K : Construction N ε) (X : Lie N)

theorem smA_tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) : SmA (tTerm W X t p) := fun n _ e α =>
  (YMFlow.Lib.Taylor.SmL_ofFn _ 0 e fun i => lieBasis N (α i)).1 (YMFlow.Lib.Taylor.term_SmL W X t p n _)

theorem term_tilde (W : LocalTerms N c Cj) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    W.a p.2 (translate p.1 (expMul A (magTilde K.b X t))) =
      tTerm W (fineX K.b X) t p fun e => matActLin (RM K.b X t e) (A e) := by
  rw [expMul_tilde (YMFlow.Lib.Misc.K_b_pos K), YMFlow.Lib.Misc.translate_gaugeAct_Remainder, W.gauge]
  rfl

theorem rot_w (W : LocalTerms N c Cj) (t : ℝ) {d : ℕ} [NeZero d] (is : Fin d → FLab N) :
    actionDerivZ W (magTilde K.b X t) (fun r => (is r).1) (fun r => lieBasis N (is r).2) =
      ∑ β : Fin d → LieIdx N, (∏ r, RM K.b X t (is r).1 (β r) (is r).2) * PhL W (fineX K.b X) (List.ofFn fun r => ((is r).1, β r)) t := by
  have h1 : ∀ p, dirDeriv (fun A => W.a p.2 (translate p.1 (expMul A (magTilde K.b X t)))) 0 (fun r => (is r).1)
      (fun r => lieBasis N (is r).2) = ∑ β : Fin d → LieIdx N, (∏ r, RM K.b X t (is r).1 (β r) (is r).2) *
        dD (tTerm W (fineX K.b X) t p) 0 ((List.ofFn fun r => ((is r).1, β r)).map dL) := fun p => by
    rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv, dD_rot (smA_tTerm W _ t p) one_pos (fun A _ => term_tilde K X W t p A)
      (fun r => (is r).1) fun r => (is r).2]
    simp only [map_dL_ofFn]
  have hs : ∀ β : Fin d → LieIdx N, Summable fun p => dD (tTerm W (fineX K.b X) t p) 0 ((List.ofFn fun r => ((is r).1, β r)).map dL) :=
    fun β => YMFlow.Lib.Taylor.summable_dD_tTerm W _ t _ (by
      rw [ne_eq, List.map_eq_nil_iff, List.ofFn_eq_nil_iff]; exact NeZero.ne d)
  unfold actionDerivZ
  rw [tsum_congr h1, Summable.tsum_finsetSum fun β _ => (hs β).mul_left _]
  exact Finset.sum_congr rfl fun β _ => tsum_mul_left

end W1

/-! ## `-log 𝔥` -/

section Haar

variable (K : Construction N ε) (H : HaarChart N) (X : Lie N)

theorem smA_haar {t : ℝ} (ht : |t| < 1) : SmA fun A : Link ℤ → Lie N => ∑' e, hL H (fineX K.b X) e t (A e) :=
  SmA.of_length fun l => ((frg_haar H (fineX K.b X)).dD_total ht l).1

theorem haar_tilde (t : ℝ) (A : Field ℤ (Lie N)) (hA : ∀ e, ‖A e‖ < H.r) :
    negLogHaarZ H A = ∑' e, hL H (fineX K.b X) e t (matActLin (RM K.b X t e) (A e)) := by
  unfold negLogHaarZ
  refine tsum_congr fun e => ?_
  have h := trA_RM (YMFlow.Lib.Misc.K_b_pos K) X t A e
  unfold hL
  refine ((congrArg (logUpsilonNeg H) h).trans (logUps_ad H _ ?_)).symm
  rw [Metric.mem_ball, dist_zero_right]; exact hA e

theorem rot_h {t : ℝ} (ht : |t| < 1) {d : ℕ} [NeZero d] (is : Fin d → FLab N) :
    dirDeriv (negLogHaarZ H) 0 (fun r => (is r).1) (fun r => lieBasis N (is r).2) =
      ∑ β : Fin d → LieIdx N, (∏ r, RM K.b X t (is r).1 (β r) (is r).2) *
        PhG (fun e t (A : Link ℤ → Lie N) => hL H (fineX K.b X) e t (A e)) (List.ofFn fun r => ((is r).1, β r)) t := by
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv, dD_rot (smA_haar K H X ht) H.r_pos (haar_tilde K H X t) (fun r => (is r).1) fun r => (is r).2]
  refine Finset.sum_congr rfl fun β _ => congrArg _ ?_
  rw [← map_dL_ofFn]
  exact ((frg_haar H (fineX K.b X)).dD_total ht _).2 (by rw [ne_eq, List.ofFn_eq_nil_iff]; exact NeZero.ne d)

end Haar

/-! ## `Φ` -/

section Phi

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- `Φ` in the transport coordinates on the fine lattice. -/
def phF (t : ℝ) (A : Field ℤ (Lie N)) : ℝ :=
  PhiDiffZ K W0 (magField X t) (magField (fineX K.b X) t) (transField (fineX K.b X) t A)

theorem phF_joint (t : ℝ) (A : JLink → Lie N) (hA : jCoarse A = 0) : phF K W0 X t (jFine A) =
    W0.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) + ∑' f, cpT0 K X f t A := by
  unfold phF PhiDiffZ cpT0 cpT
  refine congrArg _ (tsum_congr fun f => ?_)
  rw [show jFine (0 : JLink → Lie N) = 0 from rfl, show jCoarse (0 : JLink → Lie N) = 0 from rfl, hA, transField_zero, transField_zero]
  rfl

theorem smA_phF {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {t : ℝ} (ht : |t| < τ) :
    SmA (phF K W0 X t) := fun n m e α => by
  have h1 : SmA fun A : JLink → Lie N => ∑' f, cpT0 K X f t A := SmA.of_length fun l => ((frg_cp K X hτ hfl).dD_total ht l).1
  have h2 : ContDiffAt ℝ n (sliceX (fun A : JLink → Lie N =>
      W0.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A))) 0
        fun i => atI (.inl (e i) : JLink) (lieBasis N (α i))) 0 :=
    (YMFlow.Lib.Taylor.SmL_ofFn _ 0 (fun i => (.inl (e i) : JLink)) fun i => lieBasis N (α i)).1 (SmL_fineDiff _ _ t n _)
  refine (h2.add (h1 n m (fun i => (.inl (e i) : JLink)) α)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have e1 : (0 + ∑ i, y i • atI (e i) (lieBasis N (α i)) : Field ℤ (Lie N)) =
      jFine (0 + ∑ i, y i • atI (.inl (e i) : JLink) (lieBasis N (α i))) := by
    funext k
    simp only [jFine, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, atI_apply, Sum.inl.injEq]
  refine (congrArg (phF K W0 X t) e1).trans (phF_joint K W0 X t _ (funext fun k => ?_))
  simp only [jCoarse, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, atI_apply, reduceCtorEq, if_false, smul_zero,
    Finset.sum_const_zero]

/-- **`Φ` is invariant under the gauge transformation of `Ũ^{(t)}`**, near `A = 0`. -/
theorem phi_tilde {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {δ : ℝ}
    (hδ : ∀ Y : Lie N, ‖Y‖ < δ → absSU (expSU Y) < K.δ₀ / 8) (A : Field ℤ (Lie N)) (hA : ∀ e, ‖A e‖ < δ) :
    PhiDiffZ K W0 (magField X t) (magTilde K.b X t) (expMul A (magTilde K.b X t)) =
      phF K W0 X t fun e => matActLin (RM K.b X t e) (A e) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hd := K.δ₀_pos
  have q : ∀ B : Field ℤ (Lie N), (∀ e, absSU (expSU (trA (fineX K.b X) t B e)) ≤ K.δ₀ / 8) → ∀ f,
      coarseQ K (gaugeAct (gB K.b X t) (transField (fineX K.b X) t B)) f = coarseQ K (transField (fineX K.b X) t B) f := fun B hB f => by
    rw [coarseQ_gauge' K _ _ f fun p => absSU_hol_transField K hfl hB p]
    simp only [gaugeAct, gB_coarse, one_mul, _root_.inv_one, mul_one]
  have q0 := q 0 fun e => by
    rw [show trA (fineX K.b X) t 0 e = 0 from YMFlow.Lib.Misc.matAct_zero _, YMFlow.Lib.SUChart.expSU_zero',
      YMFlow.Lib.SUChart.absSU_one' (YMFlow.Lib.Misc.K_N_pos K)]
    positivity
  have q1 := q (fun e => matActLin (RM K.b X t e) (A e)) fun e => by
    rw [trA_RM hb]
    exact (hδ _ (by rw [YMFlow.Lib.SUChart.norm_adSU]; exact hA e)).le
  rw [transField_zero] at q0
  rw [expMul_tilde hb, tilde_gauge]
  unfold phF PhiDiffZ
  rw [YMFlow.Lib.Torus.diff_gauge]
  refine congrArg _ (tsum_congr fun f => ?_)
  have h0 := q0 f
  have h1 := q1 f
  unfold coarseQ at h0 h1
  rw [h0, h1]

theorem rot_phi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ {d : ℕ} (is : Fin d → FLab N),
    dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t) (expMul A (magTilde K.b X t))) 0 (fun r => (is r).1)
      (fun r => lieBasis N (is r).2) = ∑ β : Fin d → LieIdx N, (∏ r, RM K.b X t (is r).1 (β r) (is r).2) *
        dirDeriv (phF K W0 X t) 0 (fun r => (is r).1) fun r => lieBasis N (β r) := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  obtain ⟨δ, hδ0, hδ⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt (N := N) (YMFlow.Lib.Misc.K_N_pos K) (δ := K.δ₀ / 8)
    (by have := K.δ₀_pos; positivity)
  refine ((frg_cp K X hτ hfl).ev_lt).mono fun t ht => fun {d} is => ?_
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv, dD_rot (smA_phF K W0 X hτ hfl ht) hδ0 (phi_tilde K W0 X (hfl t ht) hδ)
    (fun r => (is r).1) fun r => (is r).2]
  exact Finset.sum_congr rfl fun β _ => by rw [YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]

theorem cd_phF {l : ℕ} (is : Fin (l + 1) → FLab N) :
    ContDiffAt ℝ 2 (fun t => dirDeriv (phF K W0 X t) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2) 0 := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  have hF := frg_cp K X hτ hfl
  have c2 : ContDiffAt ℝ 2 (PhG (cpT0 K X) (List.ofFn fun r => jl (is r))) 0 := by rw [List.ofFn_succ]; exact hF.cd _ _
  refine ((emb_cd W0.toLocalTerms (fineX K.b X) fun r => jl (is r)).add c2).congr_of_eventuallyEq (hF.ev_lt.mono fun t ht => ?_)
  refine Eq.trans ?_ (phi_joint_fl K X W0 hτ hfl ht fun r => jl (is r))
  show dirDeriv (phF K W0 X t) 0 (fun r => (is r).1) (fun r => lieBasis N (is r).2) = _
  rw [labDeriv_eq, map_dL_ofFn', ← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv,
    YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  refine congrArg (fun F : (Fin (l + 1) → ℝ) → ℝ => iteratedFDeriv ℝ (l + 1) F 0 (YMFlow.Lib.Misc.ev _)) (funext fun y => ?_)
  have e1 : (0 + ∑ i, y i • atI (is i).1 (lieBasis N (is i).2) : Field ℤ (Lie N)) =
      jFine (0 + ∑ i, y i • atI (jl (is i)).1 (lieBasis N (jl (is i)).2)) := by
    funext k
    simp only [jFine, jl, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, atI_apply, Sum.inl.injEq]
  have e2 : jCoarse (0 + ∑ i, y i • atI (jl (is i)).1 (lieBasis N (jl (is i)).2)) = 0 := by
    funext k
    simp only [jCoarse, jl, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, atI_apply, reduceCtorEq, if_false,
      smul_zero, Finset.sum_const_zero]
  show phF K W0 X t _ = jointPhiDiff K W0 _ _ (transField _ t (jFine _)) (transField X t (jCoarse _))
  rw [e1, e2, transField_zero]
  exact (joint_fixed K W0 _ _ _).symm

end Phi

/-! ## The vertices -/

section Vertices

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (W1 : LocalAction N c Cj) (W2 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N)
  {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T)

/-- The Taylor coefficients in `t` of a vertex. -/
def aV (κ : VKind) (d : ℕ) (is : Fin d → FLab N) : T3 := tT (vertexAt K W0 W1 W2 H X tg G κ is)

theorem tr_w1 (d : ℕ) [NeZero d] (is : Fin d → FLab N) : aV K W0 W1 W2 H X tg G .w1 d is =
    ∑ β : Fin d → LieIdx N, (∏ r, Rt K.b X (is r).1 (β r) (is r).2) * vW K W1.toLocalTerms X d fun r => ((is r).1, β r) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  refine tT_rot K.b X is (fun β => (contDiff_PhL W1.toLocalTerms (fineX K.b X) l _ 2).contDiffAt) (Eventually.of_forall fun t => ?_)
  rw [← rot_w]
  unfold vertexAt
  rw [dif_neg (NeZero.ne _)]

theorem tr_logh (d : ℕ) [NeZero d] (is : Fin d → FLab N) : aV K W0 W1 W2 H X tg G .logh d is =
    ∑ β : Fin d → LieIdx N, (∏ r, Rt K.b X (is r).1 (β r) (is r).2) * vH K H X d fun r => ((is r).1, β r) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hF := frg_haar H (fineX K.b X)
  refine tT_rot K.b X is (fun β => by rw [List.ofFn_succ]; exact hF.cd _ _) (hF.ev_lt.mono fun t ht => ?_)
  rw [← rot_h K H X ht]
  unfold vertexAt
  rw [dif_neg (NeZero.ne _)]

theorem tr_phi (d : ℕ) [NeZero d] (is : Fin d → FLab N) : aV K W0 W1 W2 H X tg G .phi d is =
    ∑ β : Fin d → LieIdx N, (∏ r, Rt K.b X (is r).1 (β r) (is r).2) * vPhi K W0 X d fun r => ((is r).1, β r) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  refine tT_rot K.b X is (fun β => cd_phF K W0 X fun r => ((is r).1, β r)) ((rot_phi K W0 X).mono fun t ht => ?_)
  refine Eq.trans ?_ (ht is)
  unfold vertexAt
  rw [dif_neg (NeZero.ne _)]

end Vertices

end YMFlow.M3.Proofs.Graphs
