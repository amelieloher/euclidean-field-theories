module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.RL1

/-!
# YMFlow.Lib.Ward.RL2

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Mfd`
- `YMFlow.M3.Proofs.Joint.GapK`
- `YMFlow.M3.Proofs.Joint.Tc`
- `YMFlow.M3.Proofs.Joint.HessFF`
- `YMFlow.M3.Proofs.Joint.GapH`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

theorem QprimeKer_eq_zero (K : Construction N ε) (X : Lie N) (n : Fin 3) (f e : Link ℤ) (he : e ∉ qWin K f) :
    QprimeKer K X n f e = 0 := by
  ext α β
  rw [QprimeKer_eq]
  have h : qEntry K X f e (lieBasis N α) (lieBasis N β) = fun _ => 0 := by
    funext t
    simp only [qEntry, qDir_eq_zero K X f e t _ he, map_zero, YMFlow.Lib.Misc.matAct_zero, inner_zero_right]
  rw [h]
  simp [taylorCoeff]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

/-- The coarse links whose window contains a link of the window of ... : the support of a row of `Q'*Q'`. -/
theorem QQ_zero_eq_zero (K : Construction N ε) (X : Lie N) (e e' : Link ℤ)
    (he' : e' ∉ (finite_qWin K e).toFinset.biUnion (qWin K)) :
    ((QprimeKer K X).adj.mul (QprimeKer K X)) 0 e e' = 0 := by
  rw [mul_zero_apply]
  refine (tsum_congr fun f => ?_).trans tsum_zero
  by_cases hf : e ∈ qWin K f
  · have h2 : e' ∉ qWin K f := fun h => he' (Finset.mem_biUnion.2 ⟨f, by simpa using hf, h⟩)
    rw [QprimeKer_eq_zero K X 0 f e' h2, Matrix.mul_zero]
  · show (QprimeKer K X 0 f e).transpose * _ = 0
    rw [QprimeKer_eq_zero K X 0 f e hf, Matrix.transpose_zero, Matrix.zero_mul]

theorem KfQ0_row {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (e : Link ℤ) : Summable fun e' => mx (KfQ K W0 X 0 e e') := by
  have h1 := summable_mx_Kker_zero W0.toLocalTerms (norm_fineX_le K X hX) e
  have h2 : Summable fun e' => mx (((QprimeKer K X).adj.mul (QprimeKer K X)) 0 e e') :=
    summable_of_ne_finset_zero (s := (finite_qWin K e).toFinset.biUnion (qWin K)) fun e' he' => by
      rw [QQ_zero_eq_zero K X e e' he', mx_zero]
  refine (h1.add h2).of_nonneg_of_le (fun _ => mx_nonneg _) fun e' => ?_
  unfold KfQ
  simp only [Pi.add_apply]
  exact mx_add_le _ _

/-- **`(𝒦_f + Q'*Q')∇χ = 0`** at `t⁰` for a bounded internal `χ` (from `(𝒦_f + Q'*Q')𝒟∘ = 0`). -/
theorem KfQ0_grad {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (hKD : (KfQ K W0 X).mul (fineD K.b X) = 0) (e : Link ℤ) (χ : Pt ℤ → Lie N)
    (hχ : ∀ x, InCoarseZ K.b x → χ x = 0) (M : ℝ) (hM : ∀ x, ‖χ x‖ ≤ M) :
    ∑' e', matAct (KfQ K W0 X 0 e e') (χ e'.tgt - χ e'.1) = 0 := by
  set Kf := KfQ K W0 X 0 e
  set D := fineD K.b X 0
  set g : Link ℤ → Pt ℤ → Lie N := fun e' x => matAct (Kf e' * D e' x) (χ x)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgx : ∀ e' x, x ∉ ({e'.1, e'.tgt} : Finset (Pt ℤ)) → g e' x = 0 := fun e' x hx => by
    simp only [g, D, fineD_zero_eq_zero K.b _ e' x hx, Matrix.mul_zero, zero_matAct]
  have hge : ∀ x e', e' ∉ YMFlow.Lib.Misc.sL x → g e' x = 0 := fun x e' he' => by
    refine hgx e' x fun hx => he' ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact YMFlow.Lib.Misc.mem_Sx_iff.2 (hx.imp Eq.symm Eq.symm)
  have hbd : ∀ e' x, ‖g e' x‖ ≤ mx (Kf e') * mx (1 : LieEnd N) * M *
      (if x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)) then 1 else 0) := fun e' x => by
    split_ifs with hx
    · rw [mul_one]
      refine (norm_matAct_le _ _).trans ?_
      refine mul_le_mul ((mx_mul_le _ _).trans (mul_le_mul_of_nonneg_left (mx_fineD_zero_le _ _ _ _)
        (mx_nonneg _))) (hM x) (norm_nonneg _) (mul_nonneg (mx_nonneg _) (mx_nonneg _))
    · rw [hgx e' x hx, norm_zero, mul_zero]
  have hrow := KfQ0_row K W0 X hX e
  have hsum : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded (g := fun p : Link ℤ × Pt ℤ => mx (Kf p.1) * mx (1 : LieEnd N) * M *
      (if p.2 ∈ ({p.1.1, p.1.tgt} : Finset (Pt ℤ)) then 1 else 0)) ?_ fun p => hbd p.1 p.2
    refine (summable_prod_of_nonneg fun p => ?_).2 ⟨fun e' => ?_, ?_⟩
    · have := mx_nonneg (Kf p.1); have := mx_one_nonneg (N := N)
      positivity
    · exact summable_of_ne_finset_zero (s := ({e'.1, e'.tgt} : Finset (Pt ℤ))) fun x hx => by simp [hx]
    · refine ((hrow.mul_right (mx (1 : LieEnd N) * M * 2))).of_nonneg_of_le (fun e' => ?_) fun e' => ?_
      · exact tsum_nonneg fun x => by
          have := mx_nonneg (Kf e'); have := mx_one_nonneg (N := N)
          positivity
      · rw [tsum_eq_sum (s := ({e'.1, e'.tgt} : Finset (Pt ℤ))) fun x hx => by simp [hx]]
        have hc : (({e'.1, e'.tgt} : Finset (Pt ℤ))).card ≤ 2 := Finset.card_le_two
        have h1 : ∑ x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)), mx (Kf e') * mx (1 : LieEnd N) * M *
            (if x ∈ ({e'.1, e'.tgt} : Finset (Pt ℤ)) then (1 : ℝ) else 0) =
            mx (Kf e') * mx (1 : LieEnd N) * M * (({e'.1, e'.tgt} : Finset (Pt ℤ))).card := by
          rw [Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_one], Finset.sum_const, nsmul_eq_mul]
          ring
        rw [h1]
        have := mx_nonneg (Kf e'); have := mx_one_nonneg (N := N)
        have hc' : ((({e'.1, e'.tgt} : Finset (Pt ℤ))).card : ℝ) ≤ 2 := by exact_mod_cast hc
        nlinarith [mul_nonneg (mul_nonneg (mx_nonneg (Kf e')) (mx_one_nonneg (N := N))) hM0]
  have h1 : ∀ e', Summable (g e') := fun e' => summable_of_ne_finset_zero (hgx e')
  have h2 : ∀ x, Summable fun e' => g e' x := fun x => summable_of_ne_finset_zero (hge x)
  have hL : ∀ e', ∑' x, g e' x = matAct (Kf e') (χ e'.tgt - χ e'.1) := fun e' => by
    rw [← tsum_fineD_zero K.b X e' χ hχ]
    have hm := (YMFlow.Lib.SUChart.matActLin (Kf e')).map_tsum
      (summable_of_ne_finset_zero (s := ({e'.1, e'.tgt} : Finset (Pt ℤ))) fun x hx => by
        rw [fineD_zero_eq_zero K.b X e' x hx, zero_matAct] :
        Summable fun x => matAct (fineD K.b X 0 e' x) (χ x))
    refine (tsum_congr fun x => ?_).trans hm.symm
    simp only [g, D, YMFlow.Lib.SUChart.matAct_mul]
    rfl
  have hR : ∀ x, ∑' e', g e' x = 0 := fun x => by
    rw [tsum_eq_sum (s := YMFlow.Lib.Misc.sL x) fun e' he' => hge x e' he', ← matAct_sum_left]
    have h0 := congrFun (congrFun (congrFun hKD 0) e) x
    rw [mul_zero_apply, tsum_eq_sum (s := YMFlow.Lib.Misc.sL x) fun e' he' => by
      have hD : fineD K.b X 0 e' x = 0 := fineD_zero_eq_zero K.b X e' x fun hx => he' (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact YMFlow.Lib.Misc.mem_Sx_iff.2 (hx.imp Eq.symm Eq.symm))
      rw [hD, Matrix.mul_zero]] at h0
    rw [h0]
    exact zero_matAct _
  calc ∑' e', matAct (Kf e') (χ e'.tgt - χ e'.1) = ∑' e', ∑' x, g e' x := tsum_congr fun e' => (hL e').symm
    _ = ∑' x, ∑' e', g e' x := (hsum.tsum_comm' h1 h2).symm
    _ = 0 := by simp [hR]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ}

theorem tcM_mul_sum_at {S' : Type} (T : Finset S') (Ft Gt : ℝ → S' → LieEnd N)
    (hFs : ∀ s' α β, ContDiffAt ℝ 2 (fun t => Ft t s' α β) 0)
    (hGs : ∀ s' α β, ContDiffAt ℝ 2 (fun t => Gt t s' α β) 0) {n : ℕ} (hn : n ≤ 2) :
    tcM n (fun t => ∑ s' ∈ T, Ft t s' * Gt t s') =
      ∑ a ∈ Finset.range (n + 1), ∑ s' ∈ T, tcM a (fun t => Ft t s') * tcM (n - a) (fun t => Gt t s') := by
  ext α β
  have hc : ∀ s' α γ β, ContDiffAt ℝ n (fun t => Ft t s' α γ * Gt t s' γ β) 0 := fun s' α γ β =>
    ((hFs s' α γ).of_le (by exact_mod_cast hn)).mul ((hGs s' γ β).of_le (by exact_mod_cast hn))
  simp only [tcM, Matrix.sum_apply, Matrix.mul_apply]
  rw [taylorCoeff_sum_Output T _ n fun s' _ => ContDiffAt.sum fun γ _ => hc s' α γ β]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [taylorCoeff_sum_Output Finset.univ _ n fun γ _ => hc s' α γ β, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact YMFlow.Lib.Misc.taylorCoeff_mul ((hFs s' α γ).of_le (by exact_mod_cast hn))
    ((hGs s' γ β).of_le (by exact_mod_cast hn))

/-- **The coefficients of a product**, the entries being `C²` at `0` and the sum finite. -/
theorem mul_eq_tcM_at {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s'' : S'')
    (Ft Gt : ℝ → S' → LieEnd N) (T : Finset S')
    (hF : ∀ (n : Fin 3) s', F n s s' = tcM n (fun t => Ft t s'))
    (hG : ∀ (n : Fin 3) s', G n s' s'' = tcM n (fun t => Gt t s'))
    (hFs : ∀ s' α β, ContDiffAt ℝ 2 (fun t => Ft t s' α β) 0)
    (hGs : ∀ s' α β, ContDiffAt ℝ 2 (fun t => Gt t s' α β) 0)
    (hT : ∀ (b : Fin 3), ∀ s' ∉ T, G b s' s'' = 0) (n : Fin 3) :
    F.mul G n s s'' = tcM n (fun t => ∑ s' ∈ T, Ft t s' * Gt t s') := by
  have hn : (n : ℕ) ≤ 2 := by omega
  have h1 : ∀ a b : Fin 3, ∑' s', F a s s' * G b s' s'' = ∑ s' ∈ T, F a s s' * G b s' s'' :=
    fun a b => tsum_eq_sum (fun s' hs => by rw [hT b s' hs, Matrix.mul_zero])
  rw [tcM_mul_sum_at T Ft Gt hFs hGs hn]
  unfold TKer.mul
  simp only [h1]
  simp only [hF, hG]
  exact sum_fin3_conv n (fun a b => ∑ s' ∈ T, tcM a (fun t => Ft t s') * tcM b (fun t => Gt t s'))

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

/-- **Clause (1), the fine-fine block: `𝒦_joint(e,e') = (𝒦_f + Q'*Q')(e,e')`.** -/
theorem jointKker_ff {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (n : Fin 3) (e e' : Link ℤ) :
    jointKker K W0 X n (.inl e) (.inl e') = KfQ K W0 X n e e' := by
  set T := Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b) with hT
  have hQQ : ((QprimeKer K X).adj.mul (QprimeKer K X)) n e e' =
      tcM n (fun t => ∑ f ∈ T, (qMat K X f e t).transpose * qMat K X f e' t) :=
    mul_eq_tcM_at _ _ e e' (fun t f => (qMat K X f e t).transpose) (fun t f => qMat K X f e' t) T
      (fun m f => by ext α β; simp only [TKer.adj, Matrix.transpose_apply, qMat_tcM]; rfl)
      (fun m f => qMat_tcM K X m f e')
      (fun f α β => contDiffAt_qEntry K X f e _ _ 2)
      (fun f α β => contDiffAt_qEntry K X f e' _ _ 2)
      (fun b f hf => QprimeKer_eq_zero_of_Fbox K X b f e' fun h => hf (Finset.mem_union_right _ h)) n
  ext α β
  have hev : (fun t => labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) ![(.inl e, α), (.inl e', β)]) =ᶠ[𝓝 0]
      fun t => transK W0.toLocalTerms (fineX K.b X) t e e' (lieBasis N α) (lieBasis N β) +
        ∑ f ∈ T, ((qMat K X f e t).transpose * qMat K X f e' t) α β := by
    have hall := (Filter.eventually_all_finset T).2 fun f _ => hterm_rho_qMat K X hX f e e' α β
    filter_upwards [hall] with t ht
    have hρ : ∀ f ∈ T, ContDiffAt ℝ 2 (chart (gρ K (magField X t f) f.2) (XB K)
        (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) 0 := by
      intro f hf
      rw [magField_eq_expMul X t f, YMFlow.Lib.Taylor.magField_eq (fineX K.b X) t, chart_translate _ _ (dep_gρ K _ f.2)]
      have h1 : ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f))
          (t, ((0 : XB K → Lie N), rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X)))) := by
        rw [rB_smul]; exact (ht f hf).1
      show ContDiffAt ℝ 2 (fun w => Rρ K f.2 (magA1 X f)
        (t, (w, rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X))))) 0
      exact ContDiffAt.comp (g := Rρ K f.2 (magA1 X f))
        (f := fun w : XB K → Lie N => (t, (w, rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X))))) 0 h1
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    rw [labDeriv_ff, hess_eq K W0 (magField X t) (magField (fineX K.b X) t) e e' _ _ hρ,
      hterm_sum_eq_transK W0.toLocalTerms]
    congr 1
    exact Finset.sum_congr rfl fun f hf => (ht f hf).2
  have hK1 : ContDiffAt ℝ n (fun t => transK W0.toLocalTerms (fineX K.b X) t e e' (lieBasis N α) (lieBasis N β)) 0 := by
    have h := ((smoothM_Kt W0.toLocalTerms (norm_fineX_le K X hX) e e' α β).contDiffAt (x := 0)).of_le
      (show ((n : ℕ) : WithTop ℕ∞) ≤ 2 by exact_mod_cast (show (n : ℕ) ≤ 2 by omega))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact transK_eq W0.toLocalTerms (norm_fineX_le K X hX) t e e' α β
  have hK2 : ContDiffAt ℝ n (fun t => ∑ f ∈ T, ((qMat K X f e t).transpose * qMat K X f e' t) α β) 0 :=
    ContDiffAt.sum fun f _ => contDiffAt_qMatT_mul K X f e e' α β n
  show taylorCoeff n _ = _
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Torus.taylorCoeff_fun_add hK1 hK2]
  unfold KfQ
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Matrix.add_apply, hQQ]
  simp only [tcM, Matrix.sum_apply]
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- **`𝒦_f + Q'*Q'` at `t⁰` is the Hessian of l.criticalfield (i)** at `V = 1`, `A₀ = 0`. -/
theorem KfQ0_eq_hess {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (p p' : FreeLinkZ K.b N) :
    KfQ K W0 X 0 p.1.1 p'.1.1 p.1.2 p'.1.2 = hessExpZ K W0 1 0 p p' := by
  have h := congrFun (congrFun (jointKker_ff K W0 X hX 0 p.1.1 p'.1.1) p.1.2) p'.1.2
  rw [← h]
  show taylorCoeff ((0 : Fin 3) : ℕ) (fun t => labDeriv _ _) = _
  rw [Fin.val_zero, taylorCoeff_zero_eq]
  simp only [YMFlow.Lib.Laplace.magField_zero, transField_at_zero]
  unfold labDeriv hessExpZ dirDeriv
  refine congrArg (fun F => iteratedFDeriv ℝ _ F 0 _) (funext fun s => ?_)
  have hF : jFine (∑ r, s r • Pi.single (![((Sum.inl p.1.1 : JLink), p.1.2), ((Sum.inl p'.1.1 : JLink), p'.1.2)] r).1
      (lieBasis N (![((Sum.inl p.1.1 : JLink), p.1.2), ((Sum.inl p'.1.1 : JLink), p'.1.2)] r).2) : JLink → Lie N) =
      0 + ∑ i, s i • atLink (![p.1.1, p'.1.1] i) (![lieBasis N p.1.2, lieBasis N p'.1.2] i) := by
    funext f
    simp [jFine, Finset.sum_apply, Fin.sum_univ_two, atLink, Pi.single_apply]
  have hC : jCoarse (∑ r, s r • Pi.single (![((Sum.inl p.1.1 : JLink), p.1.2), ((Sum.inl p'.1.1 : JLink), p'.1.2)] r).1
      (lieBasis N (![((Sum.inl p.1.1 : JLink), p.1.2), ((Sum.inl p'.1.1 : JLink), p'.1.2)] r).2) : JLink → Lie N) = 0 := by
    funext f
    simp [jCoarse, Finset.sum_apply, Fin.sum_univ_two, Pi.single_apply]
  simp only
  rw [hF, hC, expField_zero_Z]
  rfl

end YMFlow.Lib.Ward
