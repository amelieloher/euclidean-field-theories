module

public import YMFlow.M3.Proofs.Joint.Lap
public import YMFlow.M3.Proofs.Joint.Qc
public import YMFlow.M3.Proofs.Joint.Gap
public import YMFlow.M3.Proofs.Joint.Gal6

/-!
# x.joint, clause (4): the gapped inverse `𝒢∘`

With `M = 𝒦_f + Q'*Q'` and `P = 𝒟∘𝒟∘⁺`, the kernel `Y = M + P` is self-adjoint, in the class `YMFlow.Lib.Resolvent.Gd`, and coercive at
`t = 0` by clause (6): `⟨v,Yv⟩ = ⟨Πv,MΠv⟩ + ‖Pv‖² ≥ min(c_g,1)‖v‖²`. Then `𝒢∘ = Y⁻¹ - P`. Every `𝒢∘` is this one, so it
is covariant and commutes with the inversion.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Vectors as kernels with one column -/

/-- A function of finite support as a kernel with one column site (every colour column is `v`). -/
def vecK (s : Finset (Link ℤ × LieIdx N)) (v : Link ℤ × LieIdx N → ℝ) : TKer N (Link ℤ) Unit :=
  by classical exact cst fun e _ => Matrix.of fun α _ => if (e, α) ∈ s then v (e, α) else 0

/-- The same function with values in the Lie algebra. -/
def vecL (s : Finset (Link ℤ × LieIdx N)) (v : Link ℤ × LieIdx N → ℝ) (e : Link ℤ) : Lie N :=
  by classical exact ∑ α, (if (e, α) ∈ s then v (e, α) else 0) • lieBasis N α

variable {s : Finset (Link ℤ × LieIdx N)} {v : Link ℤ × LieIdx N → ℝ}

theorem vecK_zero (e : Link ℤ) (he : e ∉ s.image Prod.fst) (n : Fin 3) : vecK s v n e () = 0 := by
  classical
  unfold vecK cst
  split_ifs
  · ext α β
    exact if_neg fun h => he (Finset.mem_image_of_mem Prod.fst h)
  · rfl

theorem vecL_zero (e : Link ℤ) (he : e ∉ s.image Prod.fst) : vecL s v e = 0 := by
  classical
  exact Finset.sum_eq_zero fun α _ => by
    rw [if_neg fun h => he (Finset.mem_image_of_mem Prod.fst h), zero_smul]

theorem inner_vecL (e : Link ℤ) (α β : LieIdx N) : inner ℝ (lieBasis N α) (vecL s v e) = vecK s v 0 e () α β := by
  classical
  unfold vecL vecK
  rw [cst_zero, Matrix.of_apply, inner_sum, Finset.sum_eq_single α]
  · rw [inner_smul_right, (lieBasis N).inner_eq_one, mul_one]
  · intro γ _ h
    rw [inner_smul_right, (lieBasis N).inner_eq_zero (Ne.symm h), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem finV : ∀ u, {e | ∃ a, vecK s v a e u ≠ 0}.Finite := fun _ =>
  (s.image Prod.fst).finite_toSet.subset fun e ⟨a, ha⟩ => by
    by_contra h
    exact ha (vecK_zero e h a)

/-- The action on a vector in coordinates. -/
theorem inner_apply_vec (F : TKer N (Link ℤ) (Link ℤ)) (e : Link ℤ) (α β : LieIdx N) :
    inner ℝ (lieBasis N α) (F.apply 0 (vecL s v) e) = (F.mul (vecK s v)) 0 e () α β := by
  classical
  rw [mul_zero_apply, tsum_eq_sum (s := s.image Prod.fst) fun e' he' => by rw [vecK_zero e' he', Matrix.mul_zero],
    Matrix.sum_apply]
  unfold TKer.apply
  rw [tsum_eq_sum (s := s.image Prod.fst) fun e' he' => by simp [vecL_zero e' he', matAct], inner_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [YMFlow.Lib.SUChart.inner_basis_matAct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun γ _ => by rw [inner_vecL e' γ β]

/-! ## The forms -/

/-- The inner product of two vectors in coordinates. -/
theorem inner_coords (Y Z : Lie N) : inner ℝ Y Z = ∑ α, inner ℝ (lieBasis N α) Y * inner ℝ (lieBasis N α) Z := by
  rw [← OrthonormalBasis.sum_inner_mul_inner (lieBasis N) Y Z]
  exact Finset.sum_congr rfl fun α _ => by rw [real_inner_comm]

/-- A diagonal entry of `W*Z` at `t = 0` is the sum of the inner products of two fields. -/
theorem form_entry {W Z : TKer N (Link ℤ) Unit} (h : W.adj.MulSummable Z) {f g : Link ℤ → Lie N} {β : LieIdx N}
    (hf : ∀ e α, inner ℝ (lieBasis N α) (f e) = W 0 e () α β) (hg : ∀ e α, inner ℝ (lieBasis N α) (g e) = Z 0 e () α β) :
    (W.adj.mul Z) 0 () () β β = ∑' e, inner ℝ (f e) (g e) := by
  rw [mul_zero_apply, YMFlow.Lib.Misc.mat_tsum_apply_real (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h 0 0 () ())]
  refine tsum_congr fun e => ?_
  rw [inner_coords, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun α _ => by rw [hf, hg]; rfl

/-- The entry of the form of a kernel at a vector of finite support. -/
theorem form_vec (F : TKer N (Link ℤ) (Link ℤ)) (s : Finset (Link ℤ × LieIdx N)) (v : Link ℤ × LieIdx N → ℝ)
    (β : LieIdx N) : ((vecK s v).adj.mul (F.mul (vecK s v))) 0 () () β β =
      ∑ p ∈ s, v p * ∑ q ∈ s, F 0 p.1 q.1 p.2 q.2 * v q := by
  classical
  have h0 : ∀ e α, vecK s v 0 e () α β = if (e, α) ∈ s then v (e, α) else 0 := fun e α => by
    unfold vecK; rw [cst_zero]; rfl
  have h1 : ∀ g : Link ℤ × LieIdx N → ℝ, ∑ e ∈ s.image Prod.fst, ∑ α, (if (e, α) ∈ s then v (e, α) else 0) * g (e, α) =
      ∑ p ∈ s, v p * g p := fun g => by
    rw [← Finset.sum_product']
    symm
    refine (Finset.sum_congr rfl fun p hp => by rw [if_pos hp]).trans (Finset.sum_subset
      (f := fun p : Link ℤ × LieIdx N => (if p ∈ s then v p else 0) * g p)
      (fun p hp => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun p _ hp => ?_)
    rw [if_neg hp, zero_mul]
  have h2 : ∀ p : Link ℤ × LieIdx N, (F.mul (vecK s v)) 0 p.1 () p.2 β = ∑ q ∈ s, F 0 p.1 q.1 p.2 q.2 * v q := fun p => by
    rw [mul_zero_apply, tsum_eq_sum (s := s.image Prod.fst) fun e' he' => by rw [vecK_zero e' he', Matrix.mul_zero],
      Matrix.sum_apply]
    simp only [Matrix.mul_apply, h0]
    refine Eq.trans ?_ ((h1 fun q => F 0 p.1 q.1 p.2 q.2).trans (Finset.sum_congr rfl fun q _ => mul_comm _ _))
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [mul_zero_apply, tsum_eq_sum (s := s.image Prod.fst) fun e' he' => by
    show (vecK s v 0 e' ()).transpose * _ = 0
    rw [vecK_zero e' he', Matrix.transpose_zero, Matrix.zero_mul], Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  refine Eq.trans ?_ (h1 fun p => ∑ q ∈ s, F 0 p.1 q.1 p.2 q.2 * v q)
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ => by
    rw [← h2 (e, α), ← h0 e α]; rfl

/-! ## Coercivity of `𝒦_f + Q'*Q' + P` -/

variable (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}

/-- `Y = 𝒦_f + Q'*Q' + 𝒟∘𝒟∘⁺`. -/
def Yk (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) : TKer N (Link ℤ) (Link ℤ) :=
  KfQ K W0 X + (fineD K.b X).mul (DcircPlus K X S)

theorem gd_KfQ (hX : ‖X‖ = 1) : YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL (KfQ K W0 X) :=
  (Gd.add (hF := (gd_Kf W0.toLocalTerms hX.le (oneLeb K)))) ((Gd.mul (hF := ((Gd.adj (hF := (gd_Q K hX))) (oneLeb K)))) (oneLeb K) (gd_Q K hX))

theorem KfQ_inv (hX : ‖X‖ = 1) : (KfQ K W0 X).CommInversion (fineLinkSites K.b) (fineLinkSites K.b) :=
  Lib.Resolvent.ci_add (Kf_inv W0 hX.le K.b) (ci_mul (b := K.b) (κ := .fineL) (κ₀ := .coarseL) (κ' := .fineL) (Lib.Resolvent.ci_adj (Q_inv K hX))
    (Q_inv K hX))

/-- The gap of clause (6). -/
def GapAt (X : Lie N) (cg : ℝ) : Prop :=
  ∀ So, IsGappedLapInv K X So → ∀ (A : Link ℤ → Lie N) (s : Finset (Link ℤ)), (∀ e ∉ s, A e = 0) →
    let PA := (PiCirc K X So).apply 0 A
    let KA := (KfQ K W0 X).apply 0 PA
    (∀ e, Summable fun e' => ‖matAct (KfQ K W0 X 0 e e') (PA e')‖) ∧
    Summable (fun e => ‖PA e‖ ^ 2) ∧ Summable (fun e => inner ℝ (PA e) (KA e)) ∧
    cg * ∑' e, ‖PA e‖ ^ 2 ≤ ∑' e, inner ℝ (PA e) (KA e)

variable {S : TKer N (Pt ℤ) (Pt ℤ)} (hX : ‖X‖ = 1)
  (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) (hS : IsGappedLapInv K X S)
include hX hKD hS

theorem coer_Y {cg : ℝ} (hg : GapAt K W0 X cg) : Coer (Yk K W0 X S) (min cg 1) := by
  classical
  intro s v
  by_cases hne : Nonempty (LieIdx N)
  swap
  · have : s = ∅ := Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨p.2⟩
    subst this; simp
  obtain ⟨β⟩ := hne
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  set V := vecK s v
  set P := (fineD K.b X).mul (DcircPlus K X S)
  set Pi := PiCirc K X S
  set M := KfQ K W0 X
  have hV : YMFlow.Lib.Resolvent.CD (fineLinkSites K.b) V := YMFlow.Lib.Resolvent.cd_of_fin (fun p => YMFlow.Lib.Resolvent.wS_nonneg _ p) finV
  have hV' : YMFlow.Lib.Resolvent.RD (fineLinkSites K.b) V.adj := YMFlow.Lib.Resolvent.RD.adj hV
  have hP : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) P := YMFlow.Lib.Resolvent.locP hS
  have hPi : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) Pi := locPi hS
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) M := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hPV := YMFlow.Lib.Resolvent.CD.mul hw hw hP hV
  have hW := YMFlow.Lib.Resolvent.CD.mul hw hw hPi hV
  have hMW := YMFlow.Lib.Resolvent.CD.mul hw hw hM hW
  have hWa : (Pi.mul V).adj = V.adj.mul Pi := by rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.Pi_adj hS]
  have hPVa : (P.mul V).adj = V.adj.mul P := by rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.P_adj hS]
  -- the algebra
  have a1 : (Pi.mul V).adj.mul (M.mul (Pi.mul V)) = V.adj.mul (M.mul V) := by
    rw [hWa, YMFlow.Lib.Resolvent.assoc_dlg' hw hw hV' hPi hMW.cg, ← YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hPi.rd hw) hM hW.cg, YMFlow.Lib.Resolvent.Pi_mul_M K W0 hX hKD hS,
      ← YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hM.rd hw) hPi hV.cg, YMFlow.Lib.Resolvent.M_mul_Pi K W0 hX hKD hS]
  have a2 : (P.mul V).adj.mul (P.mul V) = V.adj.mul (P.mul V) := by
    rw [hPVa, YMFlow.Lib.Resolvent.assoc_dlg' hw hw hV' hP hPV.cg, ← YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hP.rd hw) hP hV.cg, P_mul_P hS]
  have a3 : Pi.mul V = V - P.mul V := by
    have : Pi = TKer.one - P := rfl
    rw [this, YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (YMFlow.Lib.Resolvent.nn_dg hw ((loc_one _).rd hw) hV.cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg hw (hP.rd hw) hV.cg).mulSummable,
      YMFlow.Lib.Resolvent.one_mul']
  have a4 : (Pi.mul V).adj.mul (Pi.mul V) = V.adj.mul V - V.adj.mul (P.mul V) := by
    have a5 : P.mul (Pi.mul V) = 0 := by
      rw [a3, YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.nn_dg hw (hP.rd hw) hV.cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg hw (hP.rd hw) hPV.cg).mulSummable,
        ← YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hP.rd hw) hP hV.cg, P_mul_P hS, sub_self]
    have a6 : V.adj.mul (Pi.mul V) = (Pi.mul V).adj.mul (Pi.mul V) := by
      have : (Pi.mul V).adj = V.adj - V.adj.mul P := by
        rw [hWa, show Pi = TKer.one - P from rfl, YMFlow.Lib.Resolvent.mul_sub_of _ _ _
          (YMFlow.Lib.Resolvent.nn_dg hw hV' ((loc_one _).cd hw).cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg hw hV' (hP.cd hw).cg).mulSummable, YMFlow.Lib.Resolvent.mul_one']
      rw [this, YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (YMFlow.Lib.Resolvent.nn_dg hw hV' hW.cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg hw (hV'.mul hw hw hP) hW.cg).mulSummable,
        YMFlow.Lib.Resolvent.assoc_dlg' hw hw hV' hP hW.cg, a5, YMFlow.Lib.Resolvent.mul_zero', sub_zero]
    rw [← a6, a3, YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.nn_dg hw hV' hV.cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg hw hV' hPV.cg).mulSummable]
  -- the sums
  have hA : ∀ e ∉ s.image Prod.fst, vecL s v e = 0 := fun e he => vecL_zero e he
  obtain ⟨g1, -, -, g4⟩ := hg S hS (vecL s v) (s.image Prod.fst) hA
  have hf : ∀ e α, inner ℝ (lieBasis N α) (Pi.apply 0 (vecL s v) e) = (Pi.mul V) 0 e () α β := fun e α =>
    inner_apply_vec Pi e α β
  have hK : ∀ e α, inner ℝ (lieBasis N α) (M.apply 0 (Pi.apply 0 (vecL s v)) e) =
      (M.mul (Pi.mul V)) 0 e () α β := fun e α => by
    unfold TKer.apply at g1 ⊢
    rw [← innerSL_apply_apply ℝ, (innerSL ℝ (lieBasis N α)).map_tsum (g1 e).of_norm, mul_zero_apply,
      YMFlow.Lib.Misc.mat_tsum_apply_real (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable (YMFlow.Lib.Resolvent.nn_dg hw (hM.rd hw) hW.cg).mulSummable 0 0 e ())]
    refine tsum_congr fun e' => ?_
    rw [innerSL_apply_apply, YMFlow.Lib.SUChart.inner_basis_matAct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun γ _ => by rw [← hf e' γ]; rfl
  have q1 := form_entry (YMFlow.Lib.Resolvent.nn_dg hw (YMFlow.Lib.Resolvent.RD.adj hW) hMW.cg).mulSummable hf hK
  have q2 := form_entry (YMFlow.Lib.Resolvent.nn_dg hw (YMFlow.Lib.Resolvent.RD.adj hW) hW.cg).mulSummable hf hf
  have q3 := form_entry (YMFlow.Lib.Resolvent.nn_dg hw (YMFlow.Lib.Resolvent.RD.adj hPV) hPV.cg).mulSummable (fun e α => inner_apply_vec P e α β)
    fun e α => inner_apply_vec P e α β
  rw [a1, form_vec] at q1
  rw [a2, form_vec] at q3
  have q4 : (V.adj.mul V) 0 () () β β = ∑ p ∈ s, v p ^ 2 := by
    have q4' := form_vec TKer.one s v β
    rw [YMFlow.Lib.Resolvent.one_mul'] at q4'
    refine q4'.trans ?_
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p (fun q _ h => ?_) fun h => absurd hp h]
    · simp [TKer.one, sq]
    · by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2).symm
        simp [TKer.one, h1, h2]
      · simp [TKer.one, h1]
  have q5 : (∑ p ∈ s, v p ^ 2) - ∑ p ∈ s, v p * ∑ q ∈ s, P 0 p.1 q.1 p.2 q.2 * v q =
      ∑' e, ‖Pi.apply 0 (vecL s v) e‖ ^ 2 := by
    rw [← q4, ← form_vec P s v β]
    have := congrFun (congrFun (congrFun (congrFun (congrFun a4 0) ()) ()) β) β
    refine (Eq.trans ?_ this.symm).trans (q2.trans (tsum_congr fun e => real_inner_self_eq_norm_sq _))
    rfl
  have q6 : 0 ≤ ∑ p ∈ s, v p * ∑ q ∈ s, P 0 p.1 q.1 p.2 q.2 * v q := by
    rw [q3]; exact tsum_nonneg fun e => real_inner_self_nonneg
  have q7 : 0 ≤ ∑' e, ‖Pi.apply 0 (vecL s v) e‖ ^ 2 := tsum_nonneg fun e => sq_nonneg _
  have q8 : ∑ p ∈ s, v p * ∑ q ∈ s, Yk K W0 X S 0 p.1 q.1 p.2 q.2 * v q =
      ∑ p ∈ s, v p * ∑ q ∈ s, M 0 p.1 q.1 p.2 q.2 * v q + ∑ p ∈ s, v p * ∑ q ∈ s, P 0 p.1 q.1 p.2 q.2 * v q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => add_mul _ _ _)
  have q9 := g4
  rw [← q1, ← q5] at q9
  rw [q8]
  rw [← q5] at q7
  have h1 := mul_le_mul_of_nonneg_right (min_le_left cg 1) q7
  have h2 := mul_le_mul_of_nonneg_right (min_le_right cg 1) q6
  linarith

/-! ## Clause (4) -/

omit hX hKD hS in
/-- The algebra of `𝒢∘ = Z - P`, `Z = (M + P)⁻¹`, `P² = P`, `MP = 0`. -/
theorem Go_alg {b : ℕ} (hb : 1 ≤ b) {κ : JSpace} [DecidableEq κ.Ty] {M P Z : TKer N κ.Ty κ.Ty} (hM : YMFlow.Lib.Resolvent.Gd X b κ κ M)
    (hP : YMFlow.Lib.Resolvent.Gd X b κ κ P) (hZ : YMFlow.Lib.Resolvent.Gd X b κ κ Z) (hMa : M.adj = M) (hPa : P.adj = P) (hZa : Z.adj = Z) (hPP : P.mul P = P)
    (hMP : M.mul P = 0) (hZY : Z.mul (M + P) = TKer.one) :
    (TKer.one - P).mul (Z - P) = Z - P ∧ (Z - P).mul (TKer.one - P) = Z - P ∧ (Z - P).mul M = TKer.one - P := by
  have h1 := gd_one (N := N) (X := X) hb κ
  have hY := (Gd.add (hF := hM)) hP
  have hGo := (Gd.sub (hF := hZ)) hP
  have hYP : (M + P).mul P = P := by
    rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ ((Gd.nn (hF := hM)) hb hP).mulSummable ((Gd.nn (hF := hP)) hb hP).mulSummable, hMP, hPP, zero_add]
  have hZP : Z.mul P = P := by
    have : Z.mul ((M + P).mul P) = P := by rw [← (Gd.assoc (hF := hZ)) hb hY hP, hZY, YMFlow.Lib.Resolvent.one_mul']
    rwa [hYP] at this
  have hPZ : P.mul Z = P := by
    have := congrArg TKer.adj hZP
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, hPa, hZa] at this
  have hPM : P.mul M = 0 := by
    have := congrArg TKer.adj hMP
    rw [YMFlow.Lib.SUChart.adj_mul_Kernels, hPa, hMa] at this
    exact this.trans (funext fun _ => funext fun _ => funext fun _ => Matrix.transpose_zero)
  have e1 : P.mul (Z - P) = 0 := by
    rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ ((Gd.nn (hF := hP)) hb hZ).mulSummable ((Gd.nn (hF := hP)) hb hP).mulSummable, hPZ, hPP, sub_self]
  have e2 : (Z - P).mul P = 0 := by
    rw [YMFlow.Lib.Resolvent.sub_mul_of _ _ _ ((Gd.nn (hF := hZ)) hb hP).mulSummable ((Gd.nn (hF := hP)) hb hP).mulSummable, hZP, hPP, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [YMFlow.Lib.Resolvent.sub_mul_of _ _ _ ((Gd.nn (hF := h1)) hb hGo).mulSummable ((Gd.nn (hF := hP)) hb hGo).mulSummable, YMFlow.Lib.Resolvent.one_mul', e1, sub_zero]
  · rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ ((Gd.nn (hF := hGo)) hb h1).mulSummable ((Gd.nn (hF := hGo)) hb hP).mulSummable, YMFlow.Lib.Resolvent.mul_one', e2, sub_zero]
  · rw [YMFlow.Lib.Resolvent.sub_mul_of _ _ _ ((Gd.nn (hF := hZ)) hb hM).mulSummable ((Gd.nn (hF := hP)) hb hM).mulSummable, hPM, sub_zero, ← hZY,
      YMFlow.Lib.Resolvent.mul_addF ((Gd.nn (hF := hZ)) hb hM).mulSummable ((Gd.nn (hF := hZ)) hb hP).mulSummable, hZP, add_sub_cancel_right]

omit hX hKD in
theorem gd_P (hCT : YMFlow.CombesThomas.Stmt) : YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL ((fineD K.b X).mul (DcircPlus K X S)) ∧
    ((fineD K.b X).mul (DcircPlus K X S)).CommInversion (fineLinkSites K.b) (fineLinkSites K.b) := by
  have hb := oneLeb K
  obtain ⟨hSg, hSi⟩ := gd_So K hCT hS
  have hD := gd_fineD (X := X) hb
  exact ⟨(Gd.mul (hF := hD)) hb ((Gd.mul (hF := hSg)) hb ((Gd.adj (hF := hD)) hb)), ci_mul (b := K.b) (κ := .fineL) (κ₀ := .fineP) (κ' := .fineL)
    (fineD_inv K.b X) (ci_mul (b := K.b) (κ := .fineP) (κ₀ := .fineP) (κ' := .fineL) hSi (Lib.Resolvent.ci_adj (fineD_inv K.b X)))⟩

/-- The inverse of `Y` gives `𝒢∘`. -/
theorem exists_Go (hCT : YMFlow.CombesThomas.Stmt) {cg : ℝ} (hcg : 0 < cg) (hg : GapAt K W0 X cg) :
    ∃ Go, IsGcirc K W0 X S Go ∧ YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL Go ∧
      Go.CommInversion (fineLinkSites K.b) (fineLinkSites K.b) := by
  have hb := oneLeb K
  obtain ⟨hP, hcP⟩ := gd_P K hS hCT
  have hM := gd_KfQ K W0 hX
  have hPi : YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL (PiCirc K X S) := (Gd.sub (hF := (gd_one (N := N) (X := X) hb .fineL))) hP
  have hY : YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL (Yk K W0 X S) := (Gd.add (hF := hM)) hP
  have hYs : (Yk K W0 X S).adj = Yk K W0 X S := by
    rw [Yk, YMFlow.Lib.Resolvent.adj_add', YMFlow.Lib.Resolvent.M_adj K W0 hX.le, YMFlow.Lib.Resolvent.P_adj hS]
  obtain ⟨Z, hZ, hZa, hYZ, hZY⟩ := gd_inv hCT hb (code_fineL hb) hY hYs (lt_min hcg one_pos)
    (coer_Y K W0 hX hKD hS hg)
  have hGo := (Gd.sub (hF := hZ)) hP
  obtain ⟨e1, e2, e3⟩ := Go_alg (κ := .fineL) hb hM hP hZ (YMFlow.Lib.Resolvent.M_adj K W0 hX.le) (YMFlow.Lib.Resolvent.P_adj hS) hZa (P_mul_P hS)
    (YMFlow.Lib.Resolvent.M_mul_P K W0 hX hKD hS) hZY
  have hGa : (Z - (fineD K.b X).mul (DcircPlus K X S)).adj =
      Z - (fineD K.b X).mul (DcircPlus K X S) := by rw [YMFlow.Lib.SUChart.adj_sub, hZa, YMFlow.Lib.Resolvent.P_adj hS]
  have hKe : Kcirc K W0 X S = KfQ K W0 X := YMFlow.Lib.Resolvent.Kcirc_eq K W0 hX hKD hS
  have hcZ := ci_of_inv hb hY hZ (Lib.Resolvent.ci_add (KfQ_inv K W0 hX) hcP) hYZ hZY
  have e1' : (PiCirc K X S).mul (Z - (fineD K.b X).mul (DcircPlus K X S)) = Z - (fineD K.b X).mul (DcircPlus K X S) := e1
  have e2' : (Z - (fineD K.b X).mul (DcircPlus K X S)).mul (PiCirc K X S) = Z - (fineD K.b X).mul (DcircPlus K X S) := e2
  have e3' : (Z - (fineD K.b X).mul (DcircPlus K X S)).mul (KfQ K W0 X) = PiCirc K X S := e3
  have s1 := ((Gd.nn (hF := hPi)) hb hGo).mulSummable
  have s2 := ((Gd.nn (hF := hGo)) hb hPi).mulSummable
  have s3 := ((Gd.nn (hF := hGo)) hb hM).mulSummable
  have hci := Lib.Resolvent.ci_sub hcZ hcP
  refine ⟨_, ⟨fun n e e' => (congrFun (congrFun (congrFun hGa n) e') e).symm, hGo.dec, s1, s2, ?_, e1', e2', ?_⟩, hGo, hci⟩
  · rw [hKe]; exact s3
  · rw [hKe]; exact e3'

/-- Every `𝒢∘` is covariant and commutes with the inversion. -/
theorem gd_Go (hCT : YMFlow.CombesThomas.Stmt) {cg : ℝ} (hcg : 0 < cg) (hg : GapAt K W0 X cg)
    {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go) :
    YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL Go ∧ Go.CommInversion (fineLinkSites K.b) (fineLinkSites K.b) := by
  obtain ⟨G', h1, h2, h3⟩ := exists_Go K W0 hX hKD hS hCT hcg hg
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (KfQ K W0 X) := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hGl : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) Go := YMFlow.Lib.Resolvent.ll_of_exp hG.2.1
  have hGl' : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) G' := YMFlow.Lib.Resolvent.ll_of_exp h1.2.1
  have e : Go = G' := by
    calc Go = Go.mul (PiCirc K X S) := hG.2.2.2.2.2.2.1.symm
      _ = Go.mul ((KfQ K W0 X).mul G') := by rw [YMFlow.Lib.Resolvent.M_mul_Go K W0 hX hKD hS h1]
      _ = (Go.mul (KfQ K W0 X)).mul G' := (YMFlow.Lib.Resolvent.assoc_dlg' hw hw (hGl.rd hw) hM (hGl'.cd hw).cg).symm
      _ = G' := by rw [YMFlow.Lib.Resolvent.Go_mul_M K W0 hX hKD hS hG, h1.2.2.2.2.2.1]
  rw [e]
  exact ⟨h2, h3⟩

end YMFlow.M3.Proofs.Joint
