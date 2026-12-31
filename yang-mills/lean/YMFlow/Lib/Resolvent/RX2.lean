module

public import YMFlow.Lib.Ward.RL2
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Resolvent.RX1

/-!
# YMFlow.Lib.Resolvent.RX2

Library subject `Resolvent`: declarations used by other proofs (`Joint.Gap7.k_xi`, `Joint.KfQ_mul_fineD`)
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Mfd`
- `YMFlow.M3.Proofs.Joint.HessCC`
- `YMFlow.M3.Proofs.Joint.HessMix`
- `YMFlow.M3.Proofs.Joint.Clause1`
- `YMFlow.M3.Proofs.Joint.Vec`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Joint.Mfd`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QprimeKer_eq_zero finite_qWin qWin)

variable {N : ℕ} {ε : ℝ}

/-! ## Products of kernels with finite rows or columns -/

section Fin

variable {S S' S'' S''' : Type}

theorem mulSummable_of_finL (F : TKer N S S') (G : TKer N S' S'')
    (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) : F.MulSummable G := by
  intro a b s s'' α β
  refine summable_of_ne_finset_zero (s := (hF s).toFinset) fun s' hs' => ?_
  have : F a s s' = 0 := by
    by_contra h
    exact hs' ((hF s).mem_toFinset.2 ⟨a, h⟩)
  simp [this]

theorem mulSummable_of_finR (F : TKer N S S') (G : TKer N S' S'')
    (hG : ∀ s'', {s' | ∃ b, G b s' s'' ≠ 0}.Finite) : F.MulSummable G := by
  intro a b s s'' α β
  refine summable_of_ne_finset_zero (s := (hG s'').toFinset) fun s' hs' => ?_
  have : G b s' s'' = 0 := by
    by_contra h
    exact hs' ((hG s'').mem_toFinset.2 ⟨b, h⟩)
  simp [this]

theorem absTriple_of_fin (A : TKer N S S') (B : TKer N S' S'') (C : TKer N S'' S''')
    (hA : ∀ s, {s' | ∃ a, A a s s' ≠ 0}.Finite) (hC : ∀ s''', {s'' | ∃ c, C c s'' s''' ≠ 0}.Finite) :
    AbsTriple A B C := by
  intro a b c s s'''
  refine summable_of_ne_finset_zero (s := (hA s).toFinset ×ˢ (hC s''').toFinset) fun p hp => ?_
  rw [Finset.mem_product, not_and_or] at hp
  rcases hp with hp | hp
  · have : A a s p.1 = 0 := by
      by_contra h
      exact hp ((hA s).mem_toFinset.2 ⟨a, h⟩)
    simp [this, YMFlow.Lib.Taylor.mx]
  · have : C c p.2 s''' = 0 := by
      by_contra h
      exact hp ((hC s''').mem_toFinset.2 ⟨c, h⟩)
    simp [this, YMFlow.Lib.Taylor.mx]

/-- Distributivity of the product over a sum on the left. -/
theorem add_mul_of (A B : TKer N S S') (C : TKer N S' S'') (hA : A.MulSummable C) (hB : B.MulSummable C) :
    (A + B).mul C = A.mul C + B.mul C := by
  funext n s s''
  unfold TKer.mul
  simp only [Pi.add_apply, Matrix.add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact (summable_mat_of_mulSummable hA a b s s'').tsum_add (summable_mat_of_mulSummable hB a b s s'')
  · simp

theorem mul_zero' (F : TKer N S S') : F.mul (0 : TKer N S' S'') = 0 := by
  funext n s s''
  unfold TKer.mul
  simp

end Fin

theorem finite_QprimeKer_adj_row (K : Construction N ε) (X : Lie N) (e : Link ℤ) :
    {f | ∃ a, (QprimeKer K X).adj a e f ≠ 0}.Finite := by
  refine (finite_qWin K e).subset fun f hf => ?_
  obtain ⟨a, ha⟩ := hf
  by_contra h
  exact ha (by simp [TKer.adj, QprimeKer_eq_zero K X a f e h])

theorem finite_Dker0_col (X : Lie N) (x : Pt ℤ) : {e | ∃ b, Dker0 X b e x ≠ 0}.Finite := by
  refine (YMFlow.Lib.Misc.sL x).finite_toSet.subset fun e he => ?_
  obtain ⟨b, hb⟩ := he
  by_contra h
  exact hb (by rw [Dker0_eq, show (fun t => Dm X t e x) = fun _ => 0 from funext fun t => Dm_eq_zero X t h,
    tcM_zero_fun])

theorem finite_fineD_col (b : ℕ) (X : Lie N) (x : Pt ℤ) : {e | ∃ c, fineD b X c e x ≠ 0}.Finite := by
  refine (finite_Dker0_col (fineX b X) x).subset fun e he => ?_
  obtain ⟨c, hc⟩ := he
  refine ⟨c, fun h => hc ?_⟩
  simp [fineD, h]

/-- **`(𝒦_f + Q'*Q')𝒟∘ = 0`** (B:431), from `𝒦_f𝒟_f = 0` (x.spin at `X/b²`) and `Q'𝒟∘ = 0`. -/
theorem KfQ_mul_fineD {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) :
    (KfQ K W0 X).mul (fineD K.b X) = 0 := by
  unfold KfQ
  rw [add_mul_of _ _ _ (mulSummable_of_finR _ _ (finite_fineD_col K.b X))
      (mulSummable_of_finR _ _ (finite_fineD_col K.b X)),
    Kf_mul_fineD _ _ _ hKD,
    mul_assoc_of _ _ _ (mulSummable_of_finL _ _ (finite_QprimeKer_adj_row K X))
      (mulSummable_of_finR _ _ (finite_fineD_col K.b X))
      (absTriple_of_fin _ _ _ (finite_QprimeKer_adj_row K X) (finite_fineD_col K.b X)),
    Q_mul_fineD K X hX, mul_zero', zero_add]

theorem finite_QprimeKer_adj_col (K : Construction N ε) (X : Lie N) (f : Link ℤ) :
    {e | ∃ b, (QprimeKer K X).adj b e f ≠ 0}.Finite := by
  refine (qWin K f).finite_toSet.subset fun e he => ?_
  obtain ⟨b, hb⟩ := he
  by_contra h
  exact hb (by simp [TKer.adj, QprimeKer_eq_zero K X b f e h])

/-- `Q'*Q'` converges (clause (1)). -/
theorem QadjQ_mulSummable (K : Construction N ε) (X : Lie N) :
    (QprimeKer K X).adj.MulSummable (QprimeKer K X) :=
  mulSummable_of_finL _ _ (finite_QprimeKer_adj_row K X)

theorem mulSummable_Qadj {S : Type} (K : Construction N ε) (X : Lie N) (F : TKer N S (Link ℤ)) :
    F.MulSummable (QprimeKer K X).adj :=
  mulSummable_of_finR _ _ (finite_QprimeKer_adj_col K X)

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.HessCC`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (eventually_hq inner_matAct_Upsilon)
open scoped Topology
open Filter

variable {N : ℕ} {ε : ℝ}

/-- `s ↦ Σ_i s_i w_i`. -/
def cLin (w : Fin 2 → Lie N) : (Fin 2 → ℝ) →L[ℝ] Lie N :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (w i)

theorem cLin_apply (w : Fin 2 → Lie N) (s : Fin 2 → ℝ) : cLin w s = ∑ i, s i • w i := by
  simp [cLin]

theorem cLin_single (w : Fin 2 → Lie N) (j : Fin 2) : cLin w (Pi.single j 1) = w j := by
  rw [cLin_apply, Fin.sum_univ_two]
  fin_cases j <;> simp

theorem field_two_apply (g g' : Link ℤ) (Z Z' : Lie N) (s : Fin 2 → ℝ) (f : Link ℤ) :
    ((0 : Field ℤ (Lie N)) + ∑ i, s i • atLink (![g, g'] i) (![Z, Z'] i)) f =
      cLin (fun i => atLink (![g, g'] i) (![Z, Z'] i) f) s := by
  rw [cLin_apply, zero_add, Finset.sum_apply]
  rfl

theorem contDiff_phiE_cLin (w : Fin 2 → Lie N) : ContDiff ℝ 2 (fun s => phiE (cLin w s)) :=
  contDiff_phiE.comp (cLin w).contDiff

theorem iteratedFDeriv_phiE_cLin (w : Fin 2 → Lie N) :
    iteratedFDeriv ℝ 2 (fun s => phiE (cLin w s)) 0 (fun i => Pi.single i 1) = inner ℝ (w 0) (w 1) := by
  have h1 := iteratedFDeriv_comp_right_at (cLin w) (f := phiE) (n := 2) (x := 0)
    (contDiff_phiE.contDiffAt) le_rfl
  have h2 := congrArg (fun F => F (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℝ))) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at h2
  refine (h2.trans ?_)
  have e : (fun i : Fin 2 => cLin w (Pi.single i 1)) = ![w 0, w 1] := by
    funext i; fin_cases i <;> simp [cLin_single]
  rw [e, iteratedFDeriv_phiE_two]

/-- The joint function at two coarse labels, near `t = 0`. -/
theorem jointFun_cc {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (g g' : Link ℤ) (α β : LieIdx N)
    (hg : K.q g.2 (translate (coarseZ K.b g.1) (magField (fineX K.b X) t)) = magField X t g)
    (hg' : K.q g'.2 (translate (coarseZ K.b g'.1) (magField (fineX K.b X) t)) = magField X t g') :
    (fun s : Fin 2 → ℝ => (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A)))
        (∑ r, s r • Pi.single ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).1
          (lieBasis N ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).2))) =
    fun s => W0.diff (magField (fineX K.b X) t) (magField (fineX K.b X) t) +
      ∑ f ∈ ({g, g'} : Finset (Link ℤ)), phiE (cLin (fun i => atLink (![g, g'] i)
        (![matAct (Upsilon X t (ptR g.1) (midpt g)) (lieBasis N α),
          matAct (Upsilon X t (ptR g'.1) (midpt g')) (lieBasis N β)] i) f) s) := by
  have hN : 2 ≤ N := K.two_le_N
  funext s
  have hF : jFine (∑ r, s r • Pi.single ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).2)) = 0 := by
    funext l
    simp [jFine, Fin.sum_univ_two, Pi.single_apply]
  have hC : jCoarse (∑ r, s r • Pi.single ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inr g, α), (.inr g', β)] : Fin 2 → JLab N) r).2)) =
      (0 : Field ℤ (Lie N)) + ∑ i, s i • atLink (![g, g'] i) (![lieBasis N α, lieBasis N β] i) := by
    funext l
    simp [jCoarse, Fin.sum_univ_two, atLink, Pi.single_apply]
  beta_reduce
  rw [hF, hC, YMFlow.Lib.Ward.transField_two, YMFlow.Lib.Ward.transField_zero]
  unfold jointPhiDiff
  congr 1
  set v := (0 : Field ℤ (Lie N)) + ∑ i, s i • atLink (![g, g'] i)
    (![matAct (Upsilon X t (ptR g.1) (midpt g)) (lieBasis N α),
      matAct (Upsilon X t (ptR g'.1) (midpt g')) (lieBasis N β)] i)
  rw [tsum_eq_sum (s := ({g, g'} : Finset (Link ℤ))) fun f hf => by
    have h1 : f ≠ g := fun h => hf (by simp [h])
    have h2 : f ≠ g' := fun h => hf (by simp [h])
    have hv : v f = 0 := two_off g g' _ _ s f h1 h2
    rw [expMul, hv, YMFlow.Lib.SUChart.expSU_zero', one_mul, sub_self]]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hq : coarseQ K (magField (fineX K.b X) t) f = magField X t f := by
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact hg
    · rw [Finset.mem_singleton.1 hf]; exact hg'
  rw [hq, mul_inv_cancel, YMFlow.Lib.Taylor.rho_one hN, sub_zero, expMul, mul_assoc, mul_inv_cancel, mul_one,
    ← field_two_apply]
  rfl

/-- **Clause (1), the coarse-coarse block: `𝒦_joint(f,f') = 1`.** -/
theorem jointKker_cc {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (n : Fin 3) (g g' : Link ℤ) :
    jointKker K W0 X n (.inr g) (.inr g') = TKer.one n g g' := by
  ext α β
  have hev : (fun t => labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) ![(.inr g, α), (.inr g', β)]) =ᶠ[𝓝 0]
      fun _ => if g = g' ∧ α = β then 1 else 0 := by
    filter_upwards [eventually_hq K X hX g, eventually_hq K X hX g'] with t hg hg'
    unfold labDeriv
    show iteratedFDeriv ℝ 2 _ 0 _ = _
    rw [jointFun_cc K W0 X t g g' α β hg hg',
      fun_iteratedFDeriv_add_apply contDiff_const.contDiffAt
        (ContDiffAt.sum fun f _ => (contDiff_phiE_cLin _).contDiffAt),
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_add,
      iteratedFDeriv_fun_sum_apply fun f _ => (contDiff_phiE_cLin _).contDiffAt,
      sum_apply]
    simp only [iteratedFDeriv_phiE_cLin, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hgg : g = g'
    · subst hgg
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self g), Finset.sum_singleton]
      simp only [atLink, Pi.single_eq_same, inner_matAct_Upsilon, true_and]
      exact (lieBasis N).inner_eq_ite α β
    · rw [Finset.sum_pair hgg]
      simp [atLink, hgg, Ne.symm hgg]
  show taylorCoeff n _ = _
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Misc.tc_const]
  unfold TKer.one
  by_cases hn : n = 0
  · subst hn
    by_cases hgg : g = g' <;> by_cases hab : α = β <;> simp [hgg, hab, Matrix.one_apply]
  · have hn' : (n : ℕ) ≠ 0 := fun h => hn (Fin.ext h)
    simp [hn, hn']

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.HessMix`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (Lq_qPt QSp eventually_hq inner_matAct_left qDir qEntry qPt tendsto_qPt transField_single)
open scoped Topology Matrix.Norms.Frobenius
open Filter

variable {N : ℕ} {ε : ℝ}

/-- `(P, Q) ↦ trN(PQ)`. -/
def trB (N : ℕ) : Mat N →L[ℝ] Mat N →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Mat N) (Mat N) ℝ (trN N)).comp (ContinuousLinearMap.mul ℝ (Mat N))

theorem trB_apply (P Q : Mat N) : trB N P Q = trN N (P * Q) := rfl

theorem trB_val (D Z : Lie N) : trB N (iota N D) (-iota N Z) = -inner ℝ D Z := by
  rw [trB_apply, trN_apply, iota_apply, iota_apply]
  show -((D.mat * -Z.mat).trace.re / N) = -(-(D.mat * Z.mat).trace.re / N)
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

theorem rho_split (a V : SU N) (Z : Lie N) (s : ℝ) :
    rho (expSU (s • Z) * V * a⁻¹) - rho (V * a⁻¹) =
      trB N ((a * V⁻¹ : SU N) : Mat N) (NormedSpace.exp (iota N ((-s) • Z)) - 1) := by
  rw [rho_mul_inv' a (expSU (s • Z) * V), rho_mul_inv' a V, mul_inv_rev, expSU_neg_smul, ← mul_assoc,
    trB_apply, trN_apply]
  unfold rho
  rw [Submonoid.coe_mul, coe_expSU, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
  ring

/-- The joint `Φ` along a fine and a coarse direction. -/
def jointF {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (e g : Link ℤ) (u w : Lie N) (sf sc : ℝ) : ℝ :=
  jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
    (transField (fineX K.b X) t (0 + sf • atLink e u)) (transField X t (0 + sc • atLink g w))

/-- The factor `q_g(U(s_f)) V_g⁻¹`. -/
def aF (K : Construction N ε) (X : Lie N) (t : ℝ) (e g : Link ℤ) (u : Lie N) (sf : ℝ) : Mat N :=
  ((coarseQ K (transField (fineX K.b X) t (0 + sf • atLink e u)) g * (magField X t g)⁻¹ : SU N) : Mat N)

/-- The factor `exp(-s_c Z) - 1`. -/
def cF (X : Lie N) (t : ℝ) (g : Link ℤ) (w : Lie N) (sc : ℝ) : Mat N :=
  NormedSpace.exp (iota N ((-sc) • matAct (Upsilon X t (ptR g.1) (midpt g)) w)) - 1

theorem jointF_split {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (e g : Link ℤ) (u w : Lie N) (sf sc : ℝ) :
    jointF K W0 X t e g u w sf sc = jointF K W0 X t e g u w sf 0 + trB N (aF K X t e g u sf) (cF X t g w sc) := by
  set Z := matAct (Upsilon X t (ptR g.1) (midpt g)) w
  set Y := matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) u
  set U₀ := magField (fineX K.b X) t
  set V₀ := magField X t
  set Uf := transField (fineX K.b X) t (0 + sf • atLink e u)
  set T := insert g (Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b))
  have hUf : Uf = expMul (sf • atLink e Y) U₀ := transField_single _ _ _ _ _
  have hoff : ∀ f ∉ Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b), coarseQ K Uf f = coarseQ K U₀ f := fun f hf => by
    rw [hUf]
    exact q_eq_off K U₀ (sf • atLink e Y) (e := e) (e' := e)
      (fun l hl _ => by simp [atLink, hl]) f hf
  have hsum : ∀ V' : Field ℤ (SU N), (∀ f, f ≠ g → V' f = V₀ f) →
      ∑' f, (rho (V' f * (coarseQ K Uf f)⁻¹) - rho (V₀ f * (coarseQ K U₀ f)⁻¹)) =
        (rho (V' g * (coarseQ K Uf g)⁻¹) - rho (V₀ g * (coarseQ K U₀ g)⁻¹)) +
          ∑ f ∈ T.erase g, (rho (V₀ f * (coarseQ K Uf f)⁻¹) - rho (V₀ f * (coarseQ K U₀ f)⁻¹)) := by
    intro V' hV'
    rw [tsum_eq_sum (s := T) fun f hf => by
      have h1 : f ≠ g := fun h => hf (h ▸ Finset.mem_insert_self _ _)
      have h2 : f ∉ Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b) := fun h => hf (Finset.mem_insert_of_mem h)
      rw [hV' f h1, hoff f h2, sub_self]]
    rw [← Finset.add_sum_erase T _ (Finset.mem_insert_self g _)]
    congr 1
    exact Finset.sum_congr rfl fun f hf => by rw [hV' f (Finset.ne_of_mem_erase hf)]
  have hV0 : transField X t (0 + (0 : ℝ) • atLink g w) = V₀ := by
    rw [zero_smul, add_zero, YMFlow.Lib.Ward.transField_zero]
  have hVs : transField X t (0 + sc • atLink g w) = expMul (sc • atLink g Z) V₀ := transField_single _ _ _ _ _
  unfold jointF jointPhiDiff
  rw [hV0, hVs, hsum _ fun f hf => by simp [expMul, atLink, hf, expSU_zero'],
    hsum _ fun _ _ => rfl]
  have key : rho (expMul (sc • atLink g Z) V₀ g * (coarseQ K Uf g)⁻¹) - rho (V₀ g * (coarseQ K Uf g)⁻¹) =
      trB N (aF K X t e g u sf) (cF X t g w sc) := by
    simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_same]
    exact rho_split _ _ _ _
  linarith

theorem matQ_near (K : Construction N ε) (i : Dir) (A : Lie N) (hq1 : K.q i 1 = 1) :
    (fun x : QSp K => ((K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹ : SU N) : Mat N)) =ᶠ[𝓝 0]
      fun x => NormedSpace.exp (iota N (Lq K i A x)) := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) 1
  have ht : Tendsto (fun x : QSp K => ((K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹ : SU N) : Mat N)) (𝓝 0) (𝓝 1) :=
    (tendsto_Mq K i A hL hLc hq1).congr' ((q_near K i A hL).mono fun x h => h.symm)
  filter_upwards [ht.eventually eventually_expSU_logSU] with x hx
  have h := hx (K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹).2
  rw [Subtype.coe_eta] at h
  rw [Lq, ← coe_expSU, h]

/-- The line `s ↦ (t, s β, w)` through `qPt t` in the direction `qDir`. -/
def xl (K : Construction N ε) (X : Lie N) (g e : Link ℤ) (t : ℝ) (u : Lie N) (s : ℝ) : QSp K :=
  (t, (s • (qDir K X g e t u).2.1, (qPt K X g t).2.2))

theorem xl_zero (K : Construction N ε) (X : Lie N) (g e : Link ℤ) (t : ℝ) (u : Lie N) :
    xl K X g e t u 0 = qPt K X g t := by
  rw [xl, zero_smul]; rfl

theorem contDiff_xl (K : Construction N ε) (X : Lie N) (g e : Link ℤ) (t : ℝ) (u : Lie N) {k : WithTop ℕ∞} :
    ContDiff ℝ k (xl K X g e t u) :=
  contDiff_const.prodMk ((contDiff_id.smul contDiff_const).prodMk contDiff_const)

theorem hasDerivAt_xl (K : Construction N ε) (X : Lie N) (g e : Link ℤ) (t : ℝ) (u : Lie N) (s : ℝ) :
    HasDerivAt (xl K X g e t u) (qDir K X g e t u) s := by
  refine (hasDerivAt_const _ _).prodMk ((?_ : HasDerivAt (fun s : ℝ => s • (qDir K X g e t u).2.1)
    (qDir K X g e t u).2.1 s).prodMk (hasDerivAt_const _ _))
  simpa using (hasDerivAt_id s).smul_const (qDir K X g e t u).2.1

theorem aF_eq (K : Construction N ε) (X : Lie N) (t : ℝ) (e g : Link ℤ) (u : Lie N) (s : ℝ) :
    aF K X t e g u s = ((K.q g.2 (Gq K (xl K X g e t u s).2) *
      (expSU ((xl K X g e t u s).1 • magA1 X g))⁻¹ : SU N) : Mat N) := by
  unfold aF
  rw [transField_single, YMFlow.Lib.Taylor.magField_eq (fineX K.b X), coarseQ, q_translate, magField_eq_expMul, rB_smul,
    rB_smul]
  rfl

theorem aF_deriv (K : Construction N ε) (X : Lie N) (t : ℝ) (e g : Link ℤ) (u : Lie N)
    (hq : K.q g.2 (translate (coarseZ K.b g.1) (magField (fineX K.b X) t)) = magField X t g)
    (hL : ContDiffAt ℝ 2 (Lq K g.2 (magA1 X g)) (qPt K X g t))
    (hM : (fun x : QSp K => ((K.q g.2 (Gq K x.2) * (expSU (x.1 • magA1 X g))⁻¹ : SU N) : Mat N)) =ᶠ[𝓝 (qPt K X g t)]
      fun x => NormedSpace.exp (iota N (Lq K g.2 (magA1 X g) x))) :
    ContDiffAt ℝ 2 (aF K X t e g u) 0 ∧
      deriv (aF K X t e g u) 0 = iota N (fderiv ℝ (Lq K g.2 (magA1 X g)) (qPt K X g t) (qDir K X g e t u)) := by
  set E : ℝ → Mat N := fun s => NormedSpace.exp (iota N (Lq K g.2 (magA1 X g) (xl K X g e t u s))) with hE
  have htd : Tendsto (xl K X g e t u) (𝓝 0) (𝓝 (qPt K X g t)) := by
    have := (contDiff_xl K X g e t u (k := 0)).continuous.tendsto 0
    rwa [xl_zero] at this
  have hev : aF K X t e g u =ᶠ[𝓝 0] E := by
    filter_upwards [htd.eventually hM] with s hs
    rw [aF_eq]; exact hs
  have hL' : ContDiffAt ℝ 2 (Lq K g.2 (magA1 X g)) (xl K X g e t u 0) := by rw [xl_zero]; exact hL
  have hE2 : ContDiffAt ℝ 2 E 0 :=
    contDiff_exp_mat.contDiffAt.comp (0 : ℝ) ((iota N).contDiff.contDiffAt.comp (0 : ℝ)
      (hL'.comp (0 : ℝ) (contDiff_xl K X g e t u).contDiffAt))
  have hL0 : Lq K g.2 (magA1 X g) (qPt K X g t) = 0 := Lq_qPt K X g t hq
  have hD1 : HasFDerivAt (Lq K g.2 (magA1 X g)) (fderiv ℝ (Lq K g.2 (magA1 X g)) (qPt K X g t))
      (xl K X g e t u 0) := by
    rw [xl_zero]; exact (hL.differentiableAt (by norm_num)).hasFDerivAt
  have hD3 := (iota N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_xl K X g e t u 0))
  have hexp : HasFDerivAt (NormedSpace.exp : Mat N → Mat N) (ContinuousLinearMap.id ℝ (Mat N))
      (iota N (Lq K g.2 (magA1 X g) (xl K X g e t u 0))) := by
    rw [xl_zero, hL0, map_zero]; exact hasStrictFDerivAt_exp_mat.hasFDerivAt
  have hD4 := hexp.comp_hasDerivAt (0 : ℝ) hD3
  refine ⟨hE2.congr_of_eventuallyEq hev, ?_⟩
  exact (hD4.congr_of_eventuallyEq hev).deriv

theorem cF_deriv (X : Lie N) (t : ℝ) (g : Link ℤ) (w : Lie N) :
    ContDiffAt ℝ 2 (cF X t g w) 0 ∧
      deriv (cF X t g w) 0 = -iota N (matAct (Upsilon X t (ptR g.1) (midpt g)) w) := by
  set Z := matAct (Upsilon X t (ptR g.1) (midpt g)) w
  have hc : ContDiff ℝ 2 (cF X t g w) :=
    (contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_id.neg.smul contDiff_const))).sub contDiff_const
  refine ⟨hc.contDiffAt, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => (-s) • Z) (-Z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg).smul_const Z
  have h2 := (iota N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hexp : HasFDerivAt (NormedSpace.exp : Mat N → Mat N) (ContinuousLinearMap.id ℝ (Mat N))
      (iota N ((-(0 : ℝ)) • Z)) := by
    rw [neg_zero, zero_smul, map_zero]; exact hasStrictFDerivAt_exp_mat.hasFDerivAt
  have h3 : HasDerivAt (cF X t g w) ((ContinuousLinearMap.id ℝ (Mat N)) ((iota N) (-Z))) 0 :=
    (hexp.comp_hasDerivAt (0 : ℝ) h2).sub_const (1 : Mat N)
  exact h3.deriv.trans (by simp)

theorem chart_of_Rρ (K : Construction N ε) (X : Lie N) (t : ℝ) (f : Link ℤ)
    (h : ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f)) (qPt K X f t)) :
    ContDiffAt ℝ 2 (chart (gρ K (magField X t f) f.2) (XB K)
      (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) 0 := by
  rw [magField_eq_expMul X t f, YMFlow.Lib.Taylor.magField_eq (fineX K.b X) t, chart_translate _ _ (dep_gρ K _ f.2)]
  have h1 : ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f))
      (t, ((0 : XB K → Lie N), rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X)))) := by
    rw [rB_smul]; exact h
  show ContDiffAt ℝ 2 (fun w => Rρ K f.2 (magA1 X f)
    (t, (w, rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X))))) 0
  exact ContDiffAt.comp (g := Rρ K f.2 (magA1 X f))
    (f := fun w : XB K → Lie N => (t, (w, rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X))))) 0 h1
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

theorem contDiffAt_jointF0 {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (t : ℝ) (e g : Link ℤ) (u w : Lie N)
    (hρ : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b), ContDiffAt ℝ 2 (chart (gρ K (magField X t f) f.2) (XB K)
      (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) 0) :
    ContDiffAt ℝ 2 (fun sf => jointF K W0 X t e g u w sf 0) 0 := by
  set Y := matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) u
  have hW := (hess_W W0.toLocalTerms (magField (fineX K.b X) t) e e Y 0).1
  have hR := (hess_rho K (magField X t) (magField (fineX K.b X) t) e e Y 0 hρ).1
  have H := hW.add hR
  have hH := H
  have h0 : (Pi.single (0 : Fin 2) (0 : ℝ) : Fin 2 → ℝ) = 0 := Pi.single_zero 0
  rw [← h0] at hH
  have hl : ContDiffAt ℝ 2 (fun s : ℝ => (Pi.single (0 : Fin 2) s : Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt
  refine (hH.comp (0 : ℝ) hl).congr_of_eventuallyEq (Eventually.of_forall fun sf => ?_)
  have hfield : (0 : Field ℤ (Lie N)) + ∑ i, (Pi.single (0 : Fin 2) sf : Fin 2 → ℝ) i •
      atLink (![e, e] i) (![Y, 0] i) = sf • atLink e Y := by
    simp [atLink]
  simp only [Function.comp_apply]
  unfold jointF jointPhiDiff
  rw [zero_smul, add_zero, YMFlow.Lib.Ward.transField_zero, transField_single, hfield]
  rfl

theorem inner_D_Z (X : Lie N) (t : ℝ) (g : Link ℤ) (D u : Lie N) :
    inner ℝ D (matAct (Upsilon X t (ptR g.1) (midpt g)) u) =
      inner ℝ u (matAct (Upsilon X t (midpt g) (ptR g.1)) D) := by
  rw [real_inner_comm, inner_matAct_left, YMFlow.Lib.Misc.Upsilon_transpose]

/-- The hypotheses near `t = 0` for a fine link `e` and a coarse link `g`. -/
theorem eventually_mix (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (e g : Link ℤ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (K.q g.2 (translate (coarseZ K.b g.1) (magField (fineX K.b X) t)) = magField X t g) ∧
      ContDiffAt ℝ 2 (Lq K g.2 (magA1 X g)) (qPt K X g t) ∧
      ((fun x : QSp K => ((K.q g.2 (Gq K x.2) * (expSU (x.1 • magA1 X g))⁻¹ : SU N) : Mat N)) =ᶠ[𝓝 (qPt K X g t)]
        fun x => NormedSpace.exp (iota N (Lq K g.2 (magA1 X g) x))) ∧
      ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b), ContDiffAt ℝ 2 (chart (gρ K (magField X t f) f.2) (XB K)
        (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) 0 := by
  have hq1 := YMFlow.Lib.Misc.q_one K g.2
  have hL2 := (contDiffAt_Lq K g.2 (magA1 X g) hq1 2).eventually (by simp)
  have hM := (matQ_near K g.2 (magA1 X g) hq1).eventually_nhds
  have hall := (Filter.eventually_all_finset (Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b))).2 fun f _ =>
    (tendsto_qPt K X f).eventually ((contDiffAt_Rρ K f.2 (magA1 X f) 2).eventually (by simp))
  filter_upwards [eventually_hq K X hX g, (tendsto_qPt K X g).eventually hL2, (tendsto_qPt K X g).eventually hM,
    hall] with t h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun f hf => chart_of_Rρ K X t f (h4 f hf)⟩

/-- The value of the mixed derivative near `t = 0`. -/
theorem iteratedFDeriv_jointF {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (t : ℝ) (e g : Link ℤ) (u w : Lie N)
    (h : (K.q g.2 (translate (coarseZ K.b g.1) (magField (fineX K.b X) t)) = magField X t g) ∧
      ContDiffAt ℝ 2 (Lq K g.2 (magA1 X g)) (qPt K X g t) ∧
      ((fun x : QSp K => ((K.q g.2 (Gq K x.2) * (expSU (x.1 • magA1 X g))⁻¹ : SU N) : Mat N)) =ᶠ[𝓝 (qPt K X g t)]
        fun x => NormedSpace.exp (iota N (Lq K g.2 (magA1 X g) x))) ∧
      ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e (K.R₀ * K.b), ContDiffAt ℝ 2 (chart (gρ K (magField X t f) f.2) (XB K)
        (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) 0) :
    iteratedFDeriv ℝ 2 (fun s : Fin 2 → ℝ => jointF K W0 X t e g u w (s 0) (s 1)) 0 (fun i => Pi.single i 1) =
      -qEntry K X g e w u t ∧
    iteratedFDeriv ℝ 2 (fun s : Fin 2 → ℝ => jointF K W0 X t e g u w (s 1) (s 0)) 0 (fun i => Pi.single i 1) =
      -qEntry K X g e w u t := by
  obtain ⟨hq, hL, hM, hρ⟩ := h
  have hP := contDiffAt_jointF0 K W0 X t e g u w hρ
  have ha := aF_deriv K X t e g u hq hL hM
  have hc := cF_deriv X t g w
  have hval : trB N (deriv (aF K X t e g u) 0) (deriv (cF X t g w) 0) = -qEntry K X g e w u t := by
    rw [ha.2, hc.2, trB_val, inner_D_Z]
    rfl
  constructor
  · have e1 : (fun s : Fin 2 → ℝ => jointF K W0 X t e g u w (s 0) (s 1)) =
        (fun s => jointF K W0 X t e g u w (s 0) 0) + fun s => trB N (aF K X t e g u (s 0)) (cF X t g w (s 1)) := by
      funext s; exact jointF_split K W0 X t e g u w _ _
    have H1 := iteratedFDeriv_only0 hP
    have H2 := iteratedFDeriv_sep (trB N) ha.1 hc.1
    have H3 := iteratedFDeriv_add_apply H1.1 H2.1
    rw [e1]
    erw [H3]
    rw [add_apply, H1.2, H2.2, zero_add]
    exact hval
  · have e1 : (fun s : Fin 2 → ℝ => jointF K W0 X t e g u w (s 1) (s 0)) =
        (fun s => jointF K W0 X t e g u w (s 1) 0) +
          fun s => (trB N).flip (cF X t g w (s 0)) (aF K X t e g u (s 1)) := by
      funext s; exact jointF_split K W0 X t e g u w _ _
    have H1 := iteratedFDeriv_only1 hP
    have H2 := iteratedFDeriv_sep (trB N).flip hc.1 ha.1
    have H3 := iteratedFDeriv_add_apply H1.1 H2.1
    rw [e1]
    erw [H3]
    rw [add_apply, H1.2, H2.2, zero_add]
    exact hval

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Clause1`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QprimeKer_eq contDiffAt_qEntry jointKker_ff qEntry)
open scoped Topology
open Filter

variable {N : ℕ} {ε : ℝ}

theorem labFun_fc {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (e g : Link ℤ) (α β : LieIdx N) :
    (fun s : Fin 2 → ℝ => (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A)))
        (∑ r, s r • Pi.single ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).1
          (lieBasis N ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).2))) =
    fun s => jointF K W0 X t e g (lieBasis N α) (lieBasis N β) (s 0) (s 1) := by
  funext s
  have hF : jFine (∑ r, s r • Pi.single ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).2)) = 0 + s 0 • atLink e (lieBasis N α) := by
    funext l
    simp [jFine, Fin.sum_univ_two, atLink, Pi.single_apply]
  have hC : jCoarse (∑ r, s r • Pi.single ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inl e, α), (.inr g, β)] : Fin 2 → JLab N) r).2)) = 0 + s 1 • atLink g (lieBasis N β) := by
    funext l
    simp [jCoarse, Fin.sum_univ_two, atLink, Pi.single_apply]
  beta_reduce
  rw [hF, hC]
  rfl

theorem labFun_cf {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (g e : Link ℤ) (α β : LieIdx N) :
    (fun s : Fin 2 → ℝ => (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A)))
        (∑ r, s r • Pi.single ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).1
          (lieBasis N ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).2))) =
    fun s => jointF K W0 X t e g (lieBasis N β) (lieBasis N α) (s 1) (s 0) := by
  funext s
  have hF : jFine (∑ r, s r • Pi.single ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).2)) = 0 + s 1 • atLink e (lieBasis N β) := by
    funext l
    simp [jFine, Fin.sum_univ_two, atLink, Pi.single_apply]
  have hC : jCoarse (∑ r, s r • Pi.single ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inr g, α), (.inl e, β)] : Fin 2 → JLab N) r).2)) = 0 + s 0 • atLink g (lieBasis N α) := by
    funext l
    simp [jCoarse, Fin.sum_univ_two, atLink, Pi.single_apply]
  beta_reduce
  rw [hF, hC]
  rfl

/-- **The fine-coarse block: `-Q'*`.** -/
theorem jointKker_fc {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (n : Fin 3) (e g : Link ℤ) :
    jointKker K W0 X n (.inl e) (.inr g) = (-(QprimeKer K X).adj) n e g := by
  ext α β
  have hev : (fun t => labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) ![(.inl e, α), (.inr g, β)]) =ᶠ[𝓝 0]
      fun t => (-1) * qEntry K X g e (lieBasis N β) (lieBasis N α) t := by
    filter_upwards [eventually_mix K X hX e g] with t ht
    unfold labDeriv
    show iteratedFDeriv ℝ 2 _ 0 _ = _
    rw [labFun_fc, (iteratedFDeriv_jointF K W0 X t e g _ _ ht).1]
    ring
  show taylorCoeff n _ = _
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Misc.tc_const_mul (-1) (contDiffAt_qEntry K X g e _ _ n)]
  simp [TKer.adj, QprimeKer_eq]

/-- **The coarse-fine block: `-Q'`.** -/
theorem jointKker_cf {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (n : Fin 3) (g e : Link ℤ) :
    jointKker K W0 X n (.inr g) (.inl e) = (-(QprimeKer K X)) n g e := by
  ext α β
  have hev : (fun t => labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) ![(.inr g, α), (.inl e, β)]) =ᶠ[𝓝 0]
      fun t => (-1) * qEntry K X g e (lieBasis N α) (lieBasis N β) t := by
    filter_upwards [eventually_mix K X hX e g] with t ht
    unfold labDeriv
    show iteratedFDeriv ℝ 2 _ 0 _ = _
    rw [labFun_cf, (iteratedFDeriv_jointF K W0 X t e g _ _ ht).2]
    ring
  show taylorCoeff n _ = _
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Misc.tc_const_mul (-1) (contDiffAt_qEntry K X g e _ _ n)]
  simp [QprimeKer_eq]

/-- **Clause (1).** -/
theorem clause1 {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) :
    (QprimeKer K X).adj.MulSummable (QprimeKer K X) ∧
      jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one := by
  refine ⟨QadjQ_mulSummable K X, ?_⟩
  funext n j j'
  rcases j with e | g <;> rcases j' with e' | g'
  · exact jointKker_ff K W0 X hX n e e'
  · exact jointKker_fc K W0 X hX n e g'
  · exact jointKker_cf K W0 X hX n g e'
  · exact jointKker_cc K W0 X hX n g g'

end YMFlow.Lib.Resolvent

end

-- from `YMFlow.M3.Proofs.Joint.Vec`
section

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

section Vectors

variable {β γ : Type} {v : β → ℝ} {z : γ → ℝ}

theorem isWt_unit : IsWt fun _ : Unit => (1 : ℝ) :=
  ⟨fun _ => le_rfl, Summable.of_finite⟩

/-- A decaying row times a matrix of the class `GD` decays. -/
theorem vd_row_mm (hv : IsWt v) (hz : IsWt z) {u : β → T3} (hu : Vd v u) {B : β → γ → T3} (hB : GD v z B) :
    Vd z fun c => ∑' b, u b * B b c := by
  have hA : GD (fun _ : Unit => (1 : ℝ)) v fun _ => u := fun K => by
    obtain ⟨C, hC, h⟩ := hu K
    exact ⟨0, C, hC, fun _ b => by simpa using h b⟩
  have h2 := GD.mm_gd hv hz hA hB
  intro K
  obtain ⟨m, C, hC, h⟩ := h2 K
  exact ⟨C, hC, fun c => by simpa [mm] using h () c⟩

/-- A growing row times a local matrix grows polynomially. -/
theorem vg_row_mm (hv : IsWt v) (hz : IsWt z) {u : β → T3} (hu : Vg v u) {B : β → γ → T3} (hB : LL v z B) :
    Vg z fun c => ∑' b, u b * B b c := by
  have hA : GG (fun _ : Unit => (1 : ℝ)) v fun _ => u := by
    obtain ⟨K, C, hC, h⟩ := hu
    exact ⟨K, C, hC, fun _ b => by simpa using h b⟩
  obtain ⟨K, C, hC, h⟩ := GG.mm_ll isWt_unit hv hz hA hB
  exact ⟨K, C, hC, fun c => by simpa [mm] using h () c⟩

/-- A local matrix times a decaying column decays. -/
theorem vd_col_mm {α : Type} {w : α → ℝ} (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} (hA : LL w v A)
    {u : β → T3} (hu : Vd v u) : Vd w fun a => ∑' b, A a b * u b := by
  have := vd_row_mm hv hw hu hA.2
  simpa only [mul_comm] using this

/-- A local matrix times a growing column grows polynomially. -/
theorem vg_col_mm {α : Type} {w : α → ℝ} (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} (hA : LL w v A)
    {u : β → T3} (hu : Vg v u) : Vg w fun a => ∑' b, A a b * u b := by
  have := vg_row_mm hv hw hu hA.tp
  simpa only [mul_comm, tp] using this

end Vectors

/-! ## Rows and columns of kernels -/

section Kernels

variable {S S' S'' S''' : Type}

/-- The rows decay. -/
def RD (dS' : SiteData S') (F : TKer N S S') : Prop := ∀ p, Vd (wS dS') (tl F.lab p)

/-- The columns decay. -/
def CD (dS : SiteData S) (F : TKer N S S') : Prop := ∀ q, Vd (wS dS) fun r => tl F.lab r q

/-- The columns grow polynomially. -/
def CG (dS : SiteData S) (F : TKer N S S') : Prop := ∀ q, Vg (wS dS) fun r => tl F.lab r q

/-- The kernel is local. -/
def Loc (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') : Prop := LL (wS dS) (wS dS') (tl F.lab)

variable {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''} {dS''' : SiteData S'''}

theorem CD.cg {F : TKer N S S'} (h : CD dS F) : CG dS F := fun q => (h q).vg

theorem Loc.rd (hw : IsWt (wS (N := N) dS)) {F : TKer N S S'} (h : Loc dS dS' F) : RD dS' F := fun p => h.row hw p

theorem Loc.cd (hv : IsWt (wS (N := N) dS')) {F : TKer N S S'} (h : Loc dS dS' F) : CD dS F := fun q =>
  h.col hv q

theorem nn_dg (hv : IsWt (wS (N := N) dS')) {F : TKer N S S'} {G : TKer N S' S''} (hF : RD dS' F)
    (hG : CG dS' G) : NN F G := fun p q => nn_vd_vg hv (hF p) (hG q)

theorem RD.mul (hv : IsWt (wS (N := N) dS')) (hz : IsWt (wS (N := N) dS'')) {F : TKer N S S'}
    {G : TKer N S' S''} (hF : RD dS' F) (hG : Loc dS' dS'' G) : RD dS'' (F.mul G) := fun p => by
  rw [NN.mul_lab (nn_dg hv hF (hG.cd hz).cg)]
  exact vd_row_mm hv hz (hF p) hG.1

theorem CD.mul (hw : IsWt (wS (N := N) dS)) (hv : IsWt (wS (N := N) dS')) {F : TKer N S S'}
    {G : TKer N S' S''} (hF : Loc dS dS' F) (hG : CD dS' G) : CD dS (F.mul G) := fun q => by
  rw [NN.mul_lab (nn_dg hv (hF.rd hw) hG.cg)]
  exact vd_col_mm hw hv hF (hG q)

theorem CG.mul (hw : IsWt (wS (N := N) dS)) (hv : IsWt (wS (N := N) dS')) {F : TKer N S S'}
    {G : TKer N S' S''} (hF : Loc dS dS' F) (hG : CG dS' G) : CG dS (F.mul G) := fun q => by
  rw [NN.mul_lab (nn_dg hv (hF.rd hw) hG)]
  exact vg_col_mm hw hv hF (hG q)

theorem Loc.mul (hw : IsWt (wS (N := N) dS)) (hv : IsWt (wS (N := N) dS')) (hz : IsWt (wS (N := N) dS''))
    {F : TKer N S S'} {G : TKer N S' S''} (hF : Loc dS dS' F) (hG : Loc dS' dS'' G) : Loc dS dS'' (F.mul G) := by
  unfold Loc
  rw [NN.mul_lab (nn_dg hv (hF.rd hw) (hG.cd hz).cg)]
  exact hF.mm_ll hw hv hz hG

/-- **Associativity**: decaying rows on the left, a local middle factor, growing columns on the right. -/
theorem assoc_dlg' (hv : IsWt (wS (N := N) dS')) (hz : IsWt (wS (N := N) dS'')) {F : TKer N S S'}
    {G : TKer N S' S''} {H : TKer N S'' S'''} (hF : RD dS' F) (hG : Loc dS' dS'' G) (hH : CG dS'' H) :
    (F.mul G).mul H = F.mul (G.mul H) :=
  assoc_of (nn_dg hv hF (hG.cd hz).cg) (nn_dg hz (hG.rd hv) hH) (nn_dg hz (hF.mul hv hz hG) hH)
    (nn_dg hv hF (CG.mul hv hz hG hH)) fun p q => trip_dlg hv hz (hF p) hG.1 (hH q)

/-! ## Finite rows and columns -/

theorem rd_of_fin (hw : ∀ p, 0 ≤ wS (N := N) dS' p) {F : TKer N S S'}
    (h : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) : RD dS' F := fun p => by
  refine vd_of_fin (((h p.1).prod (Set.finite_univ (α := LieIdx N))).subset fun q hq => ?_) hw
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hc
  refine hq (T3.ext fun n => ?_)
  rw [tl_lab_apply]
  have : F n p.1 q.1 = 0 := by
    by_contra h'
    exact hc ⟨n, h'⟩
  rw [this]
  rfl

theorem cd_of_fin (hw : ∀ p, 0 ≤ wS (N := N) dS p) {F : TKer N S S'}
    (h : ∀ s', {s | ∃ a, F a s s' ≠ 0}.Finite) : CD dS F := fun q => by
  refine vd_of_fin (((h q.1).prod (Set.finite_univ (α := LieIdx N))).subset fun p hp => ?_) hw
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hc
  refine hp (T3.ext fun n => ?_)
  rw [tl_lab_apply]
  have : F n p.1 q.1 = 0 := by
    by_contra h'
    exact hc ⟨n, h'⟩
  rw [this]
  rfl

/-! ## Adjoints, sums -/

theorem Loc.adj {F : TKer N S S'} (h : Loc dS dS' F) : Loc dS' dS F.adj := by
  unfold Loc; rw [adj_lab]; exact h.tp

theorem RD.adj {F : TKer N S S'} (h : CD dS F) : RD dS F.adj := fun p => by
  rw [adj_lab]; exact h p

theorem tl_sub (F G : TKer N S S') : tl (F - G).lab = fun p q => tl F.lab p q - tl G.lab p q := rfl

theorem tl_add (F G : TKer N S S') : tl (F + G).lab = fun p q => tl F.lab p q + tl G.lab p q := rfl

end Kernels

end YMFlow.Lib.Resolvent

end
