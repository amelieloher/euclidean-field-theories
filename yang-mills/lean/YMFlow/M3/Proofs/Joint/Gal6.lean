module

public import YMFlow.M3.Proofs.Joint.Gal5
public import YMFlow.M3.Statements.Frames

/-!
# x.joint, helper: the algebra of clause (7) for the gapped part of joint data

Everything of clause (7) except the symmetries and the decay in transport frames of `Ξ_f`, `Ξ_c`, `Ĩ₀` and the
identity `Ξ_c*𝒦Ξ_c = 𝒦_c`, which is reduced here to `1 - Q'𝒢∘Q'* = 𝒦_c`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ}

/-- `𝒦_f𝒟_f = 0` at `X/b²`, from x.spin. -/
theorem hKD_of_spin (K : Construction N ε) (hSpin : M3.Spin.Stmt N ε K) (q : ℕ) (hq : 1 ≤ q)
    (Fd : M2.PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) :
    (Kker (Fd.Winf 0).toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0 := by
  obtain ⟨C, hSp⟩ := hSpin q hq Fd
  exact (hSp (fineX K.b X) (YMFlow.Lib.Resolvent.norm_fineX_le_of (YMFlow.Lib.Resolvent.hb0 K) hX.le)).2.2.1

/-- **Clause (7) of x.joint without the symmetries and decay of `Ξ_f`, `Ξ_c`, `Ĩ₀`**, and with
`Ξ_c*𝒦Ξ_c = 1 - Q'𝒢∘Q'*` in place of `Ξ_c*𝒦Ξ_c = 𝒦_c`. -/
theorem clause7_alg {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)
    (J : JointData N) (hJ : J.ValidGap K W0 X) :
    (Dker0 (fineX K.b X)).MulSummable (DcircPlus K X J.So) ∧ J.Go.MulSummable (QprimeKer K X).adj ∧
    (TKer.one - PiCirc K X J.So).MulSummable J.I ∧
    (TKer.one - PiCirc K X J.So).MulSummable (J.Itil K X) ∧ (KfQ K W0 X).MulSummable (J.Itil K X) ∧
    (PiCirc K X J.So).MulSummable ((KfQ K W0 X).mul (J.Itil K X)) ∧
    (Dker0 (fineX K.b X)).MulSummable (IzeroKer K X) ∧ (J.Itil K X).MulSummable (Dker0 X) ∧
    (DcircPlus K X J.So).MulSummable
      ((Dker0 (fineX K.b X)).mul (IzeroKer K X) - (J.Itil K X).mul (Dker0 X)) ∧
    (Dker0 (fineX K.b X)).MulSummable (Itilde0 K X J.So J.Go J.I) ∧
    (jointKker K W0 X).MulSummable (XiC (J.Itil K X)) ∧
    (XiC (J.Itil K X)).adj.MulSummable ((jointKker K W0 X).mul (XiC (J.Itil K X))) ∧
    (jointKker K W0 X).MulSummable (TKer.jcol (PiCirc K X J.So) 0) ∧
    (XiC (J.Itil K X)).adj.MulSummable ((jointKker K W0 X).mul (TKer.jcol (PiCirc K X J.So) 0)) ∧
    (TKer.one - PiCirc K X J.So).mul (J.Itil K X) = (TKer.one - PiCirc K X J.So).mul J.I ∧
    (PiCirc K X J.So).mul ((KfQ K W0 X).mul (J.Itil K X)) = (QprimeKer K X).adj ∧
    (∀ E : TKer N (Pt ℤ) (Pt ℤ), E.ExpDecay X (finePtSites K.b) ptSites →
      (∀ n x y, InCoarseZ K.b x → E n x y = 0) →
      Itilde0Of K X (IzeroKer K X + E) J.So J.Go J.I = Itilde0 K X J.So J.Go J.I) ∧
    (∀ (n : Fin 3) (y y' : Pt ℤ),
      Itilde0 K X J.So J.Go J.I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0) ∧
    (Dker0 (fineX K.b X)).mul (Itilde0 K X J.So J.Go J.I) = (J.Itil K X).mul (Dker0 X) ∧
    (XiC (J.Itil K X)).adj.mul ((jointKker K W0 X).mul (XiC (J.Itil K X))) =
      TKer.one - (QprimeKer K X).mul (J.Go.mul (QprimeKer K X).adj) ∧
    (XiC (J.Itil K X)).adj.mul ((jointKker K W0 X).mul (TKer.jcol (PiCirc K X J.So) 0)) = 0 := by
  obtain ⟨hS, hG, hI⟩ := hJ
  refine ⟨Dker0_mulSummable _ _, YMFlow.Lib.Resolvent.mulSummable_Qadj K X _, YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (YMFlow.Lib.Resolvent.finite_I_col K X hI), ?_,
    YMFlow.Lib.Resolvent.sum_M_It K W0 hS hG hI hX, ?_, Dker0_mulSummable _ _, YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (YMFlow.Lib.Resolvent.finite_Dker0_col X),
    (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locDp hS).rd (YMFlow.Lib.Resolvent.wP K)) (cdZ K W0 hS hG hI).cg).mulSummable, Dker0_mulSummable _ _,
    clause7_sum11 K W0 hS hG hI hX, clause7_sum12 K W0 hS hG hI hX hKD, clause7_sum13 K W0 hS hX,
    clause7_sum14 K W0 hS hG hI hX hKD, clause7_i K W0 hS hG hI, clause7_ii K W0 hS hG hI hX hKD,
    fun E hE hE0 => clause7_iii K W0 hS hG hI E hE hE0, Itilde0_coarseZ K X _ _ _ hS.1,
    clause7_iv K W0 hS hG hI hX hKD, XiC_K_XiC K W0 hS hG hI hX hKD, clause7_vi K W0 hS hG hI hX hKD⟩
  · rw [YMFlow.Lib.Resolvent.one_sub_Pi]
    exact (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locP hS).rd (YMFlow.Lib.Resolvent.wL K)) (YMFlow.Lib.Resolvent.cdIt K W0 hS hG hI).cg).mulSummable
  · rw [show J.Itil K X = Itilde K X J.So J.Go J.I from rfl, YMFlow.Lib.Resolvent.M_mul_It K W0 hS hG hI hX hKD]
    exact YMFlow.Lib.Resolvent.mulSummable_Qadj K X _

/-! ## The summabilities of clause (8) with a factor of finite rows or columns -/

section Fin8

variable (K : Construction N ε) (X : Lie N)

theorem finite_XiFadj_col (s'' : JLink) : {e | ∃ b, (XiF K X).adj b e s'' ≠ 0}.Finite := by
  unfold XiF
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one]
  rcases s'' with e' | f
  · exact YMFlow.Lib.Resolvent.finite_one_col e'
  · exact YMFlow.Lib.Resolvent.finite_QprimeKer_adj_col K X f

theorem finite_XiF_row (s : JLink) : {e | ∃ a, XiF K X a s e ≠ 0}.Finite := by
  rcases s with e' | f
  · exact YMFlow.Lib.Resolvent.finite_one_row (N := N) e'
  · exact YMFlow.Lib.Resolvent.finite_Q_row K X f

theorem finite_Dadj_col (Y : Lie N) (e : Link ℤ) : {y | ∃ b, (Dker0 Y).adj b y e ≠ 0}.Finite :=
  (finite_Dker0_row Y e).subset fun y ⟨b, hb⟩ =>
    ⟨b, by simp only [TKer.adj, ne_eq, Matrix.transpose_eq_zero] at hb; exact hb⟩

/-- The summabilities of clause (8) which hold for any kernels `G`, `S` (finite columns of `Ξ_f*`, `𝒟*`, `𝓘`,
finite rows of `Ξ_f`). -/
theorem clause8_fin (G : TKer N (Link ℤ) (Link ℤ)) (Sf Sc So : TKer N (Pt ℤ) (Pt ℤ))
    {I : TKer N (Link ℤ) (Link ℤ)} (hI : IsInterp K X I) :
    G.MulSummable (XiF K X).adj ∧ (XiF K X).MulSummable (G.mul (XiF K X).adj) ∧
    Sf.MulSummable (Dker0 (fineX K.b X)).adj ∧ Sc.MulSummable (Dker0 X).adj ∧
    (DcircPlus K X So).MulSummable I := by
  exact ⟨YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (finite_XiFadj_col K X), YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (finite_XiF_row K X),
    YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (finite_Dadj_col _), YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (finite_Dadj_col _),
    YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (YMFlow.Lib.Resolvent.finite_I_col K X hI)⟩

end Fin8

end YMFlow.M3.Proofs.Joint
