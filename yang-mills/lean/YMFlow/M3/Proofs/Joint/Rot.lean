module

public import YMFlow.M3.Proofs.Joint.Qc
public import YMFlow.M3.Proofs.Joint.KfD
public import YMFlow.M3.Proofs.Joint.Gal2
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Ward.PK3

/-!
# x.joint, helper: the coordinates of l.fixedfield

The coordinates `exp(A)Ũ^{(t)}`, `exp(B)U^{(t)}` of Section 11 and the transport coordinates of Appendix B differ, link by link, by
a rotation `exp(a(e) t ad_X)` (`rot`): `𝒦̃ = T𝒦_fT*` (`KtL_eq`), `q̃ = T_cQ'T*` (`qtL_eq`) and `𝒦 = T_c𝒦_cT_c*`, as kernels on the links, modulo
`t³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart

variable {N : ℕ}

/-! ## The rotations -/

section Rot
variable {S S' : Type} (X : Lie N)

open scoped Classical in
/-- The rotation by `exp(a(s) t ad_X)` at the site `s`. -/
def rot (a : S → ℝ) : TKer N S S := fun n s s' => if s = s' then tcM n (fun t => Ex X (a s * t)) else 0

theorem rot_mul_apply (a : S → ℝ) (F : TKer N S S') (n : Fin 3) (s : S) (s' : S') :
    ((rot X a).mul F) n s s' =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then tcM i (fun t => Ex X (a s * t)) * F j s s' else 0 := by
  unfold TKer.mul
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [tsum_eq_single s fun r hr => by rw [rot, if_neg hr.symm, Matrix.zero_mul], rot, if_pos rfl]

theorem mul_rot_apply (a : S' → ℝ) (F : TKer N S S') (n : Fin 3) (s : S) (s' : S') :
    (F.mul (rot X a)) n s s' =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then F i s s' * tcM j (fun t => Ex X (a s' * t)) else 0 := by
  unfold TKer.mul
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [tsum_eq_single s' fun r hr => by rw [rot, if_neg hr, Matrix.mul_zero], rot, if_pos rfl]

theorem cdEx (c : ℝ) (α β : LieIdx N) : ContDiffAt ℝ 2 (fun t => Ex X (c * t) α β) 0 :=
  (smoothM_Ex X c α β).contDiffAt

theorem tcM_mul_fin {F G : ℝ → LieEnd N} (hF : ∀ α β, ContDiffAt ℝ 2 (fun t => F t α β) 0)
    (hG : ∀ α β, ContDiffAt ℝ 2 (fun t => G t α β) 0) (n : Fin 3) :
    tcM n (fun t => F t * G t) =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then tcM i F * tcM j G else 0 := by
  rw [tcM_mul_at hF hG (by omega)]
  fin_cases n <;> simp [Finset.sum_range_succ, Fin.sum_univ_three]

/-- **Rotation of a family.** -/
theorem rot_conj (a : S → ℝ) (c : S' → ℝ) {F : TKer N S S'} {G : ℝ → S → S' → LieEnd N}
    (hG : ∀ s s' α β, ContDiffAt ℝ 2 (fun t => G t s s' α β) 0) (hF : ∀ n s s', F n s s' = tcM n fun t => G t s s')
    (n : Fin 3) (s : S) (s' : S') :
    ((rot X a).mul (F.mul (rot X c))) n s s' = tcM n fun t => Ex X (a s * t) * (G t s s' * Ex X (c s' * t)) := by
  have hGE : ∀ α β, ContDiffAt ℝ 2 (fun t => (G t s s' * Ex X (c s' * t)) α β) 0 := fun α β => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun γ _ => (hG s s' α γ).mul (cdEx X _ γ β)
  rw [rot_mul_apply, tcM_mul_fin (cdEx X _) hGE]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [mul_rot_apply, tcM_mul_fin (hG s s') (cdEx X _)]
  simp only [hF]

theorem rot_mul_neg [DecidableEq S] (a : S → ℝ) : (rot X a).mul (rot X (-a)) = TKer.one := by
  funext n s s'
  rw [rot_mul_apply]
  unfold rot TKer.one
  by_cases h : s = s'
  · subst h
    simp only [if_true, and_true]
    rw [← tcM_mul_fin (cdEx X _) (cdEx X _)]
    have e : (fun t => Ex X (a s * t) * Ex X ((-a) s * t)) = fun _ => 1 := funext fun t => by
      rw [Pi.neg_apply, neg_mul, Ex_mul_neg]
    rw [e, tcM_const]
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [if_neg hn]
      exact if_neg fun h0 => hn (Fin.ext h0)
  · simp [h]

theorem rot_neg_mul [DecidableEq S] (a : S → ℝ) : (rot X (-a)).mul (rot X a) = TKer.one := by
  have := rot_mul_neg X (-a)
  rwa [neg_neg] at this

theorem rot_adj (a : S → ℝ) : (rot X a).adj = rot X (-a) := by
  funext n s s'
  show (rot X a n s' s).transpose = _
  unfold rot
  by_cases h : s = s'
  · subst h
    simp only [if_true]
    ext α β
    show taylorCoeff n (fun t => Ex X (a s * t) β α) = taylorCoeff n fun t => Ex X ((-a) s * t) α β
    congr 1
    funext t
    rw [Pi.neg_apply, neg_mul, ← Ex_transpose, Matrix.transpose_apply]
  · rw [if_neg h, if_neg (Ne.symm h), Matrix.transpose_zero]

end Rot

/-! ## The Hessian -/

section Hess
variable {c : ℝ} {Cj : ℕ → ℝ}

theorem transK_actionHess (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (Y Y' : Lie N) :
    transK W X t e e' Y Y' =
      actionHess W (magField X t) e e' (matAct (Th X t e) Y) (matAct (Th X t e') Y') := by
  unfold transK actionHess dirDeriv
  refine tsum_congr fun p => ?_
  refine congrArg (fun F => iteratedFDeriv ℝ _ F 0 _) (funext fun s => ?_)
  show W.a p.2 (translate p.1 (transField X t (0 + _))) = W.a p.2 (translate p.1 (expMul (0 + _) _))
  rw [YMFlow.Lib.Taylor.transField_two, zero_add, Fin.sum_univ_two]
  rfl

/-- The matrix of `actionHess`. -/
def hessM (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) : LieEnd N := fun α β =>
  actionHess W U e e' (lieBasis N α) (lieBasis N β)

theorem hessM_matAct (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (M M' : LieEnd N) (α β : LieIdx N) :
    actionHess W U e e' (matAct M (lieBasis N α)) (matAct M' (lieBasis N β)) =
      (M.transpose * (hessM W U e e' * M')) α β := by
  rw [actionHess_basis_left, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [actionHess_basis_right, Matrix.mul_apply, Matrix.transpose_apply, inner_basis_matAct_basis]
  exact congrArg (M γ α * ·) (Finset.sum_congr rfl fun δ _ => by rw [inner_basis_matAct_basis, mul_comm]; rfl)

theorem Kt_hessM (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Kt W X t e e' = (Th X t e).transpose * (hessM W (magField X t) e e' * Th X t e') := by
  ext α β
  rw [← hessM_matAct, ← transK_actionHess, transK_eq W hX]
  rfl

theorem hessM_gauge (W : LocalTerms N c Cj) (X : Lie N) (φ : Pt ℤ → ℝ) (U : Field ℤ (SU N)) (e e' : Link ℤ) :
    hessM W (gaugeAct (fun x => expSU (φ x • X)) U) e e' = Ex X (φ e.1) * (hessM W U e e' * Ex X (-φ e'.1)) := by
  ext α β
  have h := hessM_matAct W U e e' (Ex X (-φ e.1)) (Ex X (-φ e'.1)) α β
  rw [Ex_transpose, neg_neg] at h
  rw [← h]
  unfold hessM
  rw [actionHess_gauge, expSU_inv, expSU_inv, adSU_expSU_eq, adSU_expSU_eq]

/-- The exponent of the rotation between the two coordinates at a fine link. -/
def rF (b : ℕ) (e : Link ℤ) : ℝ := (phB b e.1 + theta e) / (b : ℝ) ^ 2

theorem magTilde_gauge (b : ℕ) (X : Lie N) (t : ℝ) : magTilde b X t =
    gaugeAct (fun x => expSU ((t / (b : ℝ) ^ 2 * phB b x) • X)) (magField (fineX b X) t) := by
  rw [magTilde, YMFlow.Lib.Ward.magField_fine]
  congr 1
  funext x
  exact cellTreeGaugeZ_magField b X _ x

theorem Ex_fineX' (b : ℕ) (X : Lie N) (r : ℝ) : Ex (fineX b X) r = Ex X (r / (b : ℝ) ^ 2) := by
  unfold Ex fineX
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 2

/-- The second derivative `𝒦̃` of Section 11 as a kernel on the links. -/
def KtL (b : ℕ) (W : LocalTerms N c Cj) (X : Lie N) : TKer N (Link ℤ) (Link ℤ) := fun n e e' =>
  tcM n fun t => hessM W (magTilde b X t) e e'

theorem hessM_tilde (b : ℕ) (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖fineX b X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    hessM W (magTilde b X t) e e' =
      Ex X (rF b e * t) * (Kt W (fineX b X) t e e' * Ex X ((-rF b) e' * t)) := by
  rw [magTilde_gauge, hessM_gauge, Kt_hessM W hX, Th_eq, Th_eq, Ex_transpose, Ex_fineX', Ex_fineX']
  have h1 : Ex X (rF b e * t) = Ex X (t / (b : ℝ) ^ 2 * phB b e.1) * Ex X (theta e * t / (b : ℝ) ^ 2) := by
    rw [← Ex_add]; congr 1; unfold rF; ring
  have h2 : Ex X ((-rF b) e' * t) = Ex X (-(theta e' * t / (b : ℝ) ^ 2)) * Ex X (-(t / (b : ℝ) ^ 2 * phB b e'.1)) := by
    rw [← Ex_add]; congr 1; rw [Pi.neg_apply]; unfold rF; ring
  have h3 : Ex X (-(theta e * t) / (b : ℝ) ^ 2) = Ex X (-(theta e * t / (b : ℝ) ^ 2)) := by congr 1; ring
  rw [h1, h2, h3]
  set A := Ex X (t / (b : ℝ) ^ 2 * phB b e.1)
  set B := Ex X (-(t / (b : ℝ) ^ 2 * phB b e'.1))
  set H := hessM W (magField (fineX b X) t) e e'
  calc A * (H * B) = A * ((Ex X (theta e * t / (b : ℝ) ^ 2) * Ex X (-(theta e * t / (b : ℝ) ^ 2))) * (H *
          (Ex X (theta e' * t / (b : ℝ) ^ 2) * Ex X (-(theta e' * t / (b : ℝ) ^ 2)) * B))) := by
        rw [Ex_mul_neg, Ex_mul_neg, Matrix.one_mul, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem KtL_eq (b : ℕ) (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖fineX b X‖ ≤ 1) :
    KtL b W X = (rot X (rF b)).mul ((Kker W (fineX b X)).mul (rot X (-rF b))) := by
  funext n e e'
  rw [rot_conj X (rF b) (-rF b) (G := fun t e e' => Kt W (fineX b X) t e e')]
  · unfold KtL
    congr 1
    funext t
    exact hessM_tilde b W hX t e e'
  · intro e e' α β
    simp only [Kt_eq_frK W hX]
    exact (((smM_Upsilon _ _ _).mul (smM_frK W hX e e')) α β).contDiffAt
  · exact fun n e e' => Kker_eq W hX n e e'

end Hess

end YMFlow.M3.Proofs.Joint
