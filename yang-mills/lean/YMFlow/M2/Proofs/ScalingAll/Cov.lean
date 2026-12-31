module

public import YMFlow.M2.Proofs.ScalingAll.JFam
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Torus.Torus13

/-!
# The translation covariance of `J_{m,j}`

`J(e + ℓv, f + v) = J(e, f)` for `ℓ = b^j`: the objects of the Gaussian step (`stepEnergy`, `gammaSup`,
the tree, `T̄`) are invariant under the translations by `bℤ⁴`, so `Γ` is and `J = ΓT̄*` is covariant; the
composition multiplies the scales.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- The translation `e ↦ e + w` of the links. -/
def shL (w : Pt ℤ) : Link ℤ ≃ Link ℤ where
  toFun := fun e : Link ℤ => (e.1 + w, e.2)
  invFun := fun e : Link ℤ => (e.1 - w, e.2)
  left_inv e := by simp
  right_inv e := by simp

theorem tsum_shL {E : Type} [AddCommMonoid E] [TopologicalSpace E] (w : Pt ℤ) (g : Link ℤ → E) :
    ∑' e : Link ℤ, g (e.1 + w, e.2) = ∑' e, g e :=
  (shL w).tsum_eq g

/-- `J` is covariant at the scale `L`: `J(e + Lv, f + v) = J(e, f)`. -/
def CovBy (L : ℕ) (J : Kern) : Prop :=
  ∀ (v : Pt ℤ) (e f : Link ℤ), J (e.1 + coarseZ L v, e.2) (f.1 + v, f.2) = J e f

theorem coarseZ_mul (b c : ℕ) (v : Pt ℤ) : coarseZ (b * c) v = coarseZ b (coarseZ c v) := by
  funext i; simp [coarseZ, mul_assoc]

theorem inTree_shift (b : ℕ) (v : Pt ℤ) (e : Link ℤ) :
    inTree b (e.1 + coarseZ b v, e.2) ↔ inTree b e := by
  unfold inTree
  simp only [Pi.add_apply, coarseZ, Int.add_mul_emod_self_left]

theorem freeL2_shF (b : ℕ) (v : Pt ℤ) (A : Field ℤ ℝ) :
    FreeL2 b (Lib.Torus.sh (coarseZ b v) A) ↔ FreeL2 b A := by
  unfold FreeL2 Memℓ2 Lib.Torus.sh
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(shL (coarseZ b v)).summable_iff.1 h1, fun e he => ?_⟩
    have := h2 (e.1 - coarseZ b v, e.2) (by
      rw [show e.1 - coarseZ b v = e.1 + coarseZ b (-v) by
        rw [sub_eq_add_neg]; congr 1; funext i; simp [coarseZ]]
      exact (inTree_shift b (-v) e).2 he)
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨(shL (coarseZ b v)).summable_iff.2 h1, fun e he => ?_⟩
    exact h2 _ ((inTree_shift b v e).2 he)

theorem gammaSup_shF (p : BlockParams) {K : Kern} (hK : K.TransInv) (v : Pt ℤ) (g : Field ℤ ℝ) :
    gammaSup p K (Lib.Torus.sh (coarseZ p.b v) g) = gammaSup p K g := by
  unfold gammaSup
  let eF : {A : Field ℤ ℝ // FreeL2 p.b A} ≃ {A : Field ℤ ℝ // FreeL2 p.b A} :=
    { toFun := fun A => ⟨Lib.Torus.sh (coarseZ p.b v) A.1, (freeL2_shF p.b v A.1).2 A.2⟩
      invFun := fun A => ⟨Lib.Torus.sh (coarseZ p.b (-v)) A.1, (freeL2_shF p.b (-v) A.1).2 A.2⟩
      left_inv := fun A => by
        apply Subtype.ext
        simp only [Lib.Torus.sh_sh, ← Lib.Misc.coarseZ_add, neg_add_cancel]
        rw [show coarseZ p.b 0 = 0 by funext i; simp [coarseZ], Lib.Torus.sh_zero]
      right_inv := fun A => by
        apply Subtype.ext
        simp only [Lib.Torus.sh_sh, ← Lib.Misc.coarseZ_add, add_neg_cancel]
        rw [show coarseZ p.b 0 = 0 by funext i; simp [coarseZ], Lib.Torus.sh_zero] }
  refine (Equiv.iSup_congr eF fun A => ?_).symm
  show 2 * l2inner (Lib.Torus.sh (coarseZ p.b v) g) (Lib.Torus.sh (coarseZ p.b v) A.1) -
      (K.pair (Lib.Torus.sh (coarseZ p.b v) A.1) (Lib.Torus.sh (coarseZ p.b v) A.1) +
        l2sq (p.Tb (Lib.Torus.sh (coarseZ p.b v) A.1))) =
    2 * l2inner g A.1 - (K.pair A.1 A.1 + l2sq (p.Tb A.1))
  rw [Lib.Torus.l2inner_sh, Lib.Torus.pair_sh hK, Lib.Torus.Tb_sh, Lib.Torus.l2sq_sh]

theorem shF_add (w : Pt ℤ) (A B : Field ℤ ℝ) : Lib.Torus.sh w (A + B) = Lib.Torus.sh w A + Lib.Torus.sh w B := rfl

theorem gamma_cov (p : BlockParams) {K : Kern} (hK : K.TransInv) (v : Pt ℤ) (e e' : Link ℤ) :
    K.gamma p (e.1 + coarseZ p.b v, e.2) (e'.1 + coarseZ p.b v, e'.2) = K.gamma p e e' := by
  unfold Kern.gamma
  simp only [inTree_shift]
  congr 1
  rw [← gammaSup_shF p hK v (unitField (e.1 + coarseZ p.b v, e.2) + _), shF_add, Lib.Torus.sh_unit,
    Lib.Torus.sh_unit, ← gammaSup_shF p hK v (unitField (e.1 + coarseZ p.b v, e.2)), Lib.Torus.sh_unit,
    ← gammaSup_shF p hK v (unitField (e'.1 + coarseZ p.b v, e'.2)), Lib.Torus.sh_unit]

theorem TbKern_cov (p : BlockParams) (v : Pt ℤ) (f e : Link ℤ) :
    p.TbKern (f.1 + v, f.2) (e.1 + coarseZ p.b v, e.2) = p.TbKern f e := by
  unfold BlockParams.TbKern
  have h := congrFun (Lib.Torus.Tb_sh p v (Pi.single (e.1 + coarseZ p.b v, e.2) 1)) f
  have h2 : Lib.Torus.sh (coarseZ p.b v) (Pi.single (e.1 + coarseZ p.b v, e.2) 1) = Pi.single e 1 :=
    Lib.Torus.sh_unit _ e
  rw [h2] at h
  exact h.symm

theorem jmap_cov (p : BlockParams) {K : Kern} (hK : K.TransInv) : CovBy p.b (K.jmap p) := by
  intro v e f
  unfold Kern.jmap
  rw [← tsum_shL (coarseZ p.b v)]
  refine tsum_congr fun e' => ?_
  rw [gamma_cov p hK, TbKern_cov]

theorem comp_cov {L L' : ℕ} {J J' : Kern} (hJ : CovBy L J) (hJ' : CovBy L' J') :
    CovBy (L * L') (J.comp J') := by
  intro v e f
  unfold Kern.comp
  rw [← tsum_shL (coarseZ L' v)]
  refine tsum_congr fun g => ?_
  rw [coarseZ_mul, hJ, hJ']

theorem idK_cov : CovBy 1 Kern.idK := by
  intro v e f
  unfold Kern.idK
  rw [Lib.Misc.coarseZ_one]
  by_cases h : e = f
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [add_left_inj] at h1
    exact Prod.ext h1 h2

theorem Kc_transInv {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (i : Idx K.params) (n : ℕ) : (Kc K.params i n).TransInv := by
  obtain ⟨η, ν, -, -, -, hcl⟩ := class_all hKm
  exact (hcl i n).2.1

/-- **`J_{m,j}` is covariant at the scale `b^j`.** -/
theorem jm_cov {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (i : Idx K.params) (j : ℕ) : CovBy (K.params.b ^ j) (jm K.params i j) := by
  induction j with
  | zero => rw [jm_zero, pow_zero]; exact idK_cov
  | succ j ih =>
    rw [jm_succ, pow_succ]
    exact comp_cov ih (jmap_cov K.params (Kc_transInv hKm i j))

end YMFlow.M2.Proofs.ScalingAll
