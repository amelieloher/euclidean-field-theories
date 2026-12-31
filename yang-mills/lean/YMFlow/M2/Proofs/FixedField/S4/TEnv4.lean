module

public import YMFlow.M2.Proofs.FixedField.S4.TEnv3
public import YMFlow.M2.Proofs.FixedField.S4.Near
public import YMFlow.Lib.Taylor.Taylor30

/-!
# l.fixedfield, helper: the torus Schur complement is `Tz` at the periodic fields

For `L_c` large (`2 D_K < b L_c`, `|y - y'| < L_c`), the mixed second derivative at `0` of
`b ↦ 𝒢(bch(b₁u_g + b₂u'_{g'}, B))` (`g = p(a.link y)`, `g' = p(a'.link y')`) is
`Tz(per U_*(e^B), per e^B, 𝒞^T(e^B) ∘ πT)` (`env_Tz`): `env_torus`, `mixed_BB`, `mixed_Ba`, and the torus free
coordinates with a non-zero `Φ_Ba` are exactly the images of `Pc y` (`phiT_inj`, `phiT_cover`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S2 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- Outside the box, both orders of the mixed derivative vanish. -/
theorem swap_out (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N) (U V : Field ℤ (SU N))
    (he : e ∉ boxF K f) :
    deriv (fun τ => deriv (fun s => hBa K f u e Y U V s τ) 0) 0 = ΦBa K f u e Y U V := by
  rw [ΦBa_eq_zero K f u e Y U V he]
  have h : ∀ s τ, hBa K f u e Y U V s τ = hBa K f u e Y U V s 0 := fun s τ => by
    unfold hBa
    rw [q_box K f (expMul (τ • atLink e Y) U) (expMul ((0 : ℝ) • atLink e Y) U) fun l hl => by
      have hne : l ≠ e := fun h => he (h ▸ hl)
      simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne hne, smul_zero]]
  simp only [h, deriv_const]

/-- The torus `𝒞` at the coordinates `πT`. -/
def xT (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (FI : FreeIx K.b N)
    (y y' : Pt ℤ) (B : Field (Torus Lc) (Lie N)) (q : Pc K y × Pc K y') : ℝ :=
  CfieldT K (W 0) (expField B) (Ustar (expField B)) (projF (hbF K Lc) (FI.e (q.1.1.1, q.1.2)))
    (projF (hbF K Lc) (FI.e (q.2.1.1, q.2.2)))

variable {g g' : Link (Torus Lc)} {u u' : Lie N}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ} {B : Field (Torus Lc) (Lie N)}

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

theorem hess_symm (p p' : FreeLinkT K.b (K.fineSide Lc) N) :
    critHessT K (W 0) (expField B) (Ustar (expField B)) p p' =
      critHessT K (W 0) (expField B) (Ustar (expField B)) p' p := by
  have h1 := hg.hess_eq (eqvF K Lc p) (eqvF K Lc p')
  have h2 := hg.hess_eq (eqvF K Lc p') (eqvF K Lc p)
  simp only [Equiv.symm_apply_apply] at h1 h2
  rw [← h1, ← h2]
  exact (((hg.Qe_smooth.of_le (by norm_num)) : ContDiffAt ℝ 2 _ _).isSymmSndFDerivAt (by simp)).eq _ _

theorem CmF_symm (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    CmF K W Ustar B i j = CmF K W Ustar B j i := by
  unfold CmF CfieldT
  set Hc := critHessT K (W 0) (expField B) (Ustar (expField B)) with hHc
  have hT : Hc.transpose = Hc := by
    ext p p'
    exact hg.hess_symm p' p
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv Hc) ((eqvF K Lc).symm j)) ((eqvF K Lc).symm i)
  rw [hT, Matrix.transpose_apply] at h
  exact h

end GoodB

section Tz

variable {y y' : Pt ℤ} {a a' : CellIdx 1 N} (FI : FreeIx K.b N)

theorem hw1 (g g' : Link (Torus Lc)) (u u' : Lie N) (s : ℝ) :
    bF g g' u u' (s • ((1 : ℝ), (0 : ℝ))) = s • atLink g u := by
  simp [bF]

theorem hw2 (g g' : Link (Torus Lc)) (u u' : Lie N) (s : ℝ) :
    bF g g' u u' (s • ((0 : ℝ), (1 : ℝ))) = s • atLink g' u' := by
  simp [bF]

/-- A link far from `b y`, outside every box at `y`. -/
def farLink (K : Construction N ε) (y : Pt ℤ) (d : Dir) : Link ℤ := (fun j => K.b * y j + DK K + 1, d)

theorem farLink_not_mem (K : Construction N ε) (y : Pt ℤ) (d d' : Dir) : farLink K y d' ∉ boxF K (y, d) := by
  intro h
  have h1 := near_box K h 0
  simp only [farLink] at h1
  have h2 : (0 : ℤ) ≤ DK K := by unfold DK; positivity
  rw [abs_of_pos (by linarith)] at h1
  linarith

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

/-- One side: on the images of `Pc y`, `Φ_Ba` at the ℤ⁴ link. -/
theorem P_phi (w : ℝ × ℝ) (gk : Link (Torus Lc)) (uk : Lie N)
    (hw : ∀ s : ℝ, bF g g' u u' (s • w) = s • atLink gk uk) (y : Pt ℤ) (d : Dir) (hgk : gk = projLink Lc (y, d))
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) (qq : Pc K y)
    (hsw : ∀ e₀ ∈ boxF K (y, d), ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K (y, d) uk e₀ (lieBasis N α)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) s τ) 0) 0 =
        ΦBa K (y, d) uk e₀ (lieBasis N α) (periodic (K.fineSide Lc) (Ustar (expField B)))
          (periodic Lc (expField B))) :
    fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc (phiT K Lc FI y qq), 0) (0, w) =
      ΦBa K (y, d) uk (qq.2.1.link qq.1.1) (lieBasis N qq.2.1.2.2)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) := by
  have he : ∀ l ∈ boxF K (y, d), projLink (K.fineSide Lc) l = (phiT K Lc FI y qq).1.1 ↔
      l = qq.2.1.link qq.1.1 := by
    intro l hl
    rw [phiT_fst]
    constructor
    · exact proj_inj_near K hL (near_box K hl) (near_Pc K qq)
    · intro h; rw [h]
  have hs : deriv (fun τ => deriv (fun s => hBa K (y, d) uk (qq.2.1.link qq.1.1)
      (lieBasis N (phiT K Lc FI y qq).2) (periodic (K.fineSide Lc) (Ustar (expField B)))
        (periodic Lc (expField B)) s τ) 0) 0 =
      ΦBa K (y, d) uk (qq.2.1.link qq.1.1) (lieBasis N (phiT K Lc FI y qq).2)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) := by
    by_cases hb : qq.2.1.link qq.1.1 ∈ boxF K (y, d)
    · exact hsw _ hb _
    · exact swap_out K _ _ _ _ _ _ hb
  rw [hg.mixed_Ba w gk uk hw (y, d) hgk (phiT K Lc FI y qq) _ he hs, phiT_snd]

/-- One side: off the images of `Pc y`, zero. -/
theorem P_out (w : ℝ × ℝ) (gk : Link (Torus Lc)) (uk : Lie N)
    (hw : ∀ s : ℝ, bF g g' u u' (s • w) = s • atLink gk uk) (y : Pt ℤ) (d : Dir) (hgk : gk = projLink Lc (y, d))
    (i : FreeT K.b (K.fineSide Lc) × LieIdx N) (hi : i ∉ Set.range (phiT K Lc FI y)) :
    fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc i, 0) (0, w) = 0 := by
  have hfar := farLink_not_mem K y d d
  have he : ∀ l ∈ boxF K (y, d), projLink (K.fineSide Lc) l = i.1.1 ↔ l = farLink K y d := by
    intro l hl
    constructor
    · intro h
      exact absurd (phiT_cover K FI y d i hl h) hi
    · intro h; rw [h] at hl; exact absurd hl hfar
  rw [hg.mixed_Ba w gk uk hw (y, d) hgk i _ he (swap_out K _ _ _ _ _ _ hfar), ΦBa_eq_zero K _ _ _ _ _ _ hfar]

end GoodB

theorem CmF_phi (FI : FreeIx K.b N) (y y' : Pt ℤ) (q₁ : Pc K y) (q₂ : Pc K y') :
    CmF K W Ustar B (phiT K Lc FI y q₁) (phiT K Lc FI y' q₂) = xT K W Ustar FI y y' B (q₁, q₂) := by
  unfold CmF phiT xT
  simp only [Equiv.symm_apply_apply]

/-- **The torus Schur complement is `Tz`** at the periodic fields and the torus `𝒞`. -/
theorem env_Tz {y y' : Pt ℤ} {a a' : CellIdx 1 N} (FI : FreeIx K.b N)
    (hg : GoodB K W Ustar H δ C r r' cH (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1))
      (lieBasis N a.2.2) (lieBasis N a'.2.2) B)
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) (hyy : ∀ j, |y j - y' j| < ((Lc : ℕ+) : ℤ))
    (hsw1 : ∀ e₀ ∈ boxF K (y, a.2.1), ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K (y, a.2.1) (lieBasis N a.2.2) e₀ (lieBasis N α)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) s τ) 0) 0 =
        ΦBa K (y, a.2.1) (lieBasis N a.2.2) e₀ (lieBasis N α)
          (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)))
    (hsw2 : ∀ e₀ ∈ boxF K (y', a'.2.1), ∀ α : LieIdx N,
      deriv (fun τ => deriv (fun s => hBa K (y', a'.2.1) (lieBasis N a'.2.2) e₀ (lieBasis N α)
        (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B)) s τ) 0) 0 =
        ΦBa K (y', a'.2.1) (lieBasis N a'.2.2) e₀ (lieBasis N α)
          (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))) :
    fderiv ℝ (fun b => fderiv ℝ (fun b => Gc K W Ustar (βc (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1))
      (lieBasis N a.2.2) (lieBasis N a'.2.2) B b)) b (0, 1)) 0 (1, 0) =
      Tz K y y' a a' (periodic (K.fineSide Lc) (Ustar (expField B))) (periodic Lc (expField B))
        (xT K W Ustar FI y y' B) := by
  rw [hg.env_torus]
  unfold Tz
  rw [YMFlow.Lib.Taylor.link_one y a, YMFlow.Lib.Taylor.link_one y' a']
  have hinj : projLink Lc (y, a.2.1) = projLink Lc (y', a'.2.1) →
      ((y, a.2.1) : Link ℤ) = (y', a'.2.1) := fun h => projLink_inj h fun j => hyy j
  rw [hg.mixed_BB (y, a.2.1) (y', a'.2.1) rfl rfl hinj]
  congr 1
  have hP := fun qq => hg.P_phi FI (1, 0) _ _ (hw1 _ _ _ _) y a.2.1 rfl hL qq hsw1
  have hP0 := fun i hi => hg.P_out FI (1, 0) _ _ (hw1 _ _ _ _) y a.2.1 rfl i hi
  have hP' := fun qq => hg.P_phi FI (0, 1) _ _ (hw2 _ _ _ _) y' a'.2.1 rfl hL qq hsw2
  have hP0' := fun i hi => hg.P_out FI (0, 1) _ _ (hw2 _ _ _ _) y' a'.2.1 rfl i hi
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine (Fintype.sum_of_injective (phiT K Lc FI y) (phiT_inj K FI y hL) _ _ ?_ ?_).symm
  · intro i' hi'
    simp [hP0 i' hi']
  · intro q₁
    refine Fintype.sum_of_injective (phiT K Lc FI y') (phiT_inj K FI y' hL) _ _ ?_ ?_
    · intro i hi
      simp [hP0' i hi]
    · intro q₂
      dsimp only
      rw [hP q₁, hP' q₂, hg.CmF_symm, CmF_phi]
      ring

end Tz

end YMFlow.M2.Proofs.FixedField.S4
