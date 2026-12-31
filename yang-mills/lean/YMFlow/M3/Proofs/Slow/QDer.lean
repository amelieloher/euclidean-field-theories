module

public import YMFlow.M3.Proofs.Slow.Mom
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.Laplace.Laplace05

/-!
# l.slow, helper: `Q'` at `t = 0`

`Q'⁰(f,e)` is the matrix of `v ↦ T̄(v at e - b f₁)_{(0,f₂)}` (the derivative of `q_{f₂}` at the trivial field,
`K.q_deriv`, through `logSU` at `1`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- A derivative of the entries is a derivative for the Frobenius norm (same topology). -/
theorem hasDerivAt_frob {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {V : Matrix (Fin N) (Fin N) ℂ}
    (h : HasDerivAt (fun t : ℝ => fun s u : Fin N => f t s u) (fun s u => V s u) 0) : HasDerivAt f V 0 := by
  exact h

theorem translate_expField_line (x : Pt ℤ) (e : Link ℤ) (v : Lie N) (s : ℝ) :
    translate x (expField ((0 : Field ℤ (Lie N)) + s • YMFlow.atLink e v)) =
      expField (s • YMFlow.atLink (e.1 - x, e.2) v) := by
  funext g
  simp only [translate, expField, zero_add, Pi.smul_apply, YMFlow.atLink]
  congr 2
  by_cases h : g = (e.1 - x, e.2)
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'; apply h; rw [← h']; simp

/-- The derivative of `q_i` at the trivial field, through `logSU`. -/
theorem hasDerivAt_logSU_q (K : Construction N ε) (i : Dir) (A : Field ℤ (Lie N)) :
    HasDerivAt (fun s : ℝ => logSU (K.q i (expField (s • A)))) (Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i)) 0 := by
  have h := YMFlow.Lib.SUChart.hasDerivAt_logSU (P := fun s : ℝ => K.q i (expField (s • A)))
    (hasDerivAt_frob (K.q_deriv i A)) (by
      have : expField ((0 : ℝ) • A) = 1 := by
        funext e; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
      simp only [this, YMFlow.Lib.Misc.q_one]; rfl)
  rwa [YMFlow.Lib.SUChart.skewPart_mat] at h

/-- **The entries of `Q'` at `t = 0`.** -/
theorem Q0_entry (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (α β : LieIdx N) :
    QprimeKer K X 0 f e α β = inner ℝ (lieBasis N α)
      (Tbar K.b K.r K.R₀ K.ψ (YMFlow.atLink (e.1 - coarseZ K.b f.1, e.2) (lieBasis N β)) ((0 : Pt ℤ), f.2)) := by
  unfold QprimeKer
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  simp only [YMFlow.Lib.Misc.Upsilon_zero, YMFlow.Lib.Laplace.magField_zero, Lib.Ward.transField_at_zero, Lib.SUChart.matAct_one,
    Pi.one_apply, inv_one, mul_one, coarseQ, Matrix.vec_single_eq_const]
  refine dirDeriv_one _ 0 e _ ?_
  simp only [translate_expField_line]
  exact ((innerSL ℝ (lieBasis N α)).hasFDerivAt).comp_hasDerivAt 0 (hasDerivAt_logSU_q K f.2 _)

/-- `A ↦ (T̄A)_{(0,i)}` as a linear map. -/
def TL (K : Construction N ε) (i : Dir) : Field ℤ (Lie N) →ₗ[ℝ] Lie N where
  toFun A := Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i)
  map_add' A B := by
    simp only [Tbar, Tmap, psiMap, Pi.add_apply, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' c A := by
    simp only [Tbar, Tmap, psiMap, Pi.smul_apply, RingHom.id_apply, smul_add, smul_sub, Finset.smul_sum]
    simp only [smul_comm c]

theorem TL_apply (K : Construction N ε) (i : Dir) (A : Field ℤ (Lie N)) :
    TL K i A = Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i) := rfl

theorem TL_local (K : Construction N ε) (i : Dir) {A A' : Field ℤ (Lie N)}
    (h : ∀ g ∈ YMFlow.Lib.Taylor.XB K, A g = A' g) : TL K i A = TL K i A' :=
  YMFlow.Lib.Misc.Tbar_local K i A A' h

theorem matAct_of_linear (M : LieEnd N) (L : Lie N →ₗ[ℝ] Lie N)
    (h : ∀ α β, M α β = inner ℝ (lieBasis N α) (L (lieBasis N β))) (v : Lie N) : matAct M v = L v := by
  unfold matAct
  conv_rhs => rw [← (lieBasis N).sum_repr' (L v)]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  conv_rhs => rw [← (lieBasis N).sum_repr' v, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [h, map_smul, inner_smul_right, mul_comm]

/-- `Q'⁰(f,e)` acts by `v ↦ (T̄(v at e - b f₁))_{(0,f₂)}`. -/
theorem matAct_Q0 (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (v : Lie N) :
    matAct (QprimeKer K X 0 f e) v = TL K f.2 (YMFlow.atLink (e.1 - coarseZ K.b f.1, e.2) v) := by
  have := matAct_of_linear (QprimeKer K X 0 f e)
    ((TL K f.2).comp (LinearMap.single ℝ (fun _ : Link ℤ => Lie N) (e.1 - coarseZ K.b f.1, e.2)))
    (fun α β => by rw [Q0_entry]; rfl) v
  rw [this]; rfl

theorem Q0_eq_zero (K : Construction N ε) (X : Lie N) (f e : Link ℤ)
    (he : (e.1 - coarseZ K.b f.1, e.2) ∉ YMFlow.Lib.Taylor.XB K) : QprimeKer K X 0 f e = 0 := by
  refine YMFlow.Lib.SUChart.matAct_ext fun v => ?_
  rw [matAct_Q0, Lib.Ward.zero_matAct, TL_local K f.2 (A' := 0), map_zero]
  intro g hg
  simp only [YMFlow.atLink, Pi.zero_apply]
  exact Pi.single_eq_of_ne (fun h : g = _ => he (by rw [← h]; exact hg)) _

theorem TL_atLink_out (K : Construction N ε) (i : Dir) {g : Link ℤ} (hg : g ∉ YMFlow.Lib.Taylor.XB K) (v : Lie N) :
    TL K i (YMFlow.atLink g v) = 0 := by
  rw [TL_local K i (A' := 0), map_zero]
  intro g' hg'
  exact Pi.single_eq_of_ne (fun h : g' = g => hg (by rw [← h]; exact hg')) _

/-- **`Q'⁰A = T̄(θ_{bf₁}A)_{(0,f₂)}`.** -/
theorem app_Q0 (K : Construction N ε) (X : Lie N) (A : Field ℤ (Lie N)) (f : Link ℤ) :
    Lib.Resolvent.app (QprimeKer K X 0) A f = TL K f.2 (translate (coarseZ K.b f.1) A) := by
  unfold Lib.Resolvent.app
  simp only [matAct_Q0]
  rw [← (Lib.Torus.shE (coarseZ K.b f.1)).tsum_eq]
  have e1 : ∀ g : Link ℤ, TL K f.2 (YMFlow.atLink (((Lib.Torus.shE (coarseZ K.b f.1)) g).1 - coarseZ K.b f.1,
      ((Lib.Torus.shE (coarseZ K.b f.1)) g).2) (A ((Lib.Torus.shE (coarseZ K.b f.1)) g))) =
      TL K f.2 (YMFlow.atLink g (translate (coarseZ K.b f.1) A g)) := fun g => by
    simp [Lib.Torus.shE, translate]
    rfl
  simp only [e1]
  rw [tsum_eq_sum (s := YMFlow.Lib.Taylor.XB K) fun g hg => TL_atLink_out K f.2 hg _, ← map_sum]
  refine TL_local K f.2 fun g hg => ?_
  simp only [YMFlow.atLink, Finset.sum_apply, Finset.sum_pi_single, if_pos hg]

end YMFlow.M3.Proofs.Slow
