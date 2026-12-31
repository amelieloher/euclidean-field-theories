module

public import YMFlow.M2.Proofs.ScalingAll.Maxw2
public import YMFlow.M2.Proofs.ScalingAll.Sym.Pk
public import YMFlow.M2.Proofs.ScalingAll.KernG
public import YMFlow.M2.Proofs.ScalingAll.VanishJ
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# Part (ii) of l.scaling: the properties of `J_{m,j}^*F` inherited for every `J ∈ JFam`

A form of degree two with `F(e,e')[X,Y] = k(e,e')⟨X,Y⟩` is determined by its scalar coefficient `k`;
`J^*F` has the same shape, with coefficient `J^*k`, and is invariant under the point symmetries since `J^*k`
is. Absolute convergence, `‖J^*F‖_(4) < ∞` and the vanishing on gradients come from the bound
`|J(e,f)| ≤ C^j e^{-cρ}`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

attribute [local instance] Lib.Resolvent.normSMulCML

variable {N : ℕ}

/-- A form of degree two of the shape `s⟨X,Y⟩` at `(f,f')` has the shape `formKern⟨X,Y⟩` there. -/
theorem rep_formKern {G : Form N 2} {f f' : Link ℤ} {s : ℝ}
    (h : ∀ X Y : Lie N, G ![f, f'] ![X, Y] = s * inner ℝ X Y) (X Y : Lie N) :
    G ![f, f'] ![X, Y] = QuadForm.formKern G f f' * inner ℝ X Y := by
  by_cases hd : Module.finrank ℝ (Lie N) = 0
  · have : Subsingleton (Lie N) := Module.finrank_zero_iff.1 hd
    rw [h, Subsingleton.elim X 0, inner_zero_left, mul_zero, mul_zero]
  · have hk : QuadForm.formKern G f f' = s := by
      unfold QuadForm.formKern scalarPart
      simp only [h, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h, hk]

theorem pull_two (σ : PointSym) (G : Form N 2) (e e' : Link ℤ) (X Y : Lie N) :
    (G.pull σ) ![e, e'] ![X, Y] = (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e' *
      G ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] ![X, Y] := by
  have h1 : (fun i : Fin 2 => ((σ.toSym : Sym ℤ).applyLink ((![e, e'] : Fin 2 → Link ℤ) i)).1) =
      ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] := by
    funext i; fin_cases i <;> rfl
  simp only [Form.pull, _root_.smul_apply, smul_eq_mul, Fin.prod_univ_two, h1]
  rfl

/-- A form `k⟨X,Y⟩` is invariant under the point symmetries when `k` is. -/
theorem symInv_of_rep {G : Form N 2}
    (hrep : ∀ e e' (X Y : Lie N), G ![e, e'] ![X, Y] = QuadForm.formKern G e e' * inner ℝ X Y)
    (hk : (QuadForm.formKern G).SymInv) : G.SymInv := by
  intro σ
  funext es
  ext Xs
  rw [Lib.Misc.fin2_eta es, Lib.Misc.fin2_eta Xs, pull_two, hrep, hrep]
  have := congrFun (congrFun (hk σ) (es 0)) (es 1)
  simp only [Kern.pull] at this
  rw [← this]
  ring

/-- `J^*F` has the shape `(J^*k)⟨X,Y⟩` when `F` has the shape `k⟨X,Y⟩`. -/
theorem pull_rep {J : Kern} {F : Form N 2} (hA : M2.ScalingAll.AbsConv J F)
    (hrep : ∀ e e' (X Y : Lie N), F ![e, e'] ![X, Y] = QuadForm.formKern F e e' * inner ℝ X Y)
    (f f' : Link ℤ) (X Y : Lie N) :
    formPullK J F ![f, f'] ![X, Y] = (∑' p : Link ℤ × Link ℤ,
      J p.1 f * J p.2 f' * QuadForm.formKern F p.1 p.2) * inner ℝ X Y := by
  rw [pull_apply hA, tsum_fin2, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [hrep, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem pull_rep' {J : Kern} {F : Form N 2} (hA : M2.ScalingAll.AbsConv J F)
    (hrep : ∀ e e' (X Y : Lie N), F ![e, e'] ![X, Y] = QuadForm.formKern F e e' * inner ℝ X Y)
    (f f' : Link ℤ) (X Y : Lie N) :
    formPullK J F ![f, f'] ![X, Y] = QuadForm.formKern (formPullK J F) f f' * inner ℝ X Y :=
  rep_formKern (pull_rep hA hrep f f') X Y

/-! ## The bounds of `J_{m,j}` -/

theorem jm_le {N : ℕ} {ε : ℝ} {K : Construction N ε} {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    {i : Idx K.params} {j : ℕ}
    (hB : M2.LiftAll.BodyOf K.params cL CL (Kc K.params i 0) (Kc K.params i j) (jm K.params i j) j)
    (e f : Link ℤ) : |jm K.params i j e f| ≤ CL ^ j := by
  refine (jm_decay hB e f).trans (mul_le_of_le_one_right (pow_nonneg hCL.le j) ?_)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hcL.le (rho_nonneg _ _ _)))

theorem jm_absConv {ε : ℝ} {K : Construction N ε} (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params)
    (j : ℕ) (F : Form N 2) (h4 : QuadForm.formNorm4 F ≠ ⊤) : M2.ScalingAll.AbsConv (jm K.params i j) F := by
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  refine absConv_of4 F h4 (M := ENNReal.ofReal (CL ^ j))
    (fun e f => ENNReal.ofReal_le_ofReal (jm_le hcL hCL (hlift i j) e f)) ENNReal.ofReal_ne_top
    fun f => ?_
  have h := body_colB hb1 hcL (hlift i j) f
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.1]
  exact ENNReal.ofReal_ne_top

theorem jm_norm4 {ε : ℝ} {K : Construction N ε} (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params)
    (j : ℕ) (F : Form N 2) (h4 : QuadForm.formNorm4 F ≠ ⊤) :
    QuadForm.formNorm4 (formPullK (jm K.params i j) F) ≠ ⊤ := by
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  have h := formNorm4_pull_le (K.params.b ^ j) (Nat.one_le_pow _ _ hb1) hcL (pow_nonneg hCL.le j)
    (jm K.params i j) (jm_decay (hlift i j)) F
  have hT := Texp_ne_top (half_pos hcL)
  refine ne_top_of_le_ne_top ?_ h
  finiteness

theorem jm_vanish {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params) (j : ℕ)
    {F : Form N 2} (hS : F.IsSymm) (hV : F.VanishesOnGrad) (h4 : QuadForm.formNorm4 F ≠ ⊤) :
    (formPullK (jm K.params i j) F).VanishesOnGrad := by
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  exact pull_vanishes (jm_absConv hL i j F h4) hV (Nat.one_le_pow _ _ hb1)
    (fun ψ hψ => jm_grad hKm hFl hL i j hψ) (jm_le hcL hCL (hlift i j)) (summable_fib hS h4)

end YMFlow.M2.Proofs.ScalingAll
