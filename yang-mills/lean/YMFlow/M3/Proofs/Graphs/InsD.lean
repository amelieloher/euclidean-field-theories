module

public import YMFlow.M3.Proofs.Graphs.Ins
public import YMFlow.M3.Proofs.Graphs.Gd

/-!
# x.graphs, stage 6h: the series of the kernels of `𝒟(A)` at `Ũ^{(t)}`

The kernels of the derivatives of `A ↦ 𝒟_U(A)` at `U = exp(B)` depend on one link, so their insertion is the Taylor expansion at
`Ũ^{(t)}` (`dH_eq`), the kernel of the fine lattice with a rotation at every label.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL atI ww phB extK)
open YMFlow.Lib.SUChart (Ex matActLin)
open scoped Classical Topology ContDiff

variable {N : ℕ}

/-! ## Functions of one link -/

section Link

variable {Ix : Type} [DecidableEq Ix] {f : Lie N → ℝ} (hf : ∀ n : ℕ, ContDiffAt ℝ n f 0) (e : Ix)

include hf in
theorem link_loc (n : ℕ) : ContDiffAt ℝ n (locF {e} fun B : Ix → Lie N => f (B e)) 0 := by
  have h1 : (locF {e} fun B : Ix → Lie N => f (B e)) = f ∘ fun v : ({e} : Finset Ix) → Lie N => v ⟨e, Finset.mem_singleton_self e⟩ :=
    funext fun v => congrArg f (by simp [extK])
  rw [h1]
  exact ContDiffAt.comp 0 (hf n) (contDiff_apply ℝ (Lie N) (⟨e, Finset.mem_singleton_self e⟩ : ({e} : Finset Ix))).contDiffAt

include hf in
theorem ic_link (A : Ix → Lie N) : IC (fun B : Ix → Lie N => f (B e)) A :=
  IC.loc (K := {e}) (fun _ _ h => congrArg f (h e (Finset.mem_singleton_self e))) (link_loc hf e) A

include hf in
theorem insC_link (A : Ix → Lie N) : insC (fun B : Ix → Lie N => f (B e)) A = tT fun t => f (t • A e) :=
  insC_loc (K := {e}) (fun _ _ h => congrArg f (h e (Finset.mem_singleton_self e))) (link_loc hf e) A

end Link

/-! ## The kernels of `𝒟` -/

theorem cd_adM (γ β : LieIdx N) (n : ℕ) : ContDiffAt ℝ n (fun Y : Lie N => adSUMat (expSU Y) γ β) 0 := by
  have e : (fun Y : Lie N => adSUMat (expSU Y) γ β) = fun Y => entL γ (bs β) (NormedSpace.exp ((repC N).ad Y)) := funext fun Y => by
    rw [(repC N).exp_ad, ← repC_bs]; rfl
  rw [e]
  have h : ContDiff ℝ ω fun Y : Lie N => entL γ (bs β) (NormedSpace.exp ((repC N).ad Y)) :=
    (entL γ (bs β)).contDiff.comp (contDiff_expA.comp (repC N).ad.contDiff)
  exact (h.of_le le_top).contDiffAt

/-- The kernels of the derivatives of `𝒟` at `exp(B)` as functions of the value at the link. -/
theorem dd_form {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) : ∃ f : Lie N → ℝ, (∀ n : ℕ, ContDiffAt ℝ n f 0) ∧
    ∀ B : Field ℤ (Lie N), gaugeDDerivZ (expField B) is i φ = f (B i.1) := by
  set l := List.ofFn fun r => ((is r).1, lieBasis N (is r).2) with hl
  set z1 := (Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) i.1.1 with h1
  set p : ℝ := if i.1.tgt = φ.1 then 1 else 0 with hp
  let Z : Option (LieIdx N) → Lie N × Lie N := fun o => o.elim (z1, 0) fun γ => (0, lieBasis N γ)
  refine ⟨fun Y => ∑ o : Option (LieIdx N), (o.elim 1 fun γ => p * adSUMat (expSU Y) γ φ.2) * dW l i (Z o), fun n => ?_, fun B => ?_⟩
  · refine ContDiffAt.sum fun o _ => ContDiffAt.mul ?_ contDiffAt_const
    cases o with
    | none => exact contDiffAt_const
    | some γ => exact contDiffAt_const.mul (cd_adM γ φ.2 n)
  · refine (gaugeDDerivZ_eq _ is i φ).trans ((congrArg (dW l i) ?_).trans (dW_sum _ _ _ _ _))
    rw [Fintype.sum_option]
    show (z1, adSU (expSU (B i.1)) ((Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) i.1.tgt)) =
      (1 : ℝ) • (z1, 0) + ∑ γ, (p * adSUMat (expSU (B i.1)) γ φ.2) • ((0 : Lie N), lieBasis N γ)
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]; simp
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, zero_add]
      by_cases h : i.1.tgt = φ.1
      · rw [hp, if_pos h, h, Pi.single_eq_same]
        simp only [one_mul]
        exact YMFlow.Lib.SUChart.lie_eq_sum _
      · rw [hp, if_neg h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero]
        simp

variable (b : ℕ) (X : Lie N)

theorem tilde_exp (t : ℝ) : expField (t • magTildeA1 b X) = magTilde b X t := by
  rw [YMFlow.Lib.Taylor.magTilde_eq]
  funext e
  show expSU (t • magTildeA1 b X e) = expSU ((t • YMFlow.Lib.Taylor.aT b X) e) * 1
  rw [YMFlow.Lib.Taylor.magTildeA1_eq, mul_one]
  rfl

/-- The series of the kernel of a derivative of `𝒟` at `Ũ^{(t)}`. -/
def dH {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) : T3 :=
  insC (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) is i φ) (magTildeA1 b X)

theorem ic_D {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) (A : Field ℤ (Lie N)) :
    IC (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) is i φ) A := by
  obtain ⟨f, hf, h⟩ := dd_form is i φ
  rw [show (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) is i φ) = fun B => f (B i.1) from funext h]
  exact ic_link hf i.1 A

theorem dH_tT {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) :
    dH b X is i φ = tT fun t => gaugeDDerivZ (magTilde b X t) is i φ := by
  obtain ⟨f, hf, h⟩ := dd_form is i φ
  unfold dH
  rw [show (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) is i φ) = fun B => f (B i.1) from funext h, insC_link hf]
  refine congrArg tT (funext fun t => ?_)
  rw [← tilde_exp, h]
  rfl

/-- The rotation at a point as a matrix of power series. -/
def Pt3 (x : Pt ℤ) (β α : LieIdx N) : T3 := tT fun t => PM b X t x β α

theorem cd_PM (x : Pt ℤ) (β α : LieIdx N) : ContDiff ℝ 2 fun t => PM b X t x β α :=
  YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) (-(phB b x / (b : ℝ) ^ 2)) β α

/-- The kernel of a derivative of `𝒟` on the fine lattice. -/
def dM {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) : T3 := T3.mk ((Dker (fineX b X) is).entFG i φ)

variable {b} (hb : 0 < b) (H : HaarChart N)

include hb H in
/-- **The kernels of `𝒟` at `Ũ^{(t)}` are those of the fine lattice, rotated.** -/
theorem dH_eq {d : ℕ} (is : Fin d → FLab N) (i : FLab N) (φ : GLab N) :
    dH b X is i φ = ∑ δ : Fin d → LieIdx N, (∏ r, Rt b X (is r).1 (δ r) (is r).2) *
      ∑ γ, Rt b X i.1 γ i.2 * ∑ β, Pt3 b X φ.1 β φ.2 * dM b X (fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β) := by
  have c0 : ∀ (δ : Fin d → LieIdx N) γ β, ContDiffAt ℝ 2 (vDl (vL (fineX b X)) (List.ofFn fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β)) 0 :=
    fun δ γ β => by
      rw [show vDl (vL (fineX b X)) (List.ofFn fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β) = _ from funext fun t => vDl_one _ _ _ _ _]
      exact contDiffAt_dF _ _ _ _ 2
  have c1 : ∀ (δ : Fin d → LieIdx N) γ, ContDiffAt ℝ 2 (fun t => ∑ β, PM b X t φ.1 β φ.2 *
      vDl (vL (fineX b X)) (List.ofFn fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β) t) 0 := fun δ γ =>
    ContDiffAt.sum fun β _ => (cd_PM b X _ _ _).contDiffAt.mul (c0 δ γ β)
  have c2 : ∀ δ : Fin d → LieIdx N, ContDiffAt ℝ 2 (fun t => ∑ γ, RM b X t i.1 γ i.2 * ∑ β, PM b X t φ.1 β φ.2 *
      vDl (vL (fineX b X)) (List.ofFn fun r => ((is r).1, δ r)) (i.1, γ) (φ.1, β) t) 0 := fun δ =>
    ContDiffAt.sum fun γ _ => (cd_RM b X _ _ _).contDiffAt.mul (c1 δ γ)
  rw [dH_tT, tT_rot b X is c2 (Eventually.of_forall fun t => rot_D X hb H t is i φ)]
  refine Finset.sum_congr rfl fun δ _ => congrArg _ ?_
  rw [tT_sum _ _ fun γ => (cd_RM b X _ _ _).contDiffAt.mul (c1 δ γ)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [tT_mul (cd_RM b X _ _ _).contDiffAt (c1 δ γ), tT_sum _ _ fun β => (cd_PM b X _ _ _).contDiffAt.mul (c0 δ γ β)]
  refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
  rw [tT_mul (cd_PM b X _ _ _).contDiffAt (c0 δ γ β), dM, dV_one]
  rfl

end YMFlow.M3.Proofs.Graphs
