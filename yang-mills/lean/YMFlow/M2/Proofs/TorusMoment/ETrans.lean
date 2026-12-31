module

public import YMFlow.M2.Proofs.TorusMoment.EMom
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor27

/-!
# The moment of the `E` part, averaged over translations

`Σ_x |x_1|² b_E((0,2),(x,2)) = P⁻⁴ d⁻¹ Σ_a Σ_X Σ_{t,y} |y_1 - t_1|² D²E_X(0)[u_aδ_{(t,2)}, u_aδ_{(y,2)}]`
for the scalar blocks `b_E` of `D²(Σ_X E_X ∘ exp)(0)`, by the translation invariance of `Σ_X E_X`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem iteratedFDeriv_finset_sum_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) (f : ι → E → F) {x : E}
    {i : ℕ} (h : ∀ j ∈ s, ContDiffAt ℝ i (f j) x) :
    iteratedFDeriv ℝ i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, iteratedFDeriv ℝ i (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E) (F := F) (n := i)) x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ContDiffAt ℝ i (fun y => ∑ j ∈ s, f j y) x :=
      ContDiffAt.sum fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [show (fun y => f a y + ∑ j ∈ s, f j y) = f a + (fun y => ∑ j ∈ s, f j y) from rfl,
      iteratedFDeriv_add_apply (h a (Finset.mem_insert_self a s)) hs,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem hess_psiE (d : AdmissibleData N c C Cj L α H) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 = ∑ X, hessE d X := by
  have : Lib.Taylor.psiE d = fun A => ∑ X ∈ Finset.univ, d.E X (expField A) := rfl
  rw [this]
  exact iteratedFDeriv_finset_sum_at Finset.univ _ fun X _ => Lib.Taylor.contDiffAt_E d X

/-- The translation `A ↦ A(· + t)` of torus fields. -/
def shiftL (t : Pt (Torus L)) : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) (e.1 + t, e.2)

theorem shiftL_apply (t : Pt (Torus L)) (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    shiftL t A e = A (e.1 + t, e.2) := rfl

theorem psiE_shift (d : AdmissibleData N c C Cj L α H) (t : Pt (Torus L)) (A : Field (Torus L) (Lie N)) :
    Lib.Taylor.psiE d (shiftL t A) = Lib.Taylor.psiE d A := by
  let Θ : Sym (Torus L) := ⟨1, fun _ => false, t⟩
  have h := d.E_inv.2 Θ (expField A)
  have e1 : Θ.pull (expField A) = expField (shiftL t A) := by
    funext e
    have hx : Θ.apply e.1 = e.1 + t := by
      funext k; simp [Sym.apply, Sym.sgn, Θ]; rfl
    simp only [Sym.pull, Sym.applyLink, Θ, Equiv.Perm.coe_one, id_eq, Bool.false_eq_true,
      if_false]
    rw [show (Sym.apply ⟨1, fun _ => false, t⟩ e.1 : Pt (Torus L)) = e.1 + t from hx]
    rfl
  rw [e1] at h
  exact h

theorem shiftL_atLink (t : Pt (Torus L)) (e : Link (Torus L)) (ξ : Lie N) :
    shiftL t (atLink e ξ) = atLink (e.1 - t, e.2) ξ := by
  funext f
  rw [shiftL_apply]
  simp only [atLink, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

theorem hess_psiE_shift (d : AdmissibleData N c C Cj L α H) (t : Pt (Torus L))
    (B B' : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 ![shiftL t B, shiftL t B'] = iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 ![B, B'] := by
  have h0 : ContDiffAt ℝ (2 : ℕ) (Lib.Taylor.psiE d) (shiftL t (0 : Field (Torus L) (Lie N))) := by
    rw [map_zero]; exact Lib.Taylor.contDiffAt_psiE d
  have e1 := Lib.Taylor.iteratedFDeriv_comp_clm_at (shiftL t) h0 le_rfl
  have e2 : Lib.Taylor.psiE d ∘ shiftL t = Lib.Taylor.psiE d := by funext A; exact psiE_shift d t A
  rw [e2, map_zero] at e1
  conv_rhs => rw [e1]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The translation average.** -/
theorem Emom_eq (d : AdmissibleData N c C Cj L α H) :
    ∑ x : Pt (Torus L), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
        blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 ![B, B])
          ((0 : Pt (Torus L)), (1 : Dir)) (x, 1) =
      (((L : ℕ) : ℝ) ^ 4)⁻¹ * ((Fintype.card (LieIdx N) : ℝ)⁻¹ *
        ∑ a, ∑ X, ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), ((CoordAbs.cabs ((y - t) 0) : ℕ) : ℝ) ^ 2 *
          hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) (lieBasis N a),
            atLink ((y, (1 : Dir)) : Link (Torus L)) (lieBasis N a)]) := by
  set T := iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0
  have hb : ∀ e f : Link (Torus L), blockScalar (fun B => T ![B, B]) e f =
      (Fintype.card (LieIdx N) : ℝ)⁻¹ * ∑ a, T ![atLink e (lieBasis N a), atLink f (lieBasis N a)] :=
    fun e f => Lib.Taylor.blockScalar_hess (Lib.Taylor.contDiffAt_psiE d) e f
  -- the summand at `x` is the one at `(t, t + x)` for every `t`
  have hsh : ∀ t x : Pt (Torus L), ∀ ξ : Lie N,
      T ![atLink ((0 : Pt (Torus L)), (1 : Dir)) ξ, atLink (x, (1 : Dir)) ξ] =
        T ![atLink (t, (1 : Dir)) ξ, atLink (t + x, (1 : Dir)) ξ] := by
    intro t x ξ
    conv_rhs => rw [← hess_psiE_shift d t]
    rw [shiftL_atLink, shiftL_atLink]
    simp only [sub_self, add_sub_cancel_left]
    rfl
  have hP : (((L : ℕ) : ℝ) ^ 4) ≠ 0 := by positivity
  set w : Pt (Torus L) → ℝ := fun x => ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2
  have h1 : ∑ x : Pt (Torus L), w x * blockScalar (fun B => T ![B, B]) ((0 : Pt (Torus L)), (1 : Dir)) (x, 1) =
      (((L : ℕ) : ℝ) ^ 4)⁻¹ * ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), w (y - t) *
        blockScalar (fun B => T ![B, B]) (t, (1 : Dir)) (y, 1) := by
    have h2 : ∀ t : Pt (Torus L), ∑ y : Pt (Torus L), w (y - t) *
        blockScalar (fun B => T ![B, B]) (t, (1 : Dir)) (y, 1) =
        ∑ x : Pt (Torus L), w x * blockScalar (fun B => T ![B, B]) ((0 : Pt (Torus L)), (1 : Dir)) (x, 1) := by
      intro t
      refine (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun x => ?_).symm
      simp only [Equiv.coe_addLeft, add_sub_cancel_left, hb]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsh t x]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lib.Graphs.card_pt]
    field_simp
  rw [h1]
  congr 1
  have hT : T = ∑ X, hessE d X := hess_psiE d
  simp only [hb]
  simp only [hT, sum_apply, Finset.mul_sum]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun X _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [w, Pi.sub_apply]
  ring

end YMFlow.M2.Proofs.TorusMoment
