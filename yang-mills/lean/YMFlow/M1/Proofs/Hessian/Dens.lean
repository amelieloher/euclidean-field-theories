module

public import YMFlow.M1.Proofs.Hessian.Score
public import YMFlow.M1.Proofs.Hessian.Engine
public import YMFlow.M1.Proofs.Hessian.Setup
public import YMFlow.M1.Defs.Event

/-!
# Hessian, helper: the density of `P̃_{V(B')}` along the slice

`condDensity (V(B + Σ t_i X_i δ_{e_i})) p = w(p) exp(-α G(Q p, t))`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The slice `B + Σ_i t_i (X_i at e_i)` of the note. -/
def sliceB (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N) (t : Fin 2 → ℝ) :
    Field (Torus (F.side (m + 1))) (Lie N) :=
  S.Bfld V + ∑ i, t i • atLink (e i) (X i)

/-- The `t`-independent part of `Σ_f ρ(V(B + slice t)_f q_f⁻¹)`. -/
def cc (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (q : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  ∑ f, (rho (S.Vof (S.Bfld V) V f * (q f)⁻¹) - rho (expSU (S.s • S.Bfld V f) * (q f)⁻¹))

theorem sliceB_apply (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N) (t : Fin 2 → ℝ) (f) :
    sliceB S V e X t f = beta (S.Bfld V) e X f t := by
  unfold sliceB atLink
  exact slice_apply (S.Bfld V) e X t f

theorem sum_slice (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N)
    (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i)) (t : Fin 2 → ℝ)
    (q : Field (Torus (F.side (m + 1))) (SU N)) :
    ∑ f, rho (S.Vof (sliceB S V e X t) V f * (q f)⁻¹) =
      Gs (tauq N S.s q) (S.Bfld V) e X t + cc S V q := by
  rw [Gs_tauq, cc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : LinkOfCubeT S.o S.RY f
  · have h1 : S.Vof (sliceB S V e X t) V f = expSU (S.s • beta (S.Bfld V) e X f t) := by
      unfold EventSetting.Vof
      rw [if_pos hf, sliceB_apply]
    have h2 : S.Vof (S.Bfld V) V f = expSU (S.s • S.Bfld V f) := by
      unfold EventSetting.Vof
      rw [if_pos hf]
    rw [h1, h2]; ring
  · have h1 : S.Vof (sliceB S V e X t) V f = S.Vof (S.Bfld V) V f := by
      unfold EventSetting.Vof
      rw [if_neg hf, if_neg hf]
    have h3 : beta (S.Bfld V) e X f t = S.Bfld V f := by
      have : aL e X f t = 0 := by
        rw [aL_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : coef e X f i = 0 := by
          unfold coef
          rw [if_neg]
          rintro rfl
          exact hf (hcube i)
        rw [this, smul_zero]
      simp [beta, this]
    rw [h1, h3]; ring

/-- The coarse field `Q(U,ω)`. -/
def Qp (F : Flow K) (hm1 : F.Def (m + 1)) (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) :
    Field (Torus (F.side (m + 1))) (SU N) := K.Q (F.side_succ hm1) p.1 p.2

/-- The weight `w(p) = exp(-H_m(U) - α c(Q p))`. -/
def wt (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) : ℝ :=
  Real.exp (-(F.energyAt m hm1.prev p.1) - F.βs m * cc S V (Qp F hm1 p))

/-- The exponent `R(t,p) = Σ_f ρ(exp(sβ_f(t)) Q_f⁻¹)`. -/
def Rt (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N) (t : Fin 2 → ℝ)
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) : ℝ :=
  Gs (tauq N S.s (Qp F hm1 p)) (S.Bfld V) e X t

theorem condDensity_slice (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N)
    (hcube : ∀ i, LinkOfCubeT S.o S.RY (e i)) (t : Fin 2 → ℝ)
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) :
    F.condDensity m hm1 (S.Vof (sliceB S V e X t) V) p =
      ENNReal.ofReal (psi (wt S V) (F.βs m) (Rt S V e X) t p) := by
  unfold Flow.condDensity psi wt Rt Qp
  have := sum_slice S V e X hcube t (K.Q (F.side_succ hm1) p.1 p.2)
  rw [this]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

end YMFlow.M1.Hessian
