module

public import YMFlow.M2.Proofs.TorusMoment.EMom
public import Mathlib.Analysis.Complex.Trigonometric
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Torus.Torus01

/-!
# Vanishing moments of `D²E_X` in every direction, and the cubic bound of its symbol

For `10 diam X ≤ P`, `e₀ ∈ X`, weights `w, w'` of the directions and an affine function
`φ(e) = c(dir e) + ℓ(lift e)` of the lifted links,
`Σ_{e,e'} w(e) w'(e') D²E_X[ξδ_e, ξδ_{e'}] (φ e' - φ e)^n = 0` for `n ≤ 2`: the constant fields in a
direction are gradients (gauge invariance, the gauge `exp(s Σ_b w_b x_b ξ)` commutes with every field
`f ξ`), and the second derivative vanishes on affine fields. Hence the sum with `e^{i(φ e' - φ e)}` is
bounded by the third moment.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- The field `f(e) ξ`. -/
def fld (ξ : Lie N) (f : Link (Torus L) → ℝ) : Field (Torus L) (Lie N) := fun e => f e • ξ

theorem fld_eq_sum (ξ : Lie N) (f : Link (Torus L) → ℝ) :
    fld ξ f = ∑ e, f e • atLink e ξ := by
  funext e'
  rw [Finset.sum_apply, Finset.sum_eq_single e']
  · simp [fld, atLink]
  · intro b _ hb
    simp [atLink, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hessE_fld (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (ξ : Lie N)
    (f g : Link (Torus L) → ℝ) :
    hessE d X ![fld ξ f, fld ξ g] =
      ∑ e, ∑ e', f e * g e' * hessE d X ![atLink e ξ, atLink e' ξ] := by
  rw [fld_eq_sum, fld_eq_sum, Lib.OneStep.map_sum_two]
  simp only [T2_smul]

theorem lift_step' {X : Finset (Link (Torus L))} {e₀ e : Link (Torus L)} (hP : 4 ≤ (L : ℕ))
    (hX : 10 * sdiam X ≤ (L : ℕ)) (he₀ : e₀ ∈ X) (he : e ∈ X) (b : Dir) :
    ((Lib.Torus.liftBase e₀.1 e.tgt b : ℤ) : ℝ) - ((Lib.Torus.liftBase e₀.1 e.1 b : ℤ) : ℝ) =
      if e.2 = b then 1 else 0 := by
  have h := Lib.Torus.liftBase_add_unit e₀.1 e.1 e.2 (sdiam X) hX hP (pdist_le_sdiam he he₀)
  unfold Link.tgt
  rw [h]
  simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, unit, Pi.single_apply]
  by_cases h1 : e.2 = b
  · rw [if_pos h1, if_pos h1.symm]; simp
  · rw [if_neg h1, if_neg (Ne.symm h1)]; simp

/-- **The gauge trick in every direction**: `E_X(exp(t f ξ + s w(dir) ξ)) = E_X(exp(t f ξ))`. -/
theorem E_gauge_w (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X)
    (ξ : Lie N) (f : Link (Torus L) → ℝ) (w : Dir → ℝ) (t s : ℝ) :
    d.E X (expField (t • fld ξ f + s • fld ξ (fun e => w e.2))) =
      d.E X (expField (t • fld ξ f)) := by
  let φ : Pt (Torus L) → ℝ := fun x => ∑ b, w b * ((Lib.Torus.liftBase e₀.1 x b : ℤ) : ℝ)
  let g : Gauge (Torus L) N := fun x => expSU ((-(s * φ x)) • ξ)
  rw [← d.E_gauge X g (expField (t • fld ξ f))]
  refine d.E_dep X _ _ fun e he => ?_
  have he' : e ∈ X := Finset.mem_coe.1 he
  have hst : φ e.tgt - φ e.1 = w e.2 := by
    simp only [φ, ← Finset.sum_sub_distrib, ← mul_sub, lift_step' hP hX he₀ he']
    simp
  simp only [gaugeAct, expField, g, Pi.add_apply, Pi.smul_apply, fld, Lib.SUChart.expSU_inv,
    smul_smul, ← add_smul, Lib.SUChart.expSU_mul_smul]
  congr 2
  linear_combination (-s) * hst

theorem hess_gauge (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X)
    (ξ : Lie N) (f : Link (Torus L) → ℝ) (w : Dir → ℝ) :
    hessE d X ![fld ξ f, fld ξ (fun e => w e.2)] = 0 ∧
      hessE d X ![fld ξ (fun e => w e.2), fld ξ f] = 0 :=
  hess_zero_of_indep (Lib.Taylor.contDiffAt_E d X) _ _ (E_gauge_w d X hP hX he₀ ξ f w)

/-! ## Affine functions of the lifted links -/

theorem addHom_eq (ℓ : Pt ℤ →+ ℝ) (x : Pt ℤ) :
    ℓ x = ∑ k, (x k : ℝ) * ℓ (Pi.single k 1) := by
  have hx : x = ∑ k, x k • (Pi.single k (1 : ℤ) : Pt ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

/-- `φ(e) = c(dir e) + ℓ(lift e)`, lifts relative to `e₀`. -/
def affF (cf : Dir → ℝ) (ℓ : Pt ℤ →+ ℝ) (e₀ e : Link (Torus L)) : ℝ :=
  cf e.2 + ℓ (liftNear e₀ e).1

theorem isAffine_fld (X : Finset (Link (Torus L))) (e₀ : Link (Torus L)) (ξ : Lie N)
    (w cf : Dir → ℝ) (ℓ : Pt ℤ →+ ℝ) :
    IsAffineLift e₀ (Lib.Taylor.restrX X (fld ξ (fun e => w e.2 * affF cf ℓ e₀ e))) := by
  refine ⟨fun i => (w i * cf i) • ξ, fun i k => (w i * ℓ (Pi.single k 1)) • ξ, fun e => ?_⟩
  simp only [Lib.Taylor.restrX, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, fld, affF]
  rw [addHom_eq ℓ]
  simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end YMFlow.M2.Proofs.TorusMoment
