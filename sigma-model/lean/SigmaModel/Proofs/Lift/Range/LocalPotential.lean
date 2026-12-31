module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Defs.Lift.Rotations
public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! Single-site changes of local sums and the joint rotation score in LiftUncutRange,
L4003–L4006 and L4016. -/

public section

namespace SigmaModel.LiftRange

open Filter

/-- The change of a finite sum under a single-site update uses only the supports of terms
which read the updated site. -/
theorem sum_update_eq {I K E : Type*} [DecidableEq I] [Fintype K]
    (F : K → (I → E) → ℝ) (S : K → Set I) (hF : ∀ k, DependsOn (F k) (S k))
    (x : I) (u : E) (q q' : I → E)
    (hq : ∀ k, x ∈ S k → Set.EqOn q q' (S k)) :
    (∑ k, F k (Function.update q x u)) - (∑ k, F k q) =
      (∑ k, F k (Function.update q' x u)) - (∑ k, F k q') := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hx : x ∈ S k
  · rw [hF k (hq k hx)]
    congr 1
    apply hF k
    intro y hy
    by_cases h : y = x
    · simp [h]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hq k hx hy
  · have he (p : I → E) : F k (Function.update p x u) = F k p := by
      apply hF k
      intro y hy
      have hne : y ≠ x := fun he => hx (he ▸ hy)
      exact Function.update_of_ne hne _ _
    rw [he q, he q', sub_self, sub_self]

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev jointAction (D : LiftChart X Y n) (q : Config X n) (V : Config Y n) :=
  D.action q + D.cost q V

variable [DecidableEq X] [DecidableEq Y]

/-- A joint potential whose input and output single-site changes are local. -/
structure JointLocal (D : LiftChart X Y n) (ν : Y → ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  input : ∀ (x : X) (u : Sph n) (q q' : Config X n) (V V' : Config Y n),
    Set.EqOn q q' {y | |ν (D.parent x) - ν (D.parent y)| ≤ R} →
    Set.EqOn V V' {Y | |ν (D.parent x) - ν Y| ≤ R} →
    jointAction D (Function.update q x u) V - jointAction D q V =
      jointAction D (Function.update q' x u) V' - jointAction D q' V'
  output : ∀ (Y₀ : Y) (u : Sph n) (q q' : Config X n) (V V' : Config Y n),
    Set.EqOn q q' {y | |ν Y₀ - ν (D.parent y)| ≤ R} →
    Set.EqOn V V' {Y | |ν Y₀ - ν Y| ≤ R} →
    jointAction D q (Function.update V Y₀ u) - jointAction D q V =
      jointAction D q' (Function.update V' Y₀ u) - jointAction D q' V'

namespace JointLocal


variable {D : LiftChart X Y n} {ν : Y → ℝ} {R : ℝ} (h : JointLocal D ν R)

private theorem curve_update {G : Type*} [DecidableEq G]
    (a : LiftLabel G n) (q : Config G n) (t : ℝ) :
    LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t =
      Function.update q a.1 (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t a.1) := by
  funext x
  by_cases hx : x = a.1
  · simp [hx]
  · rw [Function.update_of_ne hx]
    apply Subtype.ext
    rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2), ite_eq_right hx]

/-- A rotation derivative is fixed by equality of local single-site changes. -/
theorem basisDeriv_eq_of_update {G : Type*} [DecidableEq G]
    (a : LiftLabel G n) (q q' : Config G n) (F F' : Config G n → ℝ)
    (hq : q a.1 = q' a.1)
    (he : ∀ u, F (Function.update q a.1 u) - F q =
      F' (Function.update q' a.1 u) - F' q') :
    liftBasisDeriv a F q = liftBasisDeriv a F' q' := by
  have hcurve (t : ℝ) :
      F (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t) =
        F' (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q' t) + (F q - F' q') := by
    let u := LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t a.1
    have hu : LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q' t a.1 = u := by
      apply Subtype.ext
      rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2)]
      change _ = (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t a.1 : Amb n)
      rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2), hq]
    rw [curve_update a q t, curve_update a q' t, hu]
    linarith [he u]
  unfold liftBasisDeriv locWordDeriv
  change iteratedFDeriv ℝ 1 (fun t : Fin 1 → ℝ =>
    F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q)) 0 (fun j => Pi.single j 1) =
    iteratedFDeriv ℝ 1 (fun t : Fin 1 → ℝ =>
      F' (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q')) 0 (fun j => Pi.single j 1)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  have hfun : (fun t : Fin 1 → ℝ => F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q)) =
      fun t : Fin 1 → ℝ =>
        F' (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q') + (F q - F' q') := by
    funext t
    have ht : t = fun _ => t 0 := funext fun j => congrArg t (Fin.eq_zero j)
    conv_lhs => rw [ht]
    conv_rhs => rw [ht]
    exact hcurve (t 0)
  rw [hfun, fderiv_add_const]

omit [Fintype X] [Fintype Y] in
include h in
theorem input_deriv (x : LiftLabel X n) (q q' : Config X n) (V V' : Config Y n)
    (hq : Set.EqOn q q' {y | |ν (D.parent x.1) - ν (D.parent y)| ≤ R})
    (hV : Set.EqOn V V' {Y | |ν (D.parent x.1) - ν Y| ≤ R}) :
    liftBasisDeriv x (fun v => jointAction D v V) q =
      liftBasisDeriv x (fun v => jointAction D v V') q' := by
  classical
  exact basisDeriv_eq_of_update x q q' _ _
    (hq (by simpa using h.nonneg)) (fun u => h.input x.1 u q q' V V' hq hV)

omit [Fintype X] [Fintype Y] in
include h in
theorem output_deriv (a : LiftLabel Y n) (q q' : Config X n) (V V' : Config Y n)
    (hq : Set.EqOn q q' {y | |ν a.1 - ν (D.parent y)| ≤ R})
    (hV : Set.EqOn V V' {Y | |ν a.1 - ν Y| ≤ R}) :
    liftBasisDeriv a (jointAction D q) V =
      liftBasisDeriv a (jointAction D q') V' := by
  classical
  exact basisDeriv_eq_of_update a V V' _ _
    (hV (by simpa using h.nonneg)) (fun u => h.output a.1 u q q' V V' hq hV)

end JointLocal
end SigmaModel.LiftRange


