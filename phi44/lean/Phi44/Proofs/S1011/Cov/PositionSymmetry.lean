module

public import Phi44.Statements.S9.TunedTori
import Mathlib.MeasureTheory.Constructions.Pi

/-! Signed coordinate permutations of the critical two-point function, as
used to choose the integration directions in paper line 3213. -/

namespace Phi44.Proofs

open Filter MeasureTheory Finset
open scoped Topology

/-- A signed permutation acts on each coordinate independently. -/
@[expose] public def covariance_signedPerm {A : Type*} [AddCommGroup A]
    (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) : (Fin 4 → A) ≃+ (Fin 4 → A) where
  toFun x i := if s i then -x (e i) else x (e i)
  invFun x i := if s (e.symm i) then -x (e.symm i) else x (e.symm i)
  left_inv x := by
    funext i
    dsimp only
    rw [e.apply_symm_apply]
    split_ifs <;> simp only [neg_neg]
  right_inv x := by
    funext i
    dsimp only
    rw [e.symm_apply_apply]
    split_ifs <;> simp only [neg_neg]
  map_add' x y := by
    funext i
    dsimp only [Pi.add_apply]
    split_ifs <;> simp only [neg_add]

private theorem signedPerm_apply {A : Type*} [AddCommGroup A]
    (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (x : Fin 4 → A) (i : Fin 4) :
    covariance_signedPerm e s x i = if s i then -x (e i) else x (e i) := rfl

private theorem signed_unit {N : ℕ} (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (j : Fin 4) :
    covariance_signedPerm e s (unitSite (N := N) j) =
      if s (e.symm j) then -(unitSite (N := N) (e.symm j)) else unitSite (N := N) (e.symm j) := by
  funext i
  rw [signedPerm_apply]
  by_cases hi : i = e.symm j
  · subst i
    rw [e.apply_symm_apply]
    split_ifs <;> simp only [unitSite, Pi.neg_apply, Pi.single_eq_same]
  · have hj : e i ≠ j := fun h => hi (e.eq_symm_apply.mpr h)
    split_ifs <;> simp only [unitSite, Pi.neg_apply, Pi.single_eq_of_ne hi,
      Pi.single_eq_of_ne hj, neg_zero]

private theorem reverse_bonds {N : ℕ} [NeZero N] (φ : TorusField N) (u : TorusSite N) :
    ∑ y, (φ (y + -u) - φ y) ^ 2 = ∑ y, (φ (y + u) - φ y) ^ 2 := by
  apply Fintype.sum_equiv (Equiv.addRight (-u))
  intro y
  change _ = (φ (y + -u + u) - φ (y + -u)) ^ 2
  rw [add_assoc, neg_add_cancel, add_zero]
  ring

private theorem gibbsEnergy_signedPerm {N : ℕ} [NeZero N] (e : Equiv.Perm (Fin 4))
    (s : Fin 4 → Bool) (mass g : ℝ) (φ : TorusField N) :
    gibbsEnergy N mass g (fun x => φ (covariance_signedPerm e s x)) = gibbsEnergy N mass g φ := by
  let E : TorusSite N ≃+ TorusSite N := covariance_signedPerm e s
  change gibbsEnergy N mass g (fun x => φ (E x)) = _
  unfold gibbsEnergy
  conv_lhs =>
    arg 2
    intro x
    simp only [torusGrad, E.map_add]
  conv_rhs =>
    arg 2
    intro x
    simp only [torusGrad]
  simp only [sum_add_distrib, ← mul_sum]
  have hmass : ∑ x, φ (E x) ^ 2 = ∑ x, φ x ^ 2 := E.toEquiv.sum_comp (fun x => φ x ^ 2)
  have hquart : ∑ x, φ (E x) ^ 4 = ∑ x, φ x ^ 4 := E.toEquiv.sum_comp (fun x => φ x ^ 4)
  simp only [hmass, hquart]
  congr 3
  rw [sum_comm (f := fun x j => (φ (E x + E (unitSite j)) - φ (E x)) ^ 2),
    sum_comm (f := fun x j => (φ (x + unitSite j) - φ x) ^ 2)]
  apply Fintype.sum_equiv e.symm
  intro j
  calc
    _ = ∑ y, (φ (y + E (unitSite j)) - φ y) ^ 2 := E.toEquiv.sum_comp _
    _ = _ := by
      change ∑ y, (φ (y + covariance_signedPerm e s (unitSite j)) - φ y) ^ 2 = _
      rw [signed_unit]
      split_ifs
      · exact reverse_bonds φ _
      · rfl

private theorem torus_signedPerm_integral {N : ℕ} [NeZero N] (e : Equiv.Perm (Fin 4))
    (s : Fin 4 → Bool) (mass g : ℝ) (F : TorusField N → ℝ) :
    (∫ φ, F (fun x => φ (covariance_signedPerm e s x)) ∂torusGibbs N mass g) =
      ∫ φ, F φ ∂torusGibbs N mass g := by
  let E : TorusSite N ≃+ TorusSite N := covariance_signedPerm e s
  let P := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) E.toEquiv.symm
  have hp : MeasurePreserving P volume volume := volume_measurePreserving_piCongrLeft _ _
  have hp' (φ : TorusField N) : P φ = fun x => φ (covariance_signedPerm e s x) := by
    funext x
    simp only [P, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  simp only [torusGibbs, integral_tilted]
  simpa only [Function.comp_def, hp', gibbsEnergy_signedPerm] using
    hp.integral_comp' (fun φ => (Real.exp (-gibbsEnergy N mass g φ) /
      ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)) • F φ)

private theorem local_twoPoint {μ : ℕ → Measure Field} {g : ℝ}
    (h : ConvergesLocallyWithMoments μ (criticalLaw g)) (z : Site) :
    Tendsto (fun n => ∫ φ, φ z * φ 0 ∂μ n) atTop (𝓝 (twoPoint g z)) := by
  classical
  let s : Finset Site := {z, 0}
  let x : s := ⟨z, by simp [s]⟩
  let y : s := ⟨0, by simp [s]⟩
  let F (φ : s → ℝ) := φ x * φ y
  have hc : Continuous F := (continuous_apply x).mul (continuous_apply y)
  have hp : PolyBounded F := by
    refine ⟨1, 2, fun φ => ?_⟩
    change |φ x * φ y| ≤ _
    rw [abs_mul, one_mul, sq]
    have hl (a : s) : |φ a| ≤ 1 + ∑ i, |φ i| :=
      (single_le_sum (f := fun i => |φ i|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (hl x) (hl y) (abs_nonneg _) ((abs_nonneg _).trans (hl x))
  have hl := (h s F hc hp).2.2
  have he (φ : Field) : F (restrictTo s φ) = φ z * φ 0 := rfl
  simp_rw [he] at hl
  have hx : twoPoint g z = ∫ φ, φ z * φ 0 ∂criticalLaw g := by
    unfold twoPoint
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [hx]
  exact hl

private theorem torusLaw_signedPerm {N : ℕ} [NeZero N] (e : Equiv.Perm (Fin 4))
    (s : Fin 4 → Bool) (mass g : ℝ) (x : Site) :
    (∫ φ, φ (covariance_signedPerm e s x) * φ 0 ∂torusLaw N (torusGibbs N mass g)) =
      ∫ φ, φ x * φ 0 ∂torusLaw N (torusGibbs N mass g) := by
  have hp : Measurable (periodize N) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  have hc (z : Site) : Continuous (fun φ : Field => φ z * φ 0) :=
    (continuous_apply z).mul (continuous_apply (0 : Site))
  simp only [torusLaw]
  rw [integral_map hp.aemeasurable (hc (covariance_signedPerm e s x)).aestronglyMeasurable,
    integral_map hp.aemeasurable (hc x).aestronglyMeasurable]
  have hmod (x : Site) : (fun i => ((covariance_signedPerm e s x i : ℤ) : ZMod N)) =
      covariance_signedPerm e s (fun i => (x i : ZMod N)) := by
    funext i
    simp only [signedPerm_apply]
    split_ifs <;> simp only [Int.cast_neg]
  simp only [periodize, hmod, Pi.zero_apply, Int.cast_zero]
  let F (φ : TorusField N) := φ (fun i => (x i : ZMod N)) * φ 0
  have he := torus_signedPerm_integral e s mass g F
  simpa only [F, AddEquiv.map_zero, ← Pi.zero_def] using he

/-- The limiting two-point function inherits the signed permutations from the
finite torus measures. -/
public theorem covariance_twoPoint_signedPerm {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (ht : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (x : Site) :
    twoPoint g (covariance_signedPerm e s x) = twoPoint g x := by
  have h₁ := local_twoPoint ht (covariance_signedPerm e s x)
  have h₂ := local_twoPoint ht x
  exact tendsto_nhds_unique h₁ (h₂.congr fun M => (torusLaw_signedPerm e s (T.lam M) g x).symm)

end Phi44.Proofs
