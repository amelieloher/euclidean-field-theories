module

public import SigmaModel.Statements.Bg.Forms.Links
public import SigmaModel.Proofs.Bg.Laws.Tower.ExteriorField

/-!
# LawInstances

The torus and conditional Gibbs laws are exponential densities on product area
(L203–L209, L239–L241). A further weight is applied without normalization (L5729).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

open FormCalc

private theorem half_bondCount_sum {κ : Type} [Fintype κ] {t w : ℕ}
    (s : κ → Site t w) (f : κ → κ → ℝ) (hf : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, bondCount s x y * f x y) / 2 =
      ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 := by
  classical
  have reverse_sum (i : Fin 2) :
      (∑ x, ∑ y, if s x = s y + step t w i then f x y else 0) =
        ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hf y x]
  simp only [bondCount, Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := κ)) (t := Finset.univ (α := Fin 2))]
  simp only [Finset.sum_add_distrib]
  have h :
      (∑ i : Fin 2, ∑ x, ∑ y, if s x = s y + step t w i then f x y else 0) =
        ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then f x y else 0 :=
    Finset.sum_congr rfl fun i _ => reverse_sum i
  rw [h]
  ring

private noncomputable def bondConstant {κ : Type} [Fintype κ] {t w : ℕ}
    (β : ℝ) (s : κ → Site t w) : ℝ := by
  classical
  exact ∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then β else 0

private theorem bond_square_sum {κ : Type} [Fintype κ] {n t w : ℕ}
    (β : ℝ) (s : κ → Site t w) (g : κ → Amb n) (q : Config κ n) :
    (∑ i : Fin 2, ∑ x, ∑ y, if s y = s x + step t w i then
      β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 else 0) -
        β * (∑ x, inner ℝ (g x) (q x : Amb n)) =
      pairPotential β (bondCount s) g (ambient q) + bondConstant β s := by
  classical
  have spin_norm (x : κ) : ‖(q x : Amb n)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (q x).property
  have split (i : Fin 2) (x y : κ) :
      (if s y = s x + step t w i then β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2
        else 0) =
      (if s y = s x + step t w i then β else 0) -
        β * (if s y = s x + step t w i then inner ℝ (q x : Amb n) (q y : Amb n) else 0) := by
    by_cases h : s y = s x + step t w i
    · simp only [h, ite_true, norm_sub_sq_real, spin_norm]
      ring
    · simp [h]
  unfold pairPotential bondConstant
  rw [half_bondCount_sum s _ (fun x y => real_inner_comm (ambient q y) (ambient q x))]
  simp_rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [ambient]
  ring

private theorem conditional_energy {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (q : Config Q n) :
    (∑ i : Fin 2, ∑ x : Q, if h : (x : Site t w) + step t w i ∈ Q then
      β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2
      else 0) - β * (∑ x : Q, inner ℝ (q x : Amb n) (exteriorField Q η x)) =
      pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η) (ambient q) +
        bondConstant β (Subtype.val : Q → Site t w) := by
  have interior_sum (i : Fin 2) (x : Q) :
      (∑ y : Q, if (y : Site t w) = (x : Site t w) + step t w i then
        β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 else 0) =
      if h : (x : Site t w) + step t w i ∈ Q then
        β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site t w) + step t w i, h⟩ : Amb n)‖ ^ 2
      else 0 := by
    by_cases h : (x : Site t w) + step t w i ∈ Q
    · rw [dite_eq_left h, Finset.sum_eq_single (⟨_, h⟩ : Q)]
      · simp
      · intro y _ hy
        have hne : (y : Site t w) ≠ (x : Site t w) + step t w i :=
          fun he => hy (Subtype.ext he)
        simp [hne]
      · simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : (y : Site t w) ≠ (x : Site t w) + step t w i :=
        fun he => h (he ▸ y.property)
      simp [hne]
  simpa only [interior_sum, real_inner_comm] using
    bond_square_sum β (Subtype.val : Q → Site t w) (exteriorField Q η) q

private theorem torus_energy {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (q : Config (Site t w) n) :
    torusEnergy β q =
      pairPotential β (bondCount (id : Site t w → Site t w)) (fun _ => 0) (ambient q) +
        bondConstant β (id : Site t w → Site t w) := by
  have interior_sum (i : Fin 2) (x : Site t w) :
      (∑ y : Site t w, if y = x + step t w i then
        β / 2 * ‖(q x : Amb n) - (q y : Amb n)‖ ^ 2 else 0) = bondEnergy β q x i := by
    rw [Finset.sum_eq_single (x + step t w i)]
    · simp [bondEnergy]
    · intro y _ hy
      simp [hy]
    · simp
  simpa only [id_eq, interior_sum, inner_zero_left, Finset.sum_const_zero, mul_zero, sub_zero,
    torusEnergy, energyOn, bondsMeeting_univ] using
    bond_square_sum β (id : Site t w → Site t w) (fun _ => 0) q

private theorem expLaw_add_const {κ : Type} [Fintype κ] {n : ℕ}
    (U : (κ → Amb n) → ℝ) (c : ℝ) :
    expLaw (fun u => U u + c) = ENNReal.ofReal (Real.exp (-c)) • expLaw U := by
  unfold expLaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext q
  change ENNReal.ofReal (Real.exp (-(U (ambient q) + c))) =
    ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp (-U (ambient q)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private theorem normalize_expLaw {κ : Type} [Fintype κ] {n : ℕ} (hn : 0 < n)
    (U : (κ → Amb n) → ℝ) (hU : Continuous U) :
    ∃ c : ℝ, normalize (expLaw U) = expLaw fun u => U u + c := by
  have hE : Continuous fun q : Config κ n => -U (ambient q) := by
    unfold ambient
    fun_prop
  have : IsProbabilityMeasure (normalize (expLaw U)) := isProbabilityMeasure_gibbs hn hE
  let z := expLaw U Set.univ
  have hmass : z⁻¹ * z = 1 := by
    simpa only [normalize, Measure.smul_apply, smul_eq_mul] using
      (measure_univ (μ := normalize (expLaw U)))
  have hzero : z ≠ 0 := fun h => by simp [h] at hmass
  have htop : z ≠ ∞ := fun h => by simp [h] at hmass
  have hpos := ENNReal.toReal_pos hzero htop
  refine ⟨Real.log z.toReal, ?_⟩
  change z⁻¹ • expLaw U = _
  rw [expLaw_add_const, Real.exp_neg, Real.exp_log hpos, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_toReal htop]

private theorem expLaw_withDensity {κ : Type} [Fintype κ] {n : ℕ}
    (U K : (κ → Amb n) → ℝ) (hU : Continuous U) (hK : Continuous K) :
    (expLaw U).withDensity (fun q => ENNReal.ofReal (Real.exp (-K (ambient q)))) =
      expLaw fun u => U u + K u := by
  have hU' : Measurable fun q : Config κ n => ENNReal.ofReal (Real.exp (-U (ambient q))) := by
    unfold ambient
    fun_prop
  have hK' : Measurable fun q : Config κ n => ENNReal.ofReal (Real.exp (-K (ambient q))) := by
    unfold ambient
    fun_prop
  unfold expLaw
  rw [← withDensity_mul _ hU' hK']
  congr 1
  funext q
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  rw [neg_add]

private theorem normalize_expLaw_add_const {κ : Type} [Fintype κ] {n : ℕ}
    (U : (κ → Amb n) → ℝ) (c : ℝ) :
    normalize (expLaw fun u => U u + c) = normalize (expLaw U) := by
  rw [expLaw_add_const]
  exact LawTower.normalize_smul _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top

private theorem condLaw_eq_normalize {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    condLaw β Q η = normalize
      (expLaw (pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η))) := by
  rw [CondLawExteriorField.proof n t w hn β Q η]
  let U := pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
  let d := bondConstant β (Subtype.val : Q → Site t w)
  refine Eq.trans ?_ (normalize_expLaw_add_const U d)
  unfold expLaw
  apply congrArg normalize
  apply congrArg (productUnif Q n).withDensity
  funext q
  apply congrArg (ENNReal.ofReal ∘ Real.exp)
  linear_combination -conditional_energy β Q η q

private theorem torusLaw_eq_normalize {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) :
    torusLaw β t w n = normalize
      (expLaw (pairPotential β (bondCount (id : Site t w → Site t w)) (fun _ => 0))) := by
  unfold torusLaw
  simp_rw [torus_energy]
  exact normalize_expLaw_add_const _ _

private theorem continuous_pairPotential {κ : Type} [Fintype κ] {n : ℕ}
    (β : ℝ) (c : κ → κ → ℝ) (g : κ → Amb n) :
    Continuous (pairPotential β c g) := by
  unfold pairPotential
  fun_prop

theorem LawInstances.proof : LawInstances.Stmt := by
  intro n t w hn β
  constructor
  · intro Q η
    let U := pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
    have hU : Continuous U := continuous_pairPotential _ _ _
    obtain ⟨c, hc⟩ := normalize_expLaw hn U hU
    refine ⟨c, fun K hK => ?_⟩
    rw [condLaw_eq_normalize hn]
    change (normalize (expLaw U)).withDensity _ = _
    rw [hc]
    exact expLaw_withDensity (fun u => U u + c) K (hU.add continuous_const) hK
  · intro _ _
    rw [torusLaw_eq_normalize]
    exact normalize_expLaw hn _ (continuous_pairPotential _ _ _)

end SigmaModel.Bg
