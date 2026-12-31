module

public import SigmaModel.Statements.Cluster.Expansion
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith

/-!
`ScreenSelectionWeight` at L6171–L6174. The product measure calculation comes from the
same repository's earlier development.
-/

public section

open MeasureTheory

namespace SigmaModel

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem screenMinimum_le_exp (W : V → ScreenLabels V → ℝ) (v : V)
    (g : ScreenLabels V) : screenMinimum W v ≤ Real.exp (W v g) :=
  Finset.inf'_le (fun g => Real.exp (W v g)) (Finset.mem_univ g)

private theorem screenMinimum_pos (W : V → ScreenLabels V → ℝ) (v : V) :
    0 < screenMinimum W v :=
  (Finset.lt_inf'_iff _).mpr fun g _ => Real.exp_pos (W v g)

private theorem screenSelectProb_bounds (W : V → ScreenLabels V → ℝ)
    (v : V) (g : ScreenLabels V) :
    0 ≤ screenSelectProb W g v ∧ screenSelectProb W g v ≤ 1 := by
  have h1 := screenMinimum_le_exp W v g
  have h2 := screenMinimum_pos W v
  have h3 := Real.exp_pos (-W v g)
  have h4 : Real.exp (W v g) * Real.exp (-W v g) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold screenSelectProb
  constructor <;> nlinarith

private theorem screenSelectProb_good (W : V → ScreenLabels V → ℝ) (v : V) (ε : ℝ)
    (hb : ∀ g, |W v g| ≤ ε) (g : ScreenLabels V) : screenSelectProb W g v ≤ 2 * ε := by
  unfold screenSelectProb
  have h1 : Real.exp (-ε) ≤ screenMinimum W v := by
    unfold screenMinimum
    refine Finset.le_inf' _ _ fun g _ => Real.exp_le_exp.mpr (abs_le.mp (hb g)).1
  have h2 : Real.exp (-ε) ≤ Real.exp (-W v g) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb g)).2])
  have h3 : Real.exp (-ε) * Real.exp (-ε) ≤ screenMinimum W v * Real.exp (-W v g) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (screenMinimum_pos W v).le
  rw [← Real.exp_add] at h3
  linarith [Real.add_one_le_exp (-ε + -ε)]

private theorem weighted_uniform_coordinate (W : V → ScreenLabels V → ℝ)
    (J : Finset V) (g : ScreenLabels V) (v : V) :
    let p := screenSelectProb W g v
    let S := if v ∈ J then Set.Iio p else Set.Ici p
    Real.exp (W v g) * ((volume.restrict (Set.Icc (0 : ℝ) 1)) S).toReal =
      if v ∈ J then Real.exp (W v g) - screenMinimum W v else screenMinimum W v := by
  let p := screenSelectProb W g v
  let S := if v ∈ J then Set.Iio p else Set.Ici p
  change Real.exp (W v g) * ((volume.restrict (Set.Icc (0 : ℝ) 1)) S).toReal = _
  have h4 : Real.exp (W v g) * Real.exp (-W v g) = 1 := by
    rw [← Real.exp_add]
    simp
  obtain ⟨h0, h1⟩ := screenSelectProb_bounds W v g
  by_cases hv : v ∈ J
  · simp only [S, hv, ite_true]
    rw [Measure.restrict_apply measurableSet_Iio]
    have : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨b, a⟩
      · rintro ⟨a, b⟩
        exact ⟨b, a, (b.trans_le h1).le⟩
    rw [this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h0]
    unfold screenSelectProb
    linear_combination (-screenMinimum W v) * h4
  · simp only [S, hv, ite_false]
    rw [Measure.restrict_apply measurableSet_Ici]
    have : Set.Ici p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨a, _, c⟩
        exact ⟨a, c⟩
      · rintro ⟨a, b⟩
        exact ⟨a, h0.trans a, b⟩
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    change _ * (1 - screenSelectProb W g v) = _
    unfold screenSelectProb
    linear_combination (screenMinimum W v) * h4

theorem ScreenSelectionWeight.proof : ScreenSelectionWeight.Stmt := by
  intro V _ _ W
  refine ⟨screenSelectProb_bounds W, fun v ε _ hb g => screenSelectProb_good W v ε hb g, ?_⟩
  · intro J g
    refine ⟨mul_nonneg (Finset.prod_nonneg fun v _ => (screenMinimum_pos W v).le)
      (Finset.prod_nonneg fun v _ => by linarith [screenMinimum_le_exp W v g]), ?_⟩
    let p := screenSelectProb W g
    let S : V → Set ℝ := fun v => if v ∈ J then Set.Iio (p v) else Set.Ici (p v)
    have hset : {U : V → ℝ | screenSelected p U = J} = Set.univ.pi S := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, screenSelected, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine forall_congr' fun v => ?_
      by_cases hv : v ∈ J <;> simp [hv]
    have : SigmaFinite (volume.restrict (Set.Icc (0 : ℝ) 1)) := inferInstance
    rw [hset, screenUniforms, Measure.pi_pi, ENNReal.toReal_prod, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    unfold screenPosteriorWeight
    rw [Finset.prod_congr rfl fun v _ => weighted_uniform_coordinate W J g v,
      Finset.prod_ite, mul_comm]
    congr 1
    · refine Finset.prod_congr (by ext v; simp) fun _ _ => rfl
    · refine Finset.prod_congr (by ext v; simp) fun _ _ => rfl

end SigmaModel
