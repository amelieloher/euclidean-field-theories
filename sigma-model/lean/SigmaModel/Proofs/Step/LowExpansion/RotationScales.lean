module

public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets
public import SigmaModel.Proofs.Step.WindowRetained.CommonLegPath
public import SigmaModel.Proofs.Step.LowExpansion.PathJets

/-! Common rotation and chord budgets through sixteen ordinary derivatives (L2036–L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Tools FormalContraction

/-- The fixed radius of the rotation directions on a retained ball. -/
@[expose] noncomputable def rotationScale (X : StepData) : ℝ := X.u' * (3*X.big)^8

/-- Chords to the common pole and one rotation direction, before division by strength. -/
@[expose] noncomputable def commonChordBudget (X : StepData) : ℝ :=
  rotationScale X + 8*X.u'*X.M'

theorem rotation_scale_estimate (X : StepData) {s : ℕ} {J : ℝ}
    (hX : X.IsLarge s J) (hs : 9 ≤ s) (hJ : 4*(3:ℝ)^8 ≤ J) :
    0 ≤ rotationScale X ∧ rotationScale X ≤ 1 ∧
    ∀ Y z, z ∈ Periods.plane.ball X.M' Y →
      X.u' * (1+(Periods.plane.graphDist z Y:ℝ))^8 ≤ rotationScale X := by
  have hu : 0 ≤ X.u' := hX.ratioU.1.le.trans hX.ratioU.2.1
  have he : 0 < X.eps := by
    unfold StepData.eps
    exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hX.normal.strength))
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu' : X.u' ≤ 4*(X.eps*X.p) := by linarith [hX.ratioU.2.2,hX.window.2]
  refine ⟨by unfold rotationScale; positivity,?_ ,?_⟩
  · calc
      rotationScale X ≤ 4*(3:ℝ)^8 * X.big^9 * X.eps := by
        unfold rotationScale
        calc
          _ ≤ 4*(X.eps*X.p)*(3*X.big)^8 := mul_le_mul_of_nonneg_right hu' (by positivity)
          _ ≤ 4*(X.eps*X.big)*(3*X.big)^8 := by gcongr
          _ = _ := by ring
      _ ≤ J * X.big^s * X.eps :=
        mul_le_mul_of_nonneg_right (mul_le_mul hJ (pow_le_pow_right₀ hX.normal.big hs)
          (pow_nonneg (zero_le_one.trans hX.normal.big) _) (by positivity)) he.le
      _ ≤ 1 := hX.small
  · intro Y z hz
    have he : Periods.plane.ball X.M' Y = planeBall Y X.M' := by
      simp [Periods.ball,Periods.plane]
    rw [he] at hz
    have hdist := graphDist_le_two_dist Periods.plane z Y
    rw [Tools.dist_symm Periods.plane z Y,plane_dist_eq] at hdist
    have hxy := (Tools.mem_plane_ball _ _ _).mp hz
    have hM : (X.M':ℝ) ≤ X.M := by exact_mod_cast hX.ratioM.1
    unfold rotationScale
    apply mul_le_mul_of_nonneg_left _ hu
    apply pow_le_pow_left₀ (by positivity)
    dsimp [StepData.big]
    linarith [hX.one_le_p]

theorem common_chord_scale (X : StepData) {s : ℕ} {J : ℝ} (hX : X.IsLarge s J) :
    X.eps⁻¹ * commonChordBudget X ≤ (4*((3:ℝ)^8+8))*X.big^9 := by
  have he : 0 < X.eps := by
    unfold StepData.eps
    exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hX.normal.strength))
  have hu' : X.u' ≤ 4*(X.eps*X.p) := by linarith [hX.ratioU.2.2,hX.window.2]
  have h := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr he.le)
  have hh : X.eps⁻¹ * X.u' ≤ 4*X.p := by
    calc
      _ ≤ X.eps⁻¹ * (4*(X.eps*X.p)) := h
      _ = _ := by field_simp
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hM₀ : (X.M':ℝ) ≤ X.M := by exact_mod_cast hX.ratioM.1
  have hM : (X.M':ℝ) ≤ X.big := by unfold StepData.big; linarith [hX.one_le_p]
  have hpow : X.big ≤ X.big^8 := by
    simpa using pow_le_pow_right₀ hX.normal.big (by decide : 1 ≤ 8)
  unfold commonChordBudget rotationScale
  calc
    _ = (X.eps⁻¹*X.u')*((3*X.big)^8+8*X.M') := by ring
    _ ≤ (4*X.p)*((3*X.big)^8+8*X.M') := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ (4*X.big)*((3*X.big)^8+8*X.big^8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 4 by norm_num))
        (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left (hM.trans hpow) (show (0:ℝ) ≤ 8 by norm_num)))
        (by positivity) (by positivity [hX.normal.big])
    _ = _ := by ring

theorem common_chord_read {n : ℕ} (X : StepData) {s : ℕ} {J : ℝ}
    (hX : X.IsLarge s J) (Y : Lattice) (V : Config Lattice n)
    (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X.M' Y),
      ‖Periods.plane.diff V e‖ < 4*X.u') :
    ∀ z ∈ Periods.plane.ball X.M' Y, ‖(V z : Amb n)-V Y‖ ≤ 8*X.u'*X.M' := by
  have hu : 0 ≤ X.u' := hX.ratioU.1.le.trans hX.ratioU.2.1
  intro z hz
  have hb := ball_chord V Y X.M' X.u' hu hV z hz
  have he : Periods.plane.ball X.M' Y = planeBall Y X.M' := by
    simp [Periods.ball,Periods.plane]
  rw [he] at hz
  have hl : (stepNorm (z-Y):ℝ) ≤ 2*X.M' :=
    (DriftHighPrediction.stepNorm_le_two_eucl (z-Y)).trans
      (by linarith [(Tools.mem_plane_ball _ _ _).mp hz])
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*X.u' by positivity)])

theorem uniform_parameter_compositions (n : ℕ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ m ≤ 8, ∀ R ≥ C,
      @ParameterCompositions (ℝ × (Fin m → ℝ)) _ _ n 16 R := by
  choose c hc H using fun m : Fin 9 =>
    parameter_compositions (E := ℝ × (Fin m.val → ℝ)) n 16
  let C := 2 + ∑ m : Fin 9, c m
  refine ⟨C,by dsimp [C]; linarith [Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) =>
    (by linarith [hc m] : 0 ≤ c m))],?_⟩
  intro m hm R hR
  let j : Fin 9 := ⟨m,by omega⟩
  have hj : c j ≤ C := (Finset.single_le_sum (f := c)
    (fun i _ => by linarith [hc i]) (Finset.mem_univ j)).trans (by dsimp [C]; linarith)
  exact H j R (hj.trans hR)

end SigmaModel.LowExpansionAux
