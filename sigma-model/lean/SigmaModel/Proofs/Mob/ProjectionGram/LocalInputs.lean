module

public import SigmaModel.Proofs.Mob.ProjectionGram.Radius
public import SigmaModel.Proofs.Mob.ProjectionGram.ScaleBound
public import SigmaModel.Proofs.Mob.ProjectionGram.History
public import SigmaModel.Proofs.Cost.AngleChord.Scales
public import SigmaModel.Proofs.Tools.History.Norms

/-! The one-step moment data for microscopic projection factors, L5284–L5322. -/

public section

open MeasureTheory Matrix
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Moment data before applying the smoothed normalization. -/
structure RawAngleData (n : ℕ) (p : ℝ≥0) (α ε C : ℝ)
    (e : Ω → Amb n) (v : ι → Ω → Amb n) (u : Ω → Sph n) (z : ι → Ω → Sph n)
    (X : Ω → Amb n) (Y : ι → Ω → Amb n) : Prop where
  half_alpha : 1 / 2 ≤ α
  alpha_le : α ≤ 1
  small_alpha : 1 - α ≤ C * ε
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  C_nonneg : 0 ≤ C
  parent : ∀ q, e q = 0 ∨ ‖e q‖ = 1
  child : ∀ i q, v i q = 0 ∨ ‖v i q‖ = 1
  e_meas : Measurable e
  v_meas : ∀ i, Measurable (v i)
  u_meas : Measurable u
  z_meas : ∀ i, Measurable (z i)
  X_meas : Measurable X
  nesting : ∀ q, (Fintype.card ι : ℝ)⁻¹ • ∑ i, Y i q = α ^ spinNu n 1 • X q
  tensor : SpinLpLe μ p (fun q =>
    let P := mobProjection (u q : Amb n)
    let M := (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i q : Amb n) (z i q : Amb n)
    P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P) (C * ε ^ 2)
  X_error : SpinLpLe μ p (fun q => X q - e q) (C * ε^3)
  Y_error : ∀ i, SpinLpLe μ p (fun q => Y i q - v i q) (C * ε^3)
  parent_error : SpinLpLe μ (2*p) (fun q => e q - (u q : Amb n)) (C * ε * Real.sqrt ε)
  child_error : ∀ i, SpinLpLe μ (2*p) (fun q => v i q - (z i q : Amb n))
    (C * ε * Real.sqrt ε)
  chord_two : ∀ i, SpinLpLe μ (2*p) (fun q => (z i q : Amb n) - u q) (C * Real.sqrt ε)
  chord_four : ∀ i, SpinLpLe μ (2*(2*p)) (fun q => (z i q : Amb n) - u q) (C * Real.sqrt ε)

omit [IsProbabilityMeasure μ] in
theorem RawAngleData.normalized {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0} (hp : 1 ≤ p)
    {α b C c : ℝ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    (hc : 0 ≤ c) (hsmall : 3*c*mobEpsilon b ≤ 1/2)
    (hα : 1 - 2*c*mobEpsilon b ≤ α)
    {e : Ω → Amb n} {v : ι → Ω → Amb n} {u : Ω → Sph n} {z : ι → Ω → Sph n}
    {X : Ω → Amb n} {Y : ι → Ω → Amb n}
    (h : RawAngleData (μ := μ) n p α (mobEpsilon b) C e v u z X Y) :
    AngleMomentData (μ := μ) n p α (mobEpsilon b) (2*C+C^2) e v u z
      (fun q => mobDenom ρ c b ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i q‖) := by
  let ε := mobEpsilon b
  let f (q : Ω) := ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i q‖
  have hf : Measurable f := ((measurable_const (a := (Fintype.card ι : ℝ)⁻¹)).smul
    (Finset.measurable_sum _ fun i _ => h.v_meas i)).norm
  have hf1 (q : Ω) : f q ≤ 1 := by
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    have hh : ∑ i, ‖v i q‖ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rcases h.child i q with hh | hh <;> simp [hh]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by simp [Fintype.card_ne_zero])
  have hden q := denom_bounds hρ (mul_nonneg hc h.eps_pos.le) (hf1 q)
  have hαpos : 0 < α := by linarith [h.half_alpha]
  have ha : 0 ≤ α ^ spinNu n 1 := Real.rpow_nonneg hαpos.le _
  have ha' : α ^ spinNu n 1 ≤ 1 :=
    Real.rpow_le_one hαpos.le h.alpha_le (CostAngleChord.degree_one_exponent hn).1
  have haa : α ≤ α ^ spinNu n 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hαpos h.alpha_le
      (CostAngleChord.degree_one_exponent hn).2
  have hrad := radius_moment hp h.eps_pos h.eps_le h.C_nonneg ha ha' e v u X Y h.parent
    h.v_meas h.X_meas h.nesting h.X_error h.Y_error h.parent_error
  have hm := denom_radius_moment hρ (mul_nonneg hc h.eps_pos.le) (hα.trans haa) hf hrad
  have hε₀ := h.eps_pos.le
  have hC : C ≤ 2*C+C^2 := by nlinarith [h.C_nonneg, sq_nonneg C]
  have hcont : Continuous (mobDenom ρ c b) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using denom_lipschitz hρ c b x y
  exact ⟨h.half_alpha, h.alpha_le, h.small_alpha.trans (by gcongr), h.eps_pos, h.eps_le,
    by positivity [h.C_nonneg], h.parent, h.child, fun q => by linarith [(hden q).1],
    fun q => (hden q).2, h.e_meas, h.v_meas, h.u_meas, h.z_meas, hcont.measurable.comp hf,
    h.tensor.mono (by gcongr), hm, h.parent_error.mono (by gcongr),
    fun i => (h.child_error i).mono (by gcongr), fun i => (h.chord_two i).mono (by gcongr),
    fun i => (h.chord_four i).mono (by gcongr)⟩

end

end SigmaModel.MobProjectionGramAux
