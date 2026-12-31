module

public import SigmaModel.Proofs.Step.Taylor.EnergyEval

/-! Rescaling the two energy coefficients in ModelTaylor (L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- Quadratic energy of an arbitrary field, with the origin weights of the formal step. -/
@[expose] noncomputable def rowEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : FormalInput Lattice Lattice) (v : Lattice → E) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
    I.bondWeight 0 r * ‖∑' x, I.rows' r x • v x‖ ^ 2

/-- Rescaling a row-energy field scales its quadratic energy exactly. -/
theorem rowEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : FormalInput Lattice Lattice) (v : Lattice → E) (c : ℝ) :
    rowEnergy I (fun x => c • v x) = c ^ 2 * rowEnergy I v := by
  unfold rowEnergy
  have h (r : RowOf Lattice) :
      (∑' x, I.rows' r x • (c • v x)) = c • ∑' x, I.rows' r x • v x := by
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro x
    rw [smul_comm]
  simp only [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [mul_left_comm (I.bondWeight 0 _) (c ^ 2), ← Finset.mul_sum]
  ring

/-- The retained second and fourth energy terms are the energy of the tangent field and
the energy of its quadratic normal field. -/
theorem energy_scaled {n : ℕ} (I : FormalInput Lattice Lattice)
    (φ : Leg Lattice Lattice → Amb n) (v : Lattice → Amb n)
    {g R : ℝ} (hg : 0 < g) (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R)
    (hleg : ∀ x, φ (.out x) = g⁻¹ • v x)
    (hr : ∀ r, Summable fun x => |I.rows' r x|) (hm : ∀ r, ∑' x, I.rows' r x = 0) :
    g ^ 2 * (I.energyCoef 2).eval φ = rowEnergy I v ∧
      g ^ 4 * (I.energyCoef 4).eval φ =
        rowEnergy I (fun x => -‖v x‖ ^ 2 / 2 : Lattice → ℝ) := by
  obtain ⟨_, he₂, _, he₄⟩ := energy_eval φ hR hφ I hr hm
  constructor
  · rw [he₂]
    simp_rw [hleg]
    change g ^ 2 * rowEnergy I (fun x => g⁻¹ • v x) = _
    rw [rowEnergy_smul, inv_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg.ne'), one_mul]
  · rw [he₄]
    have hrow (r : RowOf Lattice) :
        (-1 / 2 : ℝ) * ∑' x, I.rows' r x * ‖φ (.out x)‖ ^ 2 =
          ∑' x, I.rows' r x • ((g⁻¹)^2 • (-‖v x‖ ^ 2 / 2 : ℝ)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro x
      rw [hleg x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg), mul_pow]
      simp only [smul_eq_mul]
      ring
    simp only [hrow]
    have he : (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
        I.bondWeight 0 r * (∑' x, I.rows' r x • ((g⁻¹)^2 • (-‖v x‖ ^ 2 / 2 : ℝ)))^2 =
        rowEnergy I (fun x => (g⁻¹)^2 • (-‖v x‖ ^ 2 / 2 : ℝ)) := by
      simp only [rowEnergy, Real.norm_eq_abs, sq_abs]
    rw [he]
    rw [rowEnergy_smul, ← pow_mul, inv_pow]
    norm_num
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg.ne'), one_mul]

end SigmaModel.ModelTaylorAux

