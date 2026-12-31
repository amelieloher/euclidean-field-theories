module

public import SigmaModel.Statements.Stiff.InverseAssembly
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Euclid.Inverse.Exists
public import SigmaModel.Proofs.Euclid.Weighted.Inverse

/-!
# ConditionalInverse: Hessian range and the weak inverse
P2:L2507–2509 and P2:L2566–2569.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact

/-- The conditional Hessian envelope in the graph metric of the fine torus. -/
theorem range_graph {g : Grid} {d : ℕ} {a B : ℝ}
    {W : EuclidCoords g.X d → ℝ} (ha : 0 < a) (hL : 0 < g.L) (hB : 0 ≤ B)
    (hW : ConditionalRange a B W) :
    letI := CompactMinimumTools.siteMetric g.fine
    ∃ H, EuclidRange W H (a / g.L) B := by
  let _ := CompactMinimumTools.siteMetric g.fine
  obtain ⟨H, hH, hnorm, hsum⟩ := hW
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
  refine ⟨H, div_pos ha hLr, hB, hH, ?_, ?_⟩
  · intro z x y v w
    exact hnorm z x y (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  · intro x
    refine le_trans ?_ (hsum x)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _
    change (siteDist x y : ℝ)^2 * Real.exp (a / g.L * siteDist x y) * H x y =
      H x y * (siteDist x y : ℝ)^2 * Real.exp (a * siteDist x y / g.L)
    rw [div_mul_eq_mul_div]
    ac_rfl

/-- Uniform inverse constants for a positive mass of order the inverse square of the side. -/
theorem inverse_graph {g : Grid} {d : ℕ} {a B c r C b : ℝ}
    {W : EuclidCoords g.X d → ℝ} (hL : 0 < g.L)
    (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 < b)
    (hr : r ≤ a) (hs : r ≤ Real.sqrt (c / (2 * (B + 1)))) (hC : 2 / c ≤ C)
    (hW : EuclidPotential W (c / (g.L : ℝ)^2))
    (hR : ConditionalRange a B W) (hμ : MeasureTheory.IsProbabilityMeasure (euclidLaw b W)) :
    ConditionalInverseBound b r C W := by
  let _ := CompactMinimumTools.siteMetric g.fine
  obtain ⟨H, hH⟩ := range_graph ha hL hB hR
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
  have hsqrt :
      Real.sqrt (c / (g.L : ℝ)^2 / (2 * (B + 1))) =
        Real.sqrt (c / (2 * (B + 1))) / g.L := by
    rw [div_right_comm, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hLr.le]
  have hr' : r / g.L ≤ euclidRate (c / (g.L : ℝ)^2) (a / g.L) B := by
    rw [euclidRate, hsqrt]
    exact le_min (div_le_div_of_nonneg_right hr hLr.le) (div_le_div_of_nonneg_right hs hLr.le)
  have hC' : 2 / (c / (g.L : ℝ)^2) ≤ C * (g.L : ℝ)^2 := by
    rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  exact conditionalInverseBound_of EuclidInverseExists.proof EuclidWeightedInverse.proof
    W H b _ _ B r C hb hW hH hμ (fun _ _ => rfl) hL hr' hC'

/-- Decreasing the fine range exponent and increasing the envelope bound. -/
theorem range_mono {g : Grid} {d : ℕ} {a a' B B' : ℝ}
    {W : EuclidCoords g.X d → ℝ} (ha : a' ≤ a) (hB : B ≤ B')
    (h : ConditionalRange a B W) : ConditionalRange a' B' W := by
  obtain ⟨H, hH, hnorm, hsum⟩ := h
  refine ⟨H, hH, hnorm, fun x => le_trans ?_ ((hsum x).trans hB)⟩
  apply Finset.sum_le_sum
  intro y _
  have hL : 0 ≤ (g.L : ℝ) := by positivity
  have hd : 0 ≤ (siteDist x y : ℝ) := by positivity
  have hmul : 0 ≤ H x y * (siteDist x y : ℝ)^2 := mul_nonneg (hH x y).1 (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hmul
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hd) hL

/-- Decreasing the reported mass leaves the same regular Gibbs law. -/
theorem potential_mass_mono {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {W : EuclidCoords ι d → ℝ} {γ γ' : ℝ}
    (hγ : 0 < γ') (hle : γ' ≤ γ) (hW : EuclidPotential W γ) : EuclidPotential W γ' :=
  ⟨hγ, hW.2.1, fun z v => (mul_le_mul_of_nonneg_right hle (by positivity)).trans (hW.2.2.1 z v),
    hW.2.2.2⟩

/-- Choose the target rate and prefactor before the side length and the potential. -/
theorem uniform_inverse_constants {a c B : ℝ} (ha : 0 < a) (hc : 0 < c) (hB : 0 < B) :
    ∃ r C : ℝ, 0 < r ∧ 2*r ≤ a ∧ 0 < C ∧
      ∀ {g : Grid} {d : ℕ} {W : EuclidCoords g.X d → ℝ} {b : ℝ},
        0 < g.L → 0 < b → EuclidPotential W (c/(g.L : ℝ)^2) →
        ConditionalRange c B W → MeasureTheory.IsProbabilityMeasure (euclidLaw b W) →
        EuclidPotential W (r/(g.L : ℝ)^2) ∧ ConditionalRange r C W ∧
          ConditionalInverseBound b r C W := by
  let q := Real.sqrt (c / (2 * (B + 1)))
  let r := min (a/2) (min c (q/2))
  let C := max B (2/c)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := lt_min (by linarith) (lt_min hc (by linarith))
  have hrc : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : r ≤ q := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have hra : r ≤ a/2 := min_le_left _ _
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨r, C, hr, by linarith, hC, ?_⟩
  intro g d W b hL hb hW hR hμ
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
  exact ⟨potential_mass_mono (div_pos hr (sq_pos_of_pos hLr))
      (div_le_div_of_nonneg_right hrc (sq_nonneg _)) hW,
    range_mono hrc (le_max_left _ _) hR,
    inverse_graph hL hc hB.le hb hrc hrq (le_max_right _ _) hW hR hμ⟩

end SigmaModel.ConditionalInverse
