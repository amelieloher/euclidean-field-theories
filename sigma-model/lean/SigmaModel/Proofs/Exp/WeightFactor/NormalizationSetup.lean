module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartSetup
public import SigmaModel.Proofs.Exp.WeightFactor.MarkedLogJets

/-! # Uniform normalization inputs for the compulsory factor (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (p : PairParameters n G G')

/-- The plane normalization uses a finite set fixed before the input tolerance. -/
@[expose] noncomputable def referenceBudget : ℝ :=
  ∑ x ∈ p.ref.sites p.region,
    |((n:ℝ)-1)/2| * ((planeBall (p.ref.T.lift x) (3*p.ref.range+3)).card:ℝ)^2 *
      p.precK^2*p.precisionMod*(Real.pi/2)

@[expose] noncomputable def windowBudget : ℝ :=
  |((n:ℝ)-1)/2| * ((p.ref.free p.region p.marks).card:ℝ)^2 *
    p.precK^2*p.precisionMod*(Real.pi/2)

/-- The chart budget is monotone. -/
theorem Budget.mono {K K' : ℝ} (h : p.Budget K) (hle : K ≤ K') : p.Budget K' :=
  ⟨h.one.trans hle,h.root.trans hle,h.block.trans hle,h.strength.trans hle,
    h.covariance.trans hle,h.covarianceDiff.trans hle⟩

theorem normalization_budget_exists :
    ∃ K, p.Budget K ∧ p.referenceBudget ≤ K ∧ p.windowBudget ≤ K := by
  obtain ⟨K,hK⟩ := p.budget_exists
  let J := max K (max p.referenceBudget p.windowBudget)
  exact ⟨J,hK.mono (p := p) (le_max_left _ _),(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- A chart for the full compulsory logarithm. -/
@[expose] noncomputable def Data.normalizationChart (d : p.Data) {K : ℝ} (hK : p.Budget K)
    (hRef : p.referenceBudget ≤ K) (hWin : p.windowBudget ≤ K)
    (hPlane : IsWindowPrecision ((d.X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step d.X.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.X.range)
    (hPlane' : IsWindowPrecision ((d.Y.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step d.Y.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.Y.range)
    {j : ℕ} (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice)
    (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) :
    NormalizationChart p.ref p.region p.marks j K p.w p.u p.Kc p.Cl.A := by
  let c := d.chart (p := p) hK V q choice A hA
  have hprec : ∀ x y, |d.X.prec x y-d.Y.prec x y| ≤ p.precisionMod*(4*d.t) :=
    regular_precision_difference d.common p.valid p.rate_nonneg d.nonneg d.near
      d.regular d.regular'
  have hPM : 0 ≤ p.precisionMod := by unfold precisionMod; positivity [p.valid.B_pos]
  have ht : 0 ≤ d.t := d.nonneg
  have hT : d.Y.T = d.X.T := by rw [d.common.same]
  have hr : d.Y.range = d.X.range := by rw [d.common.same]; rfl
  have hD : IsWindowPrecision d.Y.prec d.X.T.dist p.precK⁻¹ p.precK p.precK⁻¹ d.X.range := by
    rw [← hT,← hr]; exact d.precision'
  have hD' : IsWindowPrecision ((d.Y.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step d.Y.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.X.range := by
    rw [← hr]; exact hPlane'
  have hc : 0 < p.precK⁻¹ := inv_pos.mpr (zero_lt_one.trans_le p.precK_one)
  have hmin : min p.precK⁻¹ 1 = p.precK⁻¹ :=
    min_eq_left (inv_le_one_of_one_le₀ p.precK_one)
  refine { toRegularChart := c, reference := ?_, window := ?_ }
  · intro x hx
    change |d.X.nuFree n (d.X.T.lift x)-d.Y.nuFree n (d.Y.T.lift x)| ≤ K*(4*d.t)
    rw [hT]
    have hPlaneD := plane_precision_difference (n := n) p.valid p.rate_nonneg d.nonneg
      d.regular d.regular' d.near
    have H := windowLog_difference hPlane hD' hc (by positivity) hPlaneD
      (planeBall (d.X.T.lift x) (3*d.X.range+3)) (d.X.T.lift x)
    have H' : |d.X.nuFree n (d.X.T.lift x)-d.Y.nuFree n (d.X.T.lift x)| ≤
        |((n:ℝ)-1)/2| *
          ((planeBall (d.X.T.lift x) (3*d.X.range+3)).card^2*
            ((min p.precK⁻¹ 1)⁻¹)^2*(p.precisionMod*(4*d.t))*(Real.pi/2)) := by
      unfold StepData.nuFree
      rw [hr,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
    clear H
    have H := H'
    rw [hmin,inv_inv,d.geometry.fine,d.geometry.range] at H
    rw [d.geometry.fine]
    refine H.trans ?_
    have hx' := Finset.single_le_sum (s := p.ref.sites p.region)
      (f := fun x => |((n:ℝ)-1)/2| *
        ((planeBall (p.ref.T.lift x) (3*p.ref.range+3)).card:ℝ)^2 *
        p.precK^2*p.precisionMod*(Real.pi/2)) (fun _ _ => by positivity [Real.pi_pos]) hx
    calc
      _ = (|((n:ℝ)-1)/2| * ((planeBall (p.ref.T.lift x) (3*p.ref.range+3)).card:ℝ)^2 *
        p.precK^2*p.precisionMod*(Real.pi/2))*(4*d.t) := by ring
      _ ≤ p.referenceBudget*(4*d.t) := mul_le_mul_of_nonneg_right hx' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hRef (by positivity)
  · intro x hx
    change |d.X.nu p.region p.marks x-d.Y.nu p.region p.marks x| ≤ K*(4*d.t)
    have H := nu_difference d.common hc (by positivity) d.precision hD hprec
      p.region p.marks x
    rw [hmin,inv_inv,d.geometry.free] at H
    refine H.trans ?_
    calc
      _ = p.windowBudget*(4*d.t) := by unfold windowBudget; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hWin (by positivity)

end SigmaModel.WeightFactor.PairParameters
