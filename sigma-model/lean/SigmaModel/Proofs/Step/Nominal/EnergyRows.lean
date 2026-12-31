module

public import SigmaModel.Proofs.Step.Nominal.EnergyJets
public import SigmaModel.Proofs.Count.TransferCover.AnchorWeight
public import SigmaModel.Proofs.Count.TransferCover.QuadraticDifference
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load

/-! Weighted absolute sums of the energy squares (L2070–L2074, L2092). -/

public section

namespace SigmaModel.Nominal

open Classical LocSiteSums ObsLoads

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem anchor_weight_nonneg (Y : Lattice) (e : EdgeOf Lattice) :
    0 ≤ coarseEndWeight Periods.plane e Y := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

private theorem anchor_near (Y : Lattice) (e : EdgeOf Lattice)
    (h : coarseEndWeight Periods.plane e Y ≠ 0) : stepNorm (e.1 - Y) ≤ 1 := by
  by_cases h₁ : e.1 = Y
  · simp [h₁, stepNorm]
  · have h₂ : Periods.plane.tip e = Y := by
      by_contra h₂
      exact h (by simp [coarseEndWeight, h₁, h₂])
    change e.1 + unitStep e.2 = Y at h₂
    rw [← h₂, show e.1 - (e.1 + unitStep e.2) = -unitStep e.2 by abel,
      stepNorm_neg, stepNorm_unit]

private theorem radius_bound (Y : Lattice) (l : EnergyLabel)
    (h : coarseEndWeight Periods.plane l.1 Y ≠ 0) :
    (polyRadius (energyDisplacements Y l) : ℝ) ≤
      8 + 4*(euclNorm (l.1.1 - l.2.1.1) + euclNorm (l.1.1 - l.2.2.1)) := by
  have he := anchor_near Y l.1 h
  have h₁ (f : EdgeOf Lattice) : stepNorm (f.1-Y) ≤ stepNorm (f.1-l.1.1) + 1 := by
    rw [show f.1-Y = (f.1-l.1.1)+(l.1.1-Y) by abel]
    exact (stepNorm_add_le _ _).trans (Nat.add_le_add_left he _)
  have h₂ (f : EdgeOf Lattice) :
      stepNorm (f.1+unitStep f.2-Y) ≤ stepNorm (f.1-l.1.1) + 2 := by
    rw [show f.1+unitStep f.2-Y = (f.1-Y)+unitStep f.2 by abel]
    have hh := h₁ f
    exact (stepNorm_add_le _ _).trans (by rw [stepNorm_unit]; omega)
  have hrad : polyRadius (energyDisplacements Y l) ≤
      8 + 2*(stepNorm (l.2.1.1-l.1.1)+stepNorm (l.2.2.1-l.1.1)) := by
    simp only [polyRadius, Fin.sum_univ_two, energyDisplacements, Matrix.cons_val_zero,
      Matrix.cons_val_one, toLattice_toPlane]
    have := h₁ l.2.1
    have := h₁ l.2.2
    have := h₂ l.2.1
    have := h₂ l.2.2
    omega
  have hrad' : (polyRadius (energyDisplacements Y l) : ℝ) ≤
      8 + 2*((stepNorm (l.2.1.1-l.1.1) : ℝ)+(stepNorm (l.2.2.1-l.1.1) : ℝ)) := by
    exact_mod_cast hrad
  have h₁ := ExpPolynomialTerms.norm_le_two_eucl (l.2.1.1-l.1.1)
  have h₂ := ExpPolynomialTerms.norm_le_two_eucl (l.2.2.1-l.1.1)
  rw [show l.2.1.1-l.1.1 = -(l.1.1-l.2.1.1) by abel, ObsTorus.euclNorm_neg] at h₁
  rw [show l.2.2.1-l.1.1 = -(l.1.1-l.2.2.1) by abel, ObsTorus.euclNorm_neg] at h₂
  rw [stepNorm_neg] at h₁ h₂
  rw [show l.2.1.1-l.1.1 = -(l.1.1-l.2.1.1) by abel,
    show l.2.2.1-l.1.1 = -(l.1.1-l.2.2.1) by abel,
    stepNorm_neg, stepNorm_neg] at hrad'
  linarith

@[expose] noncomputable def energyMass (c : ℝ) (Y : Lattice) (l : EnergyLabel) : ℝ :=
  |energyCoeff R Y l| * Real.exp (c*polyRadius (energyDisplacements Y l)/4)

private theorem mass_le (c : ℝ) (hc : 0 ≤ c) (Y : Lattice) (l : EnergyLabel) :
    energyMass R c Y l ≤ Real.exp (2*c) * coarseEndWeight Periods.plane l.1 Y *
      ((if l.2.1 = l.1 ∧ l.2.2 = l.1 then |R.geom.c₀| else 0) +
        (Real.exp (c * euclNorm (l.1.1-l.2.1.1)) *
          |R.geom.edge R.lvl (toPlane (l.2.1.1-l.1.1)) l.1.2 l.2.1.2|) *
        (Real.exp (c * euclNorm (l.1.1-l.2.2.1)) *
          |R.geom.edge R.lvl (toPlane (l.2.2.1-l.1.1)) l.1.2 l.2.2.2|)) := by
  by_cases h : coarseEndWeight Periods.plane l.1 Y = 0
  · simp [energyMass, energyCoeff, h]
  have hr := radius_bound Y l h
  have hexp : Real.exp (c*polyRadius (energyDisplacements Y l)/4) ≤
      Real.exp (2*c) * (Real.exp (c*euclNorm (l.1.1-l.2.1.1)) *
        Real.exp (c*euclNorm (l.1.1-l.2.2.1))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr hc]
  have hw := anchor_weight_nonneg Y l.1
  let w := coarseEndWeight Periods.plane l.1 Y
  let a := R.geom.edge R.lvl (toPlane (l.2.1.1-l.1.1)) l.1.2 l.2.1.2
  let b := R.geom.edge R.lvl (toPlane (l.2.2.1-l.1.1)) l.1.2 l.2.2.2
  let δ := if l.2.1 = l.1 ∧ l.2.2 = l.1 then R.geom.c₀ else 0
  let E := Real.exp (2*c) * (Real.exp (c*euclNorm (l.1.1-l.2.1.1)) *
      Real.exp (c*euclNorm (l.1.1-l.2.2.1)))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  change |w/2*(δ+a*b)| * Real.exp (c*polyRadius (energyDisplacements Y l)/4) ≤ _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ w/2 by positivity)]
  calc
    _ ≤ w/2*(|δ| + |a| * |b|)*E := by
      rw [← abs_mul a b]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
        hexp (by positivity) (by positivity)
    _ ≤ w*(|δ| + |a| * |b|)*E := by
      gcongr
      dsimp [w]
      linarith
    _ = _ := by
      by_cases hh : l.2.1 = l.1 ∧ l.2.2 = l.1
      · simp only [δ, hh, E, w, a, b, sub_self]
        simp [euclNorm]
        ring
      · simp only [δ, hh, ite_false, abs_zero, zero_add, E, w, a, b]
        ring

/-- Absolute energy coefficients retain an exponential moment of their graph radius. -/
theorem energy_mass_bound {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hrows : ∀ (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)), ∑ f ∈ S,
      Real.exp (c * euclNorm (e.1-f.1)) *
        |R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2| ≤ B) (Y : Lattice) :
    Summable (energyMass R c Y) ∧
      ∑' l, energyMass R c Y l ≤ 4 * Real.exp (2*c) * (|R.geom.c₀| + B^2) := by
  let w (e : EdgeOf Lattice) := coarseEndWeight Periods.plane e Y
  let a (e f : EdgeOf Lattice) := Real.exp (c * euclNorm (e.1-f.1)) *
      |R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2|
  have ha0 e f : 0 ≤ a e f := by dsimp [a]; positivity
  have ha e : Summable (a e) := summable_of_sum_le (ha0 e) (hrows e)
  have hab e : ∑' f, a e f ≤ B := (ha e).tsum_le_of_sum_le (hrows e)
  let F (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) := a e p.1 * a e p.2
  let G (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    if p.1 = e ∧ p.2 = e then |R.geom.c₀| else 0
  have hF0 e p : 0 ≤ F e p := by dsimp [F]; positivity
  have hG0 e p : 0 ≤ G e p := by dsimp [G]; split_ifs <;> positivity
  have hF e : Summable (F e) := (ha e).mul_of_nonneg (ha e) (ha0 e) (ha0 e)
  have hFB e : ∑' p, F e p ≤ B^2 := by
    rw [(hF e).tsum_prod]
    simp only [F, (ha e).tsum_mul_left, (ha e).tsum_mul_right, pow_two]
    exact mul_le_mul (hab e) (hab e) (tsum_nonneg (ha0 e)) hB
  have hG e : HasSum (G e) |R.geom.c₀| := by
    have he : G e = fun p => if p = (e,e) then |R.geom.c₀| else 0 := by
      funext p
      simp [G, Prod.ext_iff]
    rw [he]
    exact hasSum_ite_eq _ _
  have hw := coarseEndWeight_row_bound Periods.plane Y
  obtain ⟨hs, hsum⟩ := tsum_weighted_rows_le w (fun e p => G e p + F e p)
    hw.1 (anchor_weight_nonneg Y) (fun e p => add_nonneg (hG0 e p) (hF0 e p))
    (fun e => (hG e).summable.add (hF e)) (|R.geom.c₀|+B^2) (by positivity) (by
      intro e
      rw [Summable.tsum_add (hG e).summable (hF e), (hG e).tsum_eq]
      gcongr
      exact hFB e)
  have hS := hs.mul_left (Real.exp (2*c))
  have hle (l : EnergyLabel) :
      energyMass R c Y l ≤ Real.exp (2*c) * (w l.1 * (G l.1 l.2 + F l.1 l.2)) := by
    simpa [w, G, F, a, mul_assoc] using mass_le R c hc Y l
  have hsum' : Summable (energyMass R c Y) := hS.of_nonneg_of_le
    (fun l => by unfold energyMass; positivity) hle
  refine ⟨hsum', (hsum'.tsum_le_tsum hle hS).trans ?_⟩
  rw [hs.tsum_mul_left]
  calc
    _ ≤ Real.exp (2*c) * ((∑' e, w e) * (|R.geom.c₀|+B^2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [mul_comm (4 : ℝ) (Real.exp (2*c)), mul_assoc]
      gcongr
      exact hw.2

end SigmaModel.Nominal


