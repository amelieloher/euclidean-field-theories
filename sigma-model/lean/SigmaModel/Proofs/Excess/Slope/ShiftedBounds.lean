module

public import SigmaModel.Proofs.Excess.Slope.Family
public import SigmaModel.Proofs.Excess.Slope.Partition
public import SigmaModel.Proofs.Excess.Shift.ShiftedPower
public import SigmaModel.Defs.Count.Periods

/-! The shifted trace bounds for CountSlope (L7163–L7185).
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.CountSlopeAux

theorem shiftDet (t y w : ℕ) (ht : 0 < t) (hw : 0 < w) :
    (!![(t : ℤ), 0; (y : ℤ), (w : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
  simp [Matrix.det_fin_two, ht.ne', hw.ne']

/-- One temperature: the twisted trace has the three bounds and is a shifted partition function. -/
theorem shifted_bounds (hreal : CountRealTime.Stmt)
    {n : ℕ} (hn : 3 ≤ n) (D : CountFamily n) (p : ℝ → ℝ) {β : ℝ} (hβ : 0 < β)
    (hp : IsPressure n β (p β)) (y m : ℕ) (hy : 3 ≤ y) (hm : 1 ≤ m) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 2 < z.re} ∧
      (∀ z : ℂ, 2 < z.re → ‖F z‖ ≤ 1 + D.s β z.re (625 * m * y)) ∧
      (∀ t : ℕ, 3 ≤ t →
        ‖F t‖ ≤ Real.exp (D.g p β y (625 * m * t) - t * D.a p β (625 * m * y))) ∧
      (∀ (t : ℕ) (_ : 3 ≤ t) (_ : Finite
          (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)])),
        ‖F t‖ = Real.exp (Real.log (quotientPartition
          (Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)]) n β) -
          t * (D.a p β (625 * m * y) + (625 * m * y : ℕ) * p β))) := by
  have hw : 3 ≤ 625 * m * y := by nlinarith
  have : NeZero (625 * m * y) := ⟨by omega⟩
  let S := D β hβ (625 * m * y) hw
  obtain ⟨U, -, hdiff, hbd, hval⟩ := CountShiftedPower.proof n hn β hβ (625 * m * y) y hw S
  have hS : 0 < ‖S.operator‖ := S.norm_pos
  have hnorm (t : ℕ) (ht : 3 ≤ t) (hq : Finite
      (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)])) :
      ‖S.shiftedPower U t‖ = Real.exp (Real.log (quotientPartition
          (Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)]) n β) -
          t * (D.a p β (625 * m * y) + (625 * m * y : ℕ) * p β)) := by
    rw [hval t ht, famA D p hβ hw]
    have hZ := quotientPartition_pos
      (Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)]) (n := n) (by omega) β
    rw [Real.exp_sub, Real.exp_log hZ, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hZ.le, Real.norm_of_nonneg hS.le]
    congr 1
    rw [CountSpectrum.rate, sub_add_cancel, ← Real.log_pow, Real.exp_log (pow_pos hS _)]
  refine ⟨S.shiftedPower U, hdiff, fun z hz => ?_, fun t ht => ?_, hnorm⟩
  · rw [famS D hβ hw]
    exact (hbd z hz.le).2
  · have hq : Finite (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)]) :=
      countPeriodFinite _ (shiftDet t y _ (by omega) (by omega))
    have hq' : Finite (Bg.Lattice ⧸ Bg.periodLattice !![(y : ℤ), 0; t, (625 * m * t : ℕ)]) :=
      countPeriodFinite _ (shiftDet y t _ (by omega) (by positivity))
    have hw' : 3 ≤ 625 * m * t := by nlinarith
    have : NeZero (625 * m * t) := ⟨by omega⟩
    let S' := D β hβ (625 * m * t) hw'
    have hS' : 0 < ‖S'.operator‖ := S'.norm_pos
    obtain ⟨U', -, -, hbd', hval'⟩ := CountShiftedPower.proof n hn β hβ (625 * m * t) t hw' S'
    have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have h1 := (hbd' (y : ℂ) (by simpa using hy2)).2
    rw [hval' y hy, Complex.natCast_re] at h1
    have hZ := quotientPartition_pos
      (Bg.periodLattice !![(y : ℤ), 0; t, (625 * m * t : ℕ)]) (n := n) (by omega) β
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hZ.le, Real.norm_of_nonneg hS'.le,
      div_le_iff₀ (pow_pos hS' _)] at h1
    have hsame :
        quotientPartition (Bg.periodLattice !![(t : ℤ), 0; y, (625 * m * y : ℕ)]) n β =
        quotientPartition (Bg.periodLattice !![(y : ℤ), 0; t, (625 * m * t : ℕ)]) n β := by
      have e1 : (!![(t : ℤ), 0; y, ((625 * m : ℕ) : ℤ) * y] : Matrix (Fin 2) (Fin 2) ℤ) =
        !![(t : ℤ), 0; y, (625 * m * y : ℕ)] := by push_cast; rfl
      have e2 : (!![(y : ℤ), 0; t, ((625 * m : ℕ) : ℤ) * t] : Matrix (Fin 2) (Fin 2) ℤ) =
        !![(y : ℤ), 0; t, (625 * m * t : ℕ)] := by push_cast; rfl
      have h1 : Finite (Bg.Lattice ⧸
          Bg.periodLattice !![(t : ℤ), 0; y, ((625 * m : ℕ) : ℤ) * y]) := by rw [e1]; exact hq
      have h2 : Finite (Bg.Lattice ⧸
          Bg.periodLattice !![(y : ℤ), 0; t, ((625 * m : ℕ) : ℤ) * t]) := by rw [e2]; exact hq'
      have := quotientPartition_secondAxis t y (625 * m) n β
      rw [quotientPartition_eq (congrArg Bg.periodLattice e1.symm), this,
        quotientPartition_eq (congrArg Bg.periodLattice e2)]
    have hexc : 0 ≤ S'.excited y :=
      ((hreal n hn β (p β) hβ hp _ hw' S').2.1 y hy2).2.1
    rw [hnorm t ht hq, hsame]
    apply Real.exp_le_exp.mpr
    have h2 := Real.log_le_log hZ h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    rw [famG D p hβ hw', famA D p hβ hw, CountSpectrum.realExcess, CountSpectrum.rate,
      CountSpectrum.rate]
    push_cast at h2 ⊢
    linarith

end SigmaModel.CountSlopeAux
