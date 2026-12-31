module

public import SigmaModel.Statements.Pred.Lift
public import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Tools.Kernels.Folding
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! CutStripEntries, Fourier inversion and periodization, P2:L2384, L2400–2402,
L2987–2991 and L3240. -/

public section

open scoped ENNReal

namespace SigmaModel

open SigmaModel.Pred FreeStep

private theorem size_eq_step (x : Lattice) : (∑ i : Fin 2, |(x i : ℝ)|) =
    (stepNorm x : ℝ) := by
  simp [stepNorm, Fin.sum_univ_two, Nat.cast_natAbs, Int.cast_abs]

private theorem strip_coeff {h rate : ℝ} (hr : 0 < rate) (hrh : rate < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Lattice → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, κ (-x) = κ x) →
      Summable (fun x => |κ x| * Real.exp (h * stepNorm x)) →
      driftStripNorm κ h ≤ ENNReal.ofReal B →
      (∀ x, |κ x| ≤ B * Real.exp (-rate * stepNorm x)) ∧
      Summable (fun x => Real.exp (rate * stepNorm x) * |κ x|) ∧
      (∑' x, Real.exp (rate * stepNorm x) * |κ x|) ≤ C * B := by
  obtain ⟨C, hC, hd⟩ := Bg.StripCoefficientDecay.proof h rate hr.le hrh
  refine ⟨C, hC, ?_⟩
  intro κ B hB he hs hb
  obtain ⟨_, hw, heq, hc⟩ := DriftSchur.stripKernel (hr.trans hrh)
    (by simpa only [latticeSize, size_eq_step] using hs) he
  have hf : Bg.StripSymbol h B (waveSymbol κ) := by
    refine ⟨hw.1, hw.2.1, fun p hp => ?_⟩
    rw [heq p hp, ← ENNReal.ofReal_le_ofReal_iff hB]
    exact (le_iSup₂_of_le p hp le_rfl).trans hb
  obtain ⟨he', hm, hsum⟩ := hd B hB (waveSymbol κ) hf
  change Bg.planeCoeff (fun q => waveSymbol κ (realMomentum q)) = _ at hc
  simp only [hc, Complex.norm_real, Real.norm_eq_abs] at he' hm hsum
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simpa only [size_eq_step] using he' x rate hr.le hrh
  · simpa only [size_eq_step] using hm
  · simpa only [size_eq_step] using hsum

private theorem fold_entry {R : ℕ} [NeZero R] {κ : Lattice → ℝ} {rate M : ℝ}
    (hr : 0 ≤ rate) (hs : Summable (fun x => Real.exp (rate * stepNorm x) * |κ x|))
    (hm : (∑' x, Real.exp (rate * stepNorm x) * |κ x|) ≤ M) (x y : Site R R) :
    |planeFold R (convKer κ) x y| ≤ M * Real.exp (-rate * siteDist x y) := by
  let T := Periods.square R R
  let e := Equiv.subRight (T.lift x)
  have hrow : Summable (fun z => Real.exp (rate * stepNorm (z - T.lift x)) *
      ‖convKer κ (T.lift x) z‖) ∧
      (∑' z, Real.exp (rate * stepNorm (z - T.lift x)) *
        ‖convKer κ (T.lift x) z‖) ≤ M := by
    simpa only [convKer, Real.norm_eq_abs, e, Equiv.subRight_apply, Function.comp_def]
      using And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hm)
  have hd (z : Lattice) : rate * (siteDist x (T.proj z) : ℝ) ≤
      rate * (stepNorm (z - T.lift x) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hr
    exact_mod_cast Bg.PathGeometry.dist_le_of_reduce x (T.proj z) (z - T.lift x)
      (show T.proj (z - T.lift x) = T.proj z - x by rw [map_sub, T.proj_lift])
  obtain ⟨hs', hm'⟩ := Tools.fold_weighted_row_bound T.lift T.proj (convKer κ)
    (fun a b => stepNorm (b - a)) (fun a b => siteDist a b) x hd hrow
  have hy := (hs'.le_tsum y (fun z _ => by positivity)).trans hm'
  change Real.exp (rate * siteDist x y) * |planeFold R (convKer κ) x y| ≤ M at hy
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_comm _ _).le.trans hy

theorem CutStripEntries.proof : CutStripEntries.Stmt := by
  intro h rate hr hrh
  obtain ⟨C, hC, hc⟩ := strip_coeff hr hrh
  refine ⟨max 1 C, by positivity, ?_⟩
  intro κ B hB he hs hb
  obtain ⟨hd, hm, hsum⟩ := hc κ B hB he hs hb
  refine ⟨fun x => (hd x).trans ?_, ?_⟩
  · calc
      B * Real.exp (-rate * stepNorm x) =
          1 * B * Real.exp (-rate * stepNorm x) := by rw [one_mul]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · intro R _ _ x y
    exact (fold_entry hr.le hm hsum x y).trans (by
      gcongr
      exact le_max_right _ _)

end SigmaModel
