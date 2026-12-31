module

public import SigmaModel.Statements.Spin.Planar
import SigmaModel.Proofs.Loc.LogDetCorrection.Integrability
import SigmaModel.Proofs.Obs.Fold.LaplaceForm
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integrability and the planar remainder

`SpinMinusIntegrable` (L3647–L3650) and `SpinPlanarRemainder` (L3789–L3794).
Zero mass allows subtraction of a constant phase. Ellipticity then bounds the energy
integrand by the square of the first absolute moment.
-/

public section

namespace SigmaModel

open MeasureTheory

namespace SpinPlanar

theorem wave_eq (p : Fin 2 → ℝ) (x : Lattice) :
    Bg.latticeWave (fun i => (p i : ℂ)) x =
      Complex.exp (Complex.I * ((∑ i, p i * (x i : ℝ) : ℝ) : ℂ)) := by
  unfold Bg.latticeWave
  push_cast
  rfl

theorem wave_norm (p : Fin 2 → ℝ) (x : Lattice) :
    ‖Bg.latticeWave (fun i => (p i : ℂ)) x‖ = 1 := by
  rw [wave_eq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem wave_add (p : Fin 2 → ℝ) (x y : Lattice) :
    Bg.latticeWave (fun i => (p i : ℂ)) (x + y) =
      Bg.latticeWave (fun i => (p i : ℂ)) x *
        Bg.latticeWave (fun i => (p i : ℂ)) y := by
  simp only [Bg.latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

private theorem coord_le_euclNorm (x : Lattice) (i : Fin 2) :
    |(x i : ℝ)| ≤ euclNorm x := by
  unfold euclNorm
  apply Real.abs_le_sqrt
  fin_cases i
  · change (x 0 : ℝ) ^ 2 ≤ (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2
    linarith only [sq_nonneg (x 1 : ℝ)]
  · change (x 1 : ℝ) ^ 2 ≤ (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2
    linarith only [sq_nonneg (x 0 : ℝ)]

private theorem wave_sub_one_le (p : Fin 2 → ℝ) (x : Lattice) :
    ‖Bg.latticeWave (fun i => (p i : ℂ)) x - 1‖ ≤ 2 * ‖p‖ * euclNorm x := by
  rw [wave_eq]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  refine (norm_sum_le _ _).trans ?_
  rw [show 2 * ‖p‖ * euclNorm x = ∑ _ : Fin 2, ‖p‖ * euclNorm x by
    simp; ring]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Real.norm_eq_abs (x i : ℝ)]
  exact mul_le_mul (norm_le_pi_norm p i) (coord_le_euclNorm x i) (abs_nonneg _)
    (norm_nonneg _)

theorem wave_continuous (x : Lattice) :
    Continuous (fun p : Fin 2 → ℝ => Bg.latticeWave (fun i => (p i : ℂ)) x) := by
  simp only [wave_eq]
  fun_prop

theorem row_fourier_continuous {u : Lattice → ℂ} (hu : Summable fun y => ‖u y‖) :
    Continuous (spinRowFourier u) := by
  unfold spinRowFourier
  simp only [← Complex.ofReal_neg]
  refine continuous_tsum (fun y => continuous_const.mul
    ((wave_continuous y).comp continuous_neg)) hu fun y p => ?_
  rw [norm_mul, wave_norm, mul_one]

theorem row_fourier_le {u : Lattice → ℂ} {o : Lattice} {A : ℝ}
    (hu : Summable fun y => ‖u y‖) (hzero : HasSum u 0)
    (hm : ∀ s : Finset Lattice, ∑ y ∈ s, euclNorm (y - o) * ‖u y‖ ≤ A)
    (p : Fin 2 → ℝ) : ‖spinRowFourier u p‖ ≤ 2 * ‖p‖ * A := by
  let w := Bg.latticeWave (fun i => ((-p) i : ℂ))
  have hw (y : Lattice) : ‖w y‖ = 1 := wave_norm (-p) y
  have hd (y : Lattice) : ‖w y - w o‖ ≤ 2 * ‖p‖ * euclNorm (y - o) := by
    have he : w y = w (y - o) * w o := by
      unfold w
      rw [← wave_add (-p), sub_add_cancel]
    rw [he, ← sub_one_mul, norm_mul, hw, mul_one]
    simpa only [norm_neg, w] using wave_sub_one_le (-p) (y - o)
  have hs := summable_of_sum_le (fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (u y))) hm
  have hb := Real.tsum_le_of_sum_le
    (fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (u y))) hm
  have hdom (y : Lattice) :
      ‖u y * (w y - w o)‖ ≤ (2 * ‖p‖) * (euclNorm (y - o) * ‖u y‖) := by
    rw [norm_mul, ← mul_assoc, mul_comm (2 * ‖p‖ * euclNorm (y - o))]
    exact mul_le_mul_of_nonneg_left (hd y) (norm_nonneg _)
  have hs' := (hs.mul_left (2 * ‖p‖)).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hfour : spinRowFourier u p = ∑' y, u y * (w y - w o) := by
    have hw' : Summable (fun y => u y * w y) := by
      apply Summable.of_norm
      simpa only [norm_mul, hw, mul_one] using hu
    simp only [spinRowFourier, ← Complex.ofReal_neg]
    change (∑' y, u y * w y) = ∑' y, u y * (w y - w o)
    simp only [mul_sub, hw'.tsum_sub (hzero.summable.mul_right _), tsum_mul_right,
      hzero.tsum_eq, zero_mul, sub_zero]
  rw [hfour]
  exact (norm_tsum_le_tsum_norm hs').trans
    ((hs'.tsum_le_tsum hdom (hs.mul_left _)).trans (by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hb (by positivity)))

theorem cube_momentum_bound {u : Fin 2 → ℝ} (hu : u ∈ Bg.unitMomentumCube) (i : Fin 2) :
    |2 * Real.pi * u i| ≤ Real.pi := by
  have hi : |u i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1 i], hu.2 i⟩
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ (2 * Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

private theorem energy_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {u : Lattice → ℂ} {o : Lattice} {A : ℝ}
    (hu : Summable fun y => ‖u y‖) (hz : HasSum u 0)
    (hm : ∀ s : Finset Lattice, ∑ y ∈ s, euclNorm (y - o) * ‖u y‖ ≤ A)
    {q : Fin 2 → ℝ} (hq : q ∈ Bg.unitMomentumCube) :
    ‖spinFourierEnergy (formSymbol κ) (spinRowFourier u) q‖ ≤
      (4 / (F.lower * (4 / Real.pi ^ 2))) * A ^ 2 := by
  let p : Fin 2 → ℝ := fun i => 2 * Real.pi * q i
  let d := F.lower * (4 / Real.pi ^ 2)
  have hd : 0 < d := mul_pos F.lower_pos (by positivity)
  have hlo : d * ‖p‖ ^ 2 ≤ formSymbol κ p := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (LocLogDetCorrectionAnalysis.latticeSymbol_norm_lower p (cube_momentum_bound hq))
      F.lower_pos.le).trans (hκ.elliptic p (cube_momentum_bound hq)).1
  change ‖‖spinRowFourier u p‖ ^ 2 / formSymbol κ p‖ ≤ 4 / d * A ^ 2
  by_cases hk : formSymbol κ p = 0
  · rw [hk, div_zero, norm_zero]
    positivity
  have hpos : 0 < formSymbol κ p :=
    lt_of_le_of_ne ((by positivity : 0 ≤ d * ‖p‖ ^ 2).trans hlo) (Ne.symm hk)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), div_le_iff₀ hpos]
  calc
    _ ≤ (2 * ‖p‖ * A) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (row_fourier_le hu hz hm p) 2
    _ = (4 / d * A ^ 2) * (d * ‖p‖ ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

theorem row_fourier_finsupp (c : Lattice →₀ ℂ) :
    spinRowFourier c = spinFourier c := by
  classical
  funext p
  rw [spinRowFourier, spinFourier, Finsupp.sum]
  exact tsum_eq_sum fun y hy => by rw [Finsupp.notMem_support_iff.mp hy, zero_mul]

theorem finsupp_row_data (c : Lattice →₀ ℂ) (hc : c.sum (fun _ a => a) = 0) :
    Summable (fun y => ‖c y‖) ∧ HasSum (fun y => c y) 0 ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s : Finset Lattice, ∑ y ∈ s, euclNorm y * ‖c y‖ ≤ A := by
  classical
  have hz (y : Lattice) (hy : y ∉ c.support) : c y = 0 :=
    Finsupp.notMem_support_iff.mp hy
  refine ⟨summable_of_ne_finset_zero (s := c.support) (fun y hy => by rw [hz y hy, norm_zero]),
    ?_, ∑ y ∈ c.support, euclNorm y * ‖c y‖,
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), fun s => ?_⟩
  · rw [← hc, Finsupp.sum]
    exact hasSum_sum_of_ne_finset_zero hz
  · calc
      _ = ∑ y ∈ s ∩ c.support, euclNorm y * ‖c y‖ := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun y hy hy' => ?_
        rw [hz y (fun h => hy' (Finset.mem_inter.mpr ⟨hy, h⟩)), norm_zero, mul_zero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

end SpinPlanar

open SpinPlanar

theorem SpinPlanarRemainder.proof : SpinPlanarRemainder.Stmt := by
  intro F
  let C := 4 / (F.lower * (4 / Real.pi ^ 2))
  have hC : 0 ≤ C := by have := F.lower_pos; positivity
  refine ⟨C, hC, fun κ hκ o u A _ hu hz hm => ?_⟩
  intro f
  have hf : Measurable f := by
    have hφ := row_fourier_continuous hu
    have hK := LocLogDetCorrectionAnalysis.formSymbol_continuous hκ
    unfold f spinFourierEnergy
    fun_prop
  have hb (p : Fin 2 → ℝ) (hp : p ∈ Bg.unitMomentumCube) : ‖f p‖ ≤ C * A ^ 2 :=
    energy_bound hκ hu hz hm hp
  have hM : IntegrableOn (fun _ : Fin 2 → ℝ => C * A ^ 2) Bg.unitMomentumCube :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hfi : IntegrableOn f Bg.unitMomentumCube := hM.mono' hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hb))
  refine ⟨hfi, (setIntegral_mono_on hfi hM measurableSet_Icc
    (fun p hp => (le_abs_self _).trans (hb p hp))).trans_eq ?_⟩
  have hvol : volume Bg.unitMomentumCube = 1 := by
    norm_num [Bg.unitMomentumCube, Real.volume_Icc_pi]
  rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul]

theorem SpinMinusIntegrable.proof : SpinMinusIntegrable.Stmt := by
  intro c hc
  obtain ⟨F, hF⟩ := LaplaceForm.proof.1
  obtain ⟨hu, hz, A, hA, hm⟩ := finsupp_row_data c hc
  obtain ⟨C, _, hC⟩ := SpinPlanarRemainder.proof F
  have hi := (hC laplaceForm hF 0 c A hA hu hz (by simpa only [sub_zero] using hm)).1
  rwa [row_fourier_finsupp c, funext LaplaceForm.proof.2] at hi


end SigmaModel
