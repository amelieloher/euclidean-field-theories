module

public import SigmaModel.Proofs.Exp.WindowDomain.Domain
public import SigmaModel.Proofs.Obs.Window.Walks
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Convergence of the restricted scalar window walks

`WindowWalkConvergence`, paper L1171–L1175, L1598–L1602 and L1616–L1620.
-/

public section

open Matrix MeasureTheory
open scoped Matrix

namespace SigmaModel
namespace ExpWindowDomain

private theorem windowInv_measurable {V : Type} [DecidableEq V]
    (A d : V → V → ℝ) (E : Finset V) (r : ℝ) (y x : V) :
    Measurable (fun v => windowInv A d E r v y x) := by
  let S := window d E r x
  by_cases h : y ∈ S ∧ x ∈ S
  · let i : S := ⟨y, h.1⟩
    let j : S := ⟨x, h.2⟩
    have hP : Continuous (ObsWindow.precision A S) := by
      unfold ObsWindow.precision
      fun_prop
    simp only [ObsWindow.windowInv_apply h.1 h.2, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    exact hP.matrix_det.measurable.inv.mul
      (show Continuous (fun v => ((ObsWindow.precision A S v).updateRow j
        (Pi.single i 1)).det) by fun_prop).measurable
  · simp only [ObsWindow.windowInv_zero h]
    exact measurable_const

private theorem windowCov_measurable {V : Type} [DecidableEq V]
    (A d : V → V → ℝ) (E : Finset V) (r : ℝ) (y x : V) :
    Measurable (fun v => windowCov A d E r v y x) :=
  ((windowInv_measurable A d E r y x).add (windowInv_measurable A d E r x y)).div_const _

private theorem windowDefect_measurable {V : Type} [DecidableEq V]
    (A d : V → V → ℝ) (E : Finset V) (r : ℝ) (y x : V) :
    Measurable (fun v => windowDefect A d E r v y x) := by
  classical
  by_cases h : y ∈ E ∧ x ∈ E
  · simp only [windowDefect, h]
    refine (Finset.measurable_sum _ fun z _ => ?_).sub measurable_const
    apply Measurable.mul _ (windowCov_measurable A d E r z x)
    by_cases hyz : y = z
    · simp only [hyz, ite_true]
      fun_prop
    · simpa only [hyz, ite_false, add_zero] using
        (measurable_const : Measurable fun _ : ℝ => A y z)
  · simp only [windowDefect, h, ite_false]
    exact measurable_const


private theorem absolute_walk_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C U : Matrix ι ι ℝ) {p q : ℝ} (hq : 0 ≤ q)
    (hC : ∀ i, ∑ j, |C i j| ≤ p) (hU : ∀ i, ∑ j, |U i j| ≤ q)
    (j : ℕ) (i : ι) : |(C * U ^ j) i i| ≤ p * q ^ j :=
  (ObsWindow.abs_mul_entry_le (fun _ _ => le_rfl) (ObsWindow.abs_pow_entry_le U j) i i).trans
    (ObsWindow.abs_walk_bound C U hq hC hU j i i)

private theorem resolvent_walk_summable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C U : ℝ → Matrix ι ι ℝ) {P q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hC : ∀ v ≥ 0, ∀ i, ∑ j, |C v i j| ≤ P / (1 + v))
    (hU : ∀ v ≥ 0, ∀ i, ∑ j, |U v i j| ≤ q / (1 + v))
    (hmC : Measurable C) (hmU : Measurable U) (i : ι) :
    let g := fun (j : ℕ) (v : ℝ) => (C v * (-U v) ^ (j + 1)) i i
    (∀ j, IntegrableOn (g j) (Set.Ioi 0)) ∧
      Summable (fun j => ∫ v in Set.Ioi (0 : ℝ), |g j v|) := by
  intro g
  let f := fun (j : ℕ) (v : ℝ) => P * q ^ (j + 1) * (1 + v ^ 2)⁻¹
  have hfg (j : ℕ) (v : ℝ) (hv : 0 < v) : |g j v| ≤ f j v := by
    have hden : 0 < 1 + v := by positivity
    have h := absolute_walk_le (C v) (-U v) (div_nonneg hq hden.le) (hC v hv.le)
      (fun i => by simpa only [Matrix.neg_apply, abs_neg] using hU v hv.le i) (j + 1) i
    refine h.trans ?_
    change _ ≤ P * q ^ (j + 1) * (1 + v ^ 2)⁻¹
    rw [div_pow, div_mul_div_comm, ← pow_succ', div_eq_mul_inv]
    have hP : 0 ≤ P := by
      have hh := (Finset.sum_nonneg fun j _ => abs_nonneg (C 0 i j)).trans (hC 0 le_rfl i)
      simpa using hh
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP (pow_nonneg hq _))
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    calc
      1 + v ^ 2 ≤ (1 + v) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + v) (by omega)
  have hf (j : ℕ) : IntegrableOn (f j) (Set.Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  have hm (j : ℕ) : Measurable (g j) := by
    have hu : Measurable (fun v => (-U v) ^ (j + 1)) :=
      (continuous_pow _).measurable.comp (continuous_neg.measurable.comp hmU)
    change Measurable (fun v => (C v * (-U v) ^ (j + 1)) i i)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ => hmC.eval_matrix.mul hu.eval_matrix
  have hle (j : ℕ) : ∀ᵐ v ∂volume.restrict (Set.Ioi 0), ‖g j v‖ ≤ f j v := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with v hv
    exact (Real.norm_eq_abs _).trans_le (hfg j v hv)
  have hgi (j : ℕ) : IntegrableOn (g j) (Set.Ioi 0) :=
    (hf j).mono' (hm j).aestronglyMeasurable (hle j)
  have hsum : Summable (fun j : ℕ => (P * (Real.pi / 2)) * q ^ (j + 1)) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one hq hq₁).mul_left (P * (Real.pi / 2) * q)
  refine ⟨hgi, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun j => ?_) hsum⟩
  calc
    ∫ v in Set.Ioi (0 : ℝ), |g j v| ≤ ∫ v in Set.Ioi (0 : ℝ), f j v := by
      simpa only [Real.norm_eq_abs] using integral_mono_ae (hgi j).norm (hf j) (hle j)
    _ = _ := by
      simp only [f, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      ring


private theorem scalar_walk_convergence {V : Type} [DecidableEq V] (S : Finset V)
    (C U : ℝ → V → V → ℝ) {P q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hC : ∀ v ≥ 0, ∀ i : S, ∑ j : S, |C v i j| ≤ P / (1 + v))
    (hU : ∀ v ≥ 0, ∀ i : S, ∑ j : S, |U v i j| ≤ q / (1 + v))
    (hmC : ∀ i j : S, Measurable (fun v => C v i j))
    (hmU : ∀ i j : S, Measurable (fun v => U v i j)) (x : S) :
    let g := fun (j : ℕ) (v : ℝ) => walkDiag S (C v) (fun i k => -U v i k) (j + 1) x
    (Summable fun j : ℕ => |walkDiag S kerOne (U 0) (j + 1) x|) ∧
      (∀ j, IntegrableOn (g j) (Set.Ioi 0)) ∧
      Summable (fun j => ∫ v in Set.Ioi (0 : ℝ), |g j v|) := by
  let Cm := fun v => Matrix.of (fun i j : S => C v i j)
  let Um := fun v => Matrix.of (fun i j : S => U v i j)
  have hone : (Matrix.of fun i j : S => kerOne (i : V) j) = 1 := by
    ext i j
    simp only [Matrix.of_apply, kerOne, Matrix.one_apply]
    split
    · rename_i h
      rw [ite_eq_left (Subtype.ext h)]
    · rename_i h
      rw [ite_eq_right (fun hij : i = j => h (congrArg Subtype.val hij))]
  dsimp only
  simp only [walkDiag, dite_eq_left x.property, hone, one_mul]
  change (Summable fun j : ℕ => |(Um 0 ^ (j + 1)) x x|) ∧
    (∀ j : ℕ, IntegrableOn (fun v => (Cm v * (-Um v) ^ (j + 1)) x x) (Set.Ioi 0)) ∧
    Summable (fun j : ℕ => ∫ v in Set.Ioi (0 : ℝ), |(Cm v * (-Um v) ^ (j + 1)) x x|)
  refine ⟨?_, resolvent_walk_summable Cm Um hq hq₁ hC hU
    (Matrix.measurable_iff.mpr hmC) (Matrix.measurable_iff.mpr hmU) x⟩
  have hs : Summable (fun j : ℕ => q ^ (j + 1)) :=
    (summable_geometric_of_lt_one hq hq₁).mul_left q |>.congr (fun _ => (pow_succ' _ _).symm)
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro j
  have hrow (i : S) : ∑ j : S, |Um 0 i j| ≤ q := by
    simpa [Um] using hU 0 le_rfl i
  have honeRow (i : S) : ∑ j : S, |(1 : Matrix S S ℝ) i j| ≤ 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  simpa only [one_mul] using absolute_walk_le 1 (Um 0) hq honeRow hrow (j + 1) x

end ExpWindowDomain

open ExpWindowDomain in
/-- The trace and resolvent walks converge absolutely after restriction to the retained blocks. -/
theorem WindowWalkConvergence.proof_of (hPrecision : PrecisionAt.Stmt) :
    WindowWalkConvergence.Stmt := by
  classical
  intro n Cl hn hCl
  refine Uniformly.mono (by omega)
    (RestrictedWindowDomain.proof_of hPrecision n Cl hn hCl) ?_
  intro m K X₀ hK _ h 𝕜 _ G G' _ _ X r δ κ hX hReg s R x E C U g
  obtain ⟨hsmall, _, _, _, _, hbudget⟩ := h 𝕜 G G' X r δ κ hX hReg s R
  let q := K * Real.exp (-(X.M : ℝ) / K)
  have hq : 0 ≤ q := mul_nonneg (zero_le_one.trans hK) (Real.exp_pos _).le
  have hq₁ : q < 1 := hsmall.trans_lt (by norm_num)
  obtain ⟨_, _, hdist⟩ := TorusSiteDist.proof
  let S := X.freeIn s R
  let d := fun i j : S => X.T.dist i j
  have hd : ∀ i j, 0 ≤ d i j := fun i j => (hdist G X.T).nonneg i j
  have ha : 0 ≤ K⁻¹ := inv_nonneg.mpr (zero_le_one.trans hK)
  have hC (v : ℝ) (hv : 0 ≤ v) : ∀ i : S, ∑ j : S, |C v i j| ≤ K / (1 + v) :=
    absolute_row_le (A := Matrix.of fun i j : S => C v i j) hd ha (hbudget v hv).2.1
  have hU (v : ℝ) (hv : 0 ≤ v) : ∀ i : S, ∑ j : S, |U v i j| ≤ q / (1 + v) :=
    absolute_row_le (A := Matrix.of fun i j : S => U v i j) hd ha (hbudget v hv).2.2
  exact scalar_walk_convergence S C U hq hq₁ hC hU
    (fun i j => windowCov_measurable X.prec X.T.dist E X.range i j)
    (fun i j => windowDefect_measurable X.prec X.T.dist E X.range i j) x

end SigmaModel
