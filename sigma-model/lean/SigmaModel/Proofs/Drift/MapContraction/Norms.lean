module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Obs.FreeStep.Symbol
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# DriftMapContraction, L2272–L2277 and L2410–L2422

The distance of two localized jets obeys the triangle inequality in each component.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapContraction

private theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul] at h
  norm_num [Complex.norm_ofNat, Complex.norm_exp, Complex.mul_re, Complex.I_re,
    Complex.I_im] at h
  have h₂ := Real.exp_le_exp.mpr (le_abs_self z.im)
  have h₃ : -z.im ≤ |z.im| := neg_le.mp (neg_abs_le z.im)
  linarith [Real.exp_le_exp.mpr h₃]

private theorem stripTerm_bound {h : ℝ} {p : Fin 2 → ℂ}
    (hp : ∀ a, |(p a).im| < h) (κ : Lattice → ℝ) (x : Lattice) :
    ‖(κ x : ℂ) * Complex.cos (∑ a, p a * (x a : ℂ))‖ ≤
      |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_cos_le_exp _).trans
  apply Real.exp_le_exp.mpr
  simp only [Complex.im_sum, Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero,
    zero_add, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp a).le (abs_nonneg _))

private theorem summable_stripTerm {h : ℝ} {κ : Lattice → ℝ} {p : Fin 2 → ℂ}
    (hp : ∀ a, |(p a).im| < h)
    (hκ : Summable (fun x => |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|))) :
    Summable (fun x => (κ x : ℂ) * Complex.cos (∑ a, p a * (x a : ℂ))) :=
  hκ.of_norm_bounded (stripTerm_bound hp κ)

theorem stripNorm_le_weighted {h : ℝ} {κ : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|))) :
    driftStripNorm κ h ≤ ENNReal.ofReal (∑' x, |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|)) := by
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  let f := fun x : Lattice => (κ x : ℂ) * Complex.cos (∑ a, p a * (x a : ℂ))
  have hf : Summable (fun x => ‖f x‖) :=
    hκ.of_nonneg_of_le (fun _ => norm_nonneg _) (stripTerm_bound hp κ)
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum (stripTerm_bound hp κ) hκ)

theorem weighted_sub {h : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|)))
    (hκ' : Summable (fun x => |κ' x| * Real.exp (h * ∑ a, |(x a : ℝ)|))) :
    Summable (fun x => |(κ - κ') x| * Real.exp (h * ∑ a, |(x a : ℝ)|)) := by
  refine (hκ.add hκ').of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le).trans_eq
    (add_mul _ _ _)

private theorem stripNorm_sub_le {h : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x| * Real.exp (h * ∑ a, |(x a : ℝ)|)))
    (hκ' : Summable (fun x => |κ' x| * Real.exp (h * ∑ a, |(x a : ℝ)|))) :
    driftStripNorm (κ - κ') h ≤ driftStripNorm κ h + driftStripNorm κ' h := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  have he : driftStripSymbol (κ - κ') p = driftStripSymbol κ p - driftStripSymbol κ' p := by
    unfold driftStripSymbol
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]
    exact (summable_stripTerm hp hκ).tsum_sub (summable_stripTerm hp hκ')
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup₂_of_le p hp le_rfl) (le_iSup₂_of_le p hp le_rfl)

private theorem tensorNorm_sub_le {d m : ℕ} {h : ℝ} (F G : DriftTensor d Lattice m) :
    let r := fun x y => euclNorm (y - x)
    driftTensorNorm r h (F - G) ≤ driftTensorNorm r h F + driftTensorNorm r h G := by
  dsimp only
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  let b := Real.exp (h * ⨆ (a : Fin m) (b : Fin m), euclNorm (I b - I a))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  change ENNReal.ofReal (b * |F I w - G I w|) ≤ _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub _ _) hb)).trans ?_
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
    (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))

theorem row_weighted {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (j : Fin 3) :
    Summable (fun x => |T.K j 0 x| * Real.exp (h * ∑ a, |(x a : ℝ)|)) := by
  obtain ⟨κ, hk, hs, _⟩ := hT.1 j
  simpa only [hk, convKer, sub_zero] using hs

theorem jetPart_lt_top {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (j : Fin 6) :
    driftJetPartDistance h T ⟨0, 0, 0⟩ j < ∞ := by
  have hK (i : Fin 3) : driftStripNorm (T.K i 0) h < ∞ :=
    (stripNorm_le_weighted (row_weighted hT i)).trans_lt ENNReal.ofReal_lt_top
  have hF (i : Fin 2) := (hT.2.1 i).1
  have hG := hT.2.2.1
  fin_cases j <;>
    simp [driftJetPartDistance, Matrix.cons_val_zero, hK, hF, hG]

theorem jetPart_sub_le {d : ℕ} {h : ℝ} {T T' : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T') (j : Fin 6) :
    driftJetPartDistance h T T' j ≤
      driftJetPartDistance h T ⟨0, 0, 0⟩ j + driftJetPartDistance h T' ⟨0, 0, 0⟩ j := by
  have hK (i : Fin 3) := stripNorm_sub_le (row_weighted hT i) (row_weighted hT' i)
  have hF (i : Fin 2) := tensorNorm_sub_le (h := h) (T.F i) (T'.F i)
  have hG := tensorNorm_sub_le (h := h) T.G T'.G
  fin_cases j <;>
    simp [driftJetPartDistance, Matrix.cons_val_zero, hK, hF, hG]

private theorem exp_lattice_summable {r : ℝ} (hr : 0 < r) :
    Summable (fun z : Lattice => Real.exp (-r * euclNorm z)) := by
  let f (k : ℤ) := Real.exp (-(r / 2) * |(k : ℝ)|)
  have hNat := (Real.summable_exp_nat_mul_iff (a := -(r / 2))).2 (by linarith)
  have hInt : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [f, mul_comm] using hNat, by simpa [f, mul_comm] using hNat⟩
  have hp := hInt.mul_of_nonneg hInt (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hh := (finTwoArrowEquiv ℤ).summable_iff.mpr hp
  have hh' : Summable (fun z : Lattice => Real.exp (-(r / 2) * FreeStep.latticeSize z)) := by
    simpa [f, Function.comp_def, finTwoArrowEquiv, FreeStep.latticeSize, Fin.sum_univ_two,
      mul_add, Real.exp_add] using hh
  refine hh'.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun z => Real.exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left (FreeStep.latticeSize_le_twice_euclNorm z) hr.le]

private theorem exp_tuple_summable {r : ℝ} (hr : 0 < r) (p : Lattice) (k : ℕ) :
    Summable (fun z : Fin k → Lattice => ∏ i, Real.exp (-r * euclNorm (z i - p))) := by
  have hSite : Summable (fun z : Lattice => Real.exp (-r * euclNorm (z - p))) :=
    (Equiv.subRight p).summable_iff.mpr (exp_lattice_summable hr)
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    apply (Fin.consEquiv (fun _ : Fin (k + 1) => Lattice)).summable_iff.mp
    simpa [Fin.consEquiv, Fin.prod_univ_succ, Function.comp_def] using
      hSite.mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
        (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem span_bound {k : ℕ} (I : Fin (k + 1) → Lattice) (j : Fin (k + 1)) :
    euclNorm (I j - I 0) ≤ ⨆ (a : Fin (k + 1)) (b : Fin (k + 1)), euclNorm (I b - I a) := by
  calc
    _ ≤ ⨆ b : Fin (k + 1), euclNorm (I b - I 0) := le_ciSup (Set.finite_range _).bddAbove j
    _ ≤ _ := le_ciSup
      (f := fun a : Fin (k + 1) => ⨆ b : Fin (k + 1), euclNorm (I b - I a))
      (Set.finite_range _).bddAbove 0

theorem summable_tensor_anchor {d k : ℕ} {h : ℝ} {T : DriftTensor d Lattice (k + 1)}
    (hh : 0 < h) (hT : IsDriftTensor h T) (p : Lattice) (w : Fin (k + 1) → Amb d) :
    Summable (fun z : Fin k → Lattice => |T (Fin.cons p z) w|) := by
  let c (i : Fin (k + 1)) := 1 + ‖w i‖
  let v (i : Fin (k + 1)) := (c i)⁻¹ • w i
  let N := driftTensorNorm (fun x y => euclNorm (y - x)) h T
  let C := (∏ i, c i) * N.toReal
  let b := h / (k + 1 : ℝ)
  have hc (i : Fin (k + 1)) : 0 < c i := by dsimp [c]; positivity
  have hv (i : Fin (k + 1)) : ‖v i‖ ≤ 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hc i)]
    exact inv_mul_le_one_of_le₀ (by dsimp [c]; linarith [norm_nonneg (w i)]) (hc i).le
  have hw : (fun i => c i • v i) = w := by
    funext i
    simp [v, smul_smul, ne_of_gt (hc i)]
  refine ((exp_tuple_summable (p := p) (k := k) (r := b) (by dsimp [b]; positivity)).mul_left
    C).of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
  let I : Fin (k + 1) → Lattice := Fin.cons p z
  let D := ⨆ (i : Fin (k + 1)) (j : Fin (k + 1)), euclNorm (I j - I i)
  have hEntry : ENNReal.ofReal (Real.exp (h * D) * |T I v|) ≤ N :=
    le_iSup_of_le I (le_iSup_of_le v (le_iSup_of_le hv le_rfl))
  have hEntry' : |T I v| ≤ N.toReal * Real.exp (-h * D) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal hT.1.ne).mp hEntry
  obtain ⟨A, hA⟩ := hT.2.1 I
  have he : T I w = (∏ i, c i) * T I v := by
    rw [hA, hA, ← hw, A.map_smul_univ, smul_eq_mul]
  have hp : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => (hc i).le
  have hSum : (∑ i, euclNorm (z i - p)) ≤ (k : ℝ) * D :=
    calc
      _ ≤ ∑ _ : Fin k, D := Finset.sum_le_sum fun i _ => by
        simpa only [I, Fin.cons_succ, Fin.cons_zero] using span_bound I i.succ
      _ = _ := by simp
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans (span_bound I 0)
  have hbk : b * k ≤ h := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hb : 0 ≤ b := by positivity
  change |T I w| ≤ C * ∏ i, Real.exp (-b * euclNorm (z i - p))
  rw [he, abs_mul, abs_of_nonneg hp, ← Real.exp_sum, ← Finset.mul_sum]
  calc
    _ ≤ C * Real.exp (-h * D) := by
      change _ ≤ ((∏ i, c i) * N.toReal) * Real.exp (-h * D)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hEntry' hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp ENNReal.toReal_nonneg)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hbk hD, mul_le_mul_of_nonneg_left hSum hb]

end SigmaModel.DriftMapContraction