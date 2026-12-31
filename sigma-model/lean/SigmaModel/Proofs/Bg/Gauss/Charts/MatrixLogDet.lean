module

public import SigmaModel.Proofs.Bg.Gauss.Charts.Inverse
public import SigmaModel.Proofs.Bg.Gauss.Charts.LogDerivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The matrix inverse entry and log determinant jet estimates
`JetNormMatrixLogDet` at L1509–1514. -/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace SigmaModel.Bg

open ChartEstimates

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem matrixMapSmooth {G : V → Matrix ι ι ℝ} {x : V} {r : ℕ}
    (hG : ∀ i j, ContDiffAt ℝ r (fun v => G v i j) x) : ContDiffAt ℝ r G x := by
  let e : (ι → ι → ℝ) ≃L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : ContDiffAt ℝ r (fun (v : V) (i j : ι) => G v i j) x :=
    contDiffAt_pi.2 fun i => contDiffAt_pi.2 (hG i)
  exact e.contDiff.contDiffAt.comp x h

private theorem matrixMapDerivativeBound {G : V → Matrix ι ι ℝ} {x : V} {r j : ℕ}
    (hj : j ≤ r) (hG : ContDiffAt ℝ r G x) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i k, jetNorm r (fun v => G v i k) x ≤ K) :
    ‖iteratedFDeriv ℝ j G x‖ ≤ (Fintype.card ι : ℝ) * (r.factorial * K) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun t => ?_
  refine (normMatrixOfEntryBound (K := (r.factorial * K) * ∏ i, ‖t i‖) (by positivity)
    fun i k => ?_).trans_eq (by ring)
  let E := matrixEntry i k
  have hE := E.iteratedFDeriv_comp_left hG (i := j) (by exact_mod_cast hj)
  have hEt := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℝ => L t) hE
  change iteratedFDeriv ℝ j (fun v => G v i k) x t = (iteratedFDeriv ℝ j G x t) i k at hEt
  rw [← hEt]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((derivativeLeJet hj _ _).trans (mul_le_mul_of_nonneg_left (h i k) (by positivity)))
    (by positivity))

private theorem inverseEntryDerivativeBound {G : V → Matrix ι ι ℝ} {x : V} {j : ℕ}
    (hG : ContDiffAt ℝ j G x) (i k : ι) :
    ‖iteratedFDeriv ℝ j (fun v => G v i k) x‖ ≤ ‖iteratedFDeriv ℝ j G x‖ := by
  let E := matrixEntry i k
  have hE := E.opNorm_le_bound zero_le_one
    (fun A => (normMatrixEntry i k A).trans_eq (one_mul _).symm)
  exact (E.norm_iteratedFDeriv_comp_left hG (n := j) le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hE)

private noncomputable def logDerivativeForm :=
  (ContinuousLinearMap.compL ℝ V (Matrix ι ι ℝ) ℝ).comp
    (((ContinuousLinearMap.compL ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ) ℝ) matrixTrace).comp
      (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)))

private theorem eventuallyLogDerivative {G : V → Matrix ι ι ℝ} {x : V} {r : ℕ}
    (hr : 1 ≤ r) (hG : ContDiffAt ℝ r G x) (hdet : (G x).det ≠ 0) :
    fderiv ℝ (fun v => Real.log (G v).det) =ᶠ[nhds x]
      fun v => logDerivativeForm (G v)⁻¹ (fderiv ℝ G v) := by
  have hd := hG.eventually (by simp)
  have hcont : ContinuousAt (fun v => (G v).det) x :=
    (matrixDetSmooth (ι := ι) 0).continuous.continuousAt.comp hG.continuousAt
  have ho : IsOpen {t : ℝ | t ≠ 0} := isOpen_ne
  have hnonzero : ∀ᶠ v in nhds x, (G v).det ≠ 0 := hcont.eventually (ho.mem_nhds hdet)
  filter_upwards [hd, hnonzero] with v hv hu
  have hGv := hv.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))
  exact ((hasFDerivAt_logDet (G v) hu).comp v hGv.hasFDerivAt).fderiv

private theorem logDerivativeBound {G : V → Matrix ι ι ℝ} {x : V} {r j : ℕ}
    (hj : j + 1 ≤ r) (hG : ContDiffAt ℝ r G x) (hdet : (G x).det ≠ 0)
    (hInv : ContDiffAt ℝ r (fun v => (G v)⁻¹) x) {K L : ℝ} (hL : 0 ≤ L)
    (hbG : ∀ i ≤ r, ‖iteratedFDeriv ℝ i G x‖ ≤ K)
    (hbInv : ∀ i ≤ r, ‖iteratedFDeriv ℝ i (fun v => (G v)⁻¹) x‖ ≤ L) :
    ‖iteratedFDeriv ℝ (j + 1) (fun v => Real.log (G v).det) x‖ ≤
      (Fintype.card ι : ℝ) * 2 ^ j * L * K := by
  let B := logDerivativeForm (ι := ι) (V := V)
  let d : ℝ := Fintype.card ι
  have hd : 0 ≤ d := by positivity
  have hB := B.opNorm_le_bound₂ hd fun A L' => by
    refine (B A L').opNorm_le_bound (by positivity) fun v => ?_
    change ‖matrixTrace (A * L' v)‖ ≤ _
    calc
      _ ≤ d * ‖A * L' v‖ := normTraceApply _
      _ ≤ d * (‖A‖ * (‖L'‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (L'.le_opNorm v) (norm_nonneg _))) (by positivity)
      _ = _ := by ring
  have hF := hG.fderiv_right (m := (j : WithTop ℕ∞)) (by exact_mod_cast hj)
  have hI := hInv.of_le (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast (by omega : j ≤ r))
  have hE := eventuallyLogDerivative (show 1 ≤ r by omega) hG hdet
  rw [← norm_iteratedFDeriv_fderiv, (hE.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (normBilinearAt B hI hF).trans ?_
  calc
    _ ≤ d * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * L * K := by
      gcongr with i hi
      · have hii := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact hbInv i (by omega)
      · rw [norm_iteratedFDeriv_fderiv]
        exact hbG _ (by omega)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring

private noncomputable def inverseBudget (r : ℕ) : ℝ :=
  (r.factorial : ℝ) ^ 2 * (1 + r.factorial) ^ r

private theorem inverseBudgetBound (r : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    (r.factorial : ℝ) ^ 2 * (1 + S ^ 3 * (r.factorial * S ^ 2)) ^ r * S ^ 3 ≤
      inverseBudget r * S ^ (5 * r + 3) := by
  have h : 1 + S ^ 3 * (r.factorial * S ^ 2) ≤ (1 + r.factorial) * S ^ 5 := by
    have hh := one_le_pow₀ hS (n := 5)
    nlinarith
  calc
    _ ≤ (r.factorial : ℝ) ^ 2 * ((1 + r.factorial) * S ^ 5) ^ r * S ^ 3 := by
      gcongr
    _ = _ := by
      unfold inverseBudget
      rw [mul_pow, ← pow_mul, pow_add]
      ring

private theorem logValueBudget {d K a S : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hS : 1 ≤ S) (hd' : d ≤ S) (hK' : K ≤ S) (ha' : a ≤ S) :
    d * (d * K + a) ≤ 2 * S ^ 3 := by
  calc
    _ ≤ S * (S * S + S) := by gcongr
    _ ≤ _ := by
      have h := mul_nonneg (pow_nonneg (le_trans zero_le_one hS) 2) (sub_nonneg.mpr hS)
      nlinarith

theorem JetNormMatrixLogDet.proof : JetNormMatrixLogDet.Stmt := by
  intro r
  let c := inverseBudget r
  let C : ℝ := 2 + c + 2 ^ r * c * r.factorial
  have hc : 0 < c := by unfold c inverseBudget; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨(r + 1) * C, 5 * r + 6, by positivity, ?_⟩
  intro V ι _ _ _ _ G x γ K hγ hK hA hG
  dsimp only
  let d : ℝ := Fintype.card ι
  let S := 1 + d + K + γ⁻¹
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hγ' : 0 < γ⁻¹ := inv_pos.mpr hγ
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hd' : d ≤ S := by dsimp [S]; linarith
  have hK' : K ≤ S := by dsimp [S]; linarith
  have ha' : γ⁻¹ ≤ S := by dsimp [S]; linarith
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  change _ ∧ ContDiffAt ℝ r (fun v => Real.log (G v).det) x ∧
    jetNorm r (fun v => Real.log (G v).det) x ≤ (r + 1) * C * S ^ (5 * r + 6)
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · refine ⟨fun i => isEmptyElim i, ?_⟩
    have he : (fun v => Real.log (G v).det) = fun _ => 0 := by
      funext v
      simp [Matrix.det_isEmpty]
    rw [he]
    refine ⟨contDiffAt_const, (jetLeOfDerivatives (C := 0) le_rfl fun i _ => by simp).trans ?_⟩
    rw [mul_zero]
    positivity
  have hval : ∀ i j, ‖G x i j‖ ≤ K := fun i j => by
    have h : ((0 : ℕ).factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 0 (fun v => G v i j) x‖ ≤
        jetNorm r (fun v => G v i j) x :=
      Finset.single_le_sum (s := Finset.range (r + 1))
        (f := fun l => ((l.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ l (fun v => G v i j) x‖)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos r))
    rw [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at h
    exact h.trans (hG i j).2
  obtain ⟨hdet, hinv, hlog⟩ := shiftedPositiveMatrixBounds (G x) γ K hγ hK hA hval
  have hg := matrixMapSmooth (fun i j => (hG i j).1)
  have hgB : ∀ j ≤ r, ‖iteratedFDeriv ℝ j G x‖ ≤ r.factorial * S ^ 2 := by
    intro j hj
    refine (matrixMapDerivativeBound hj hg hK (fun i j => (hG i j).2)).trans ?_
    calc
      _ ≤ S * (r.factorial * S) := by gcongr
      _ = _ := by ring
  have hu : IsUnit (G x) :=
    (Matrix.isUnit_iff_isUnit_det (G x)).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  let u := hu.unit
  have hunit : (u : Matrix ι ι ℝ) = G x := hu.unit_spec
  have huB : ‖(↑u⁻¹ : Matrix ι ι ℝ)‖ ≤ S ^ 3 := by
    have he : (↑u⁻¹ : Matrix ι ι ℝ) = (G x)⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← hunit, Ring.inverse_unit]
    rw [he]
    refine hinv.trans ?_
    calc
      _ ≤ S ^ 2 * S := by gcongr
      _ = _ := by ring
  have := FiniteDimensional.complete ℝ (Matrix ι ι ℝ)
  obtain ⟨hInv, hInvB⟩ := inverseDerivativeBound hg u hunit (by positivity)
    (by positivity) hgB huB
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at hInv hInvB
  have hiB : ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun v => (G v)⁻¹) x‖ ≤ c * S ^ (5 * r + 3) :=
    fun j hj => (hInvB j hj).trans (inverseBudgetBound r hS)
  have hI : ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun v => (G v)⁻¹) x‖ ≤ C * S ^ (5 * r + 6) := by
    intro j hj
    refine (hiB j hj).trans ?_
    gcongr
    · unfold C
      linarith [show 0 ≤ (2 : ℝ) ^ r * c * r.factorial by positivity]
    · omega
  have hlogS : ContDiffAt ℝ r (fun v => Real.log (G v).det) x :=
    ((matrixDetSmooth r).contDiffAt.comp x hg).log hdet.ne'
  refine ⟨fun i j => ⟨(matrixEntry i j).contDiff.contDiffAt.comp x hInv, ?_⟩, hlogS, ?_⟩
  · refine (jetLeOfDerivatives (C := C * S ^ (5 * r + 6)) (by positivity) fun j' hj' =>
      (inverseEntryDerivativeBound (hInv.of_le (by exact_mod_cast hj')) i j).trans
        (hI j' hj')).trans_eq (by ring)
  · refine (jetLeOfDerivatives (C := C * S ^ (5 * r + 6)) (by positivity) fun j hj => ?_).trans_eq
      (by ring)
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      refine (hlog.trans (logValueBudget hd hK hγ'.le hS hd' hK' ha')).trans ?_
      gcongr
      · unfold C
        linarith [show 0 ≤ (2 : ℝ) ^ r * c * r.factorial by positivity]
      · omega
    | succ j =>
      refine (logDerivativeBound hj hg hdet.ne' hInv (by positivity) hgB hiB).trans ?_
      calc
        _ ≤ S * (2 : ℝ) ^ r * (c * S ^ (5 * r + 3)) * (r.factorial * S ^ 2) := by
          have hjr : j ≤ r := by omega
          gcongr; norm_num
        _ = (2 : ℝ) ^ r * c * r.factorial * S ^ (5 * r + 6) := by
          conv_rhs => rw [show 5 * r + 6 = 1 + (5 * r + 3) + 2 by omega,
            pow_add, pow_add, pow_one]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold C
          linarith

end SigmaModel.Bg
