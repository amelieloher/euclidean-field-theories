module

public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.OneStep.PC1
public import YMFlow.Lib.OneStep.PJ1
public import YMFlow.Lib.OneStep.PJ2
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Proofs.BackstepM.Torus

/-!
# BackstepM, helper: the average of `f̃` on the event (Step 3)

(e.torusaverage) with the objects of `ℤ⁴` (12:162-177): for a polynomial `Q` of degree at most `D` with
`‖Q‖°_ν ≤ 1`, its part `f̃` on the free links of `bY` and the coarse field `B` read on the box of `ℤ⁴`,
`‖⟨f̃⟩ - Σ_{j≤n} s^j ⟨Q⟩_j^{(m')}(B)‖_{p,𝒰}` is bounded by the error of l.polynomials, its covariance term
and the errors of the passage from the torus to `ℤ⁴`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- A function which is at most `|f| + b` on `𝒰` has norm at most `‖f‖_{p,𝒰} + b`. -/
theorem normPU_le_add_const {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ}
    (hp : 1 ≤ p) (h𝒰 : MeasurableSet 𝒰) (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ⊤) {Ψ f : X → ℝ} {b : ℝ}
    (hf : AEMeasurable f (P.restrict 𝒰)) (h : ∀ V ∈ 𝒰, |Ψ V| ≤ |f V| + b) :
    normPU P 𝒰 p Ψ ≤ normPU P 𝒰 p f + ENNReal.ofReal |b| := by
  have hf' : AEMeasurable (fun V => |f V|) (P.restrict 𝒰) := hf.abs
  have h1 : normPU P 𝒰 p Ψ ≤ normPU P 𝒰 p (fun V => |f V| + |b|) := by
    refine normPU_mono (by linarith) h𝒰 fun V hV => ?_
    rw [abs_of_nonneg (a := |f V| + |b|) (by positivity)]
    exact (h V hV).trans (add_le_add le_rfl (le_abs_self b))
  refine h1.trans ((normPU_add_le hp hf' aemeasurable_const).trans (add_le_add ?_ ?_))
  · exact normPU_mono (by linarith) h𝒰 fun V _ => by rw [abs_abs]
  · exact normPU_le_of_bound (by linarith) h𝒰 h0 hT fun V _ => by rw [abs_abs]

/-- The data of Section 9 of a perturbative flow (Step 1, 12:147). -/
theorem exists_oneStepData (hE : Energy.Orders N ε K) {n : ℕ} (Fd : PertFlow K n) :
    ∃ (CW : ℝ) (CR : ℝ → ℝ → ℝ), OneStepDataWith K n (fun _ m _ => Fd.W m) ((n : ℝ) + 1) CW CR := by
  obtain ⟨-, -, -, -, -, ⟨C, hC⟩, -⟩ := Fd.isFlow
  refine oneStepData_iff.1 ⟨?_, ⟨max C 1, by positivity, fun _ m _ => ?_⟩,
    dataOfOrder_of_remainders (hE n Fd)⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · exact secondDerivBounds_mono (hC m) (le_max_left _ _)

/-- **(e.torusaverage) on `ℤ⁴`** (12:162-177). -/
theorem step3 (hN : 2 ≤ N) (hPo : Polynomials.Stmt N ε K) (hE : Energy.Orders N ε K)
    (hFZ : FormalZ.Stmt N ε K) (hFT : FormalTorus.Stmt N ε K) {n : ℕ} (Fd : PertFlow K n)
    (H : HaarChart N) {c₁ : ℝ} (hc : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) (D : ℕ)
    {ν p ε₂ : ℝ} (hν : 0 < ν) (hp : 1 ≤ p) (hε : 0 < ε₂) :
    ∃ A₀ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
      (S : EventSetting F m hm1 c₁ χ₀ 10), S.o = 0 → A₀ ≤ F.βs m → 1 ≤ F.βs m →
      ∀ Q : ZPoly N, Q.DegLE D → Q.IsSymm → ZPoly.wnorm ν Q ≤ 1 →
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun V =>
        S.avg (fun A _ => (zres (freeHat K.b S.RY) Q).eval (periodic (F.side m) A)) V -
          ∑ j ∈ Finset.range (n + 1), S.s ^ j *
            (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V))) ≤
        ENNReal.ofReal (C * (F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₂) +
          (Real.exp (-(c * ((F.side m : ℕ) : ℝ))) + Real.exp (-(c * (S.RY : ℝ)))) *
            (1 + Real.log (F.βs m) ^ (10 : ℝ)) ^ (D + n))) := by
  obtain ⟨CW, CR, hdata⟩ := exists_oneStepData hE Fd
  obtain ⟨A₁, h1⟩ := hPo.1 Fd.c Fd.Cj n ((n : ℝ) + 1) CW CR H c₁ hc χ₀ hχ 10 (by norm_num) ν hν D
  obtain ⟨Cp, h1⟩ := h1 n p hp ε₂ hε
  obtain ⟨A₂, h2⟩ := hPo.2.1 Fd.c Fd.Cj n ((n : ℝ) + 1) CW CR c₁ hc χ₀ hχ 10 (by norm_num) ν hν D
  obtain ⟨Cc, h2⟩ := h2 ε₂ hε
  choose cT CT hcT hCT hT using fun j => torus_to_Z hFZ.1 hFZ.2.1 hFZ.2.2.1 hFT.2.1 n Fd D j hν
  haveI := YMFlow.Lib.Misc.exists_idx hN
  set M : ℝ := ((N : ℝ) ^ 2 - 1) ^ D with hMdef
  have hM : 0 < M := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact pow_pos (by nlinarith) D
  -- one rate for the finitely many orders
  obtain ⟨c, hc0, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ j ∈ Finset.range (n + 1), c ≤ cT j := by
    refine ⟨(Finset.range (n + 1)).inf' ⟨0, by simp⟩ cT, ?_, fun j hj => Finset.inf'_le _ hj⟩
    exact (Finset.lt_inf'_iff _).2 fun j _ => hcT j
  refine ⟨max A₁ A₂, c, M * |Cp| + M * |Cc| + ∑ j ∈ Finset.range (n + 1), CT j, hc0,
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hCT j), ?_⟩
  intro F m hm1 S ho hA hα1 Q hd hS hQ
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  set α := F.βs m
  have hL : 0 ≤ Real.log α := Real.log_nonneg hα1
  set f := locPoly K.b (F.side (m + 1)) (F.side m) (freeHat K.b S.RY) Q hd hS
  obtain ⟨hloc, hdeg, -⟩ := locPoly_spec (F.side_succ hm1) hν.le (freeHat K.b S.RY) hd hS hQ
  have hcen : AdmissibleCentres S.o S.RY α {0} := by
    refine ⟨Finset.singleton_nonempty _, by simp, fun y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy, ho]
    refine ⟨⟨0, fun α => by simp, by funext α; simp [YMFlow.proj]⟩, ?_⟩
    have : pdist (0 : Pt (Torus (F.side (m + 1)))) 0 = 0 := by
      simp [pdist, CoordAbs.cabs]
    rw [this]
    simpa using pow_nonneg hL 4
  have hP := h1 (fun _ m _ => Fd.W m) hdata F m hm1 S {0} f ((le_max_left _ _).trans hA) hcen hdeg hloc
  have hC := h2 (fun _ m _ => Fd.W m) hdata F m hm1 S {0} f ((le_max_right _ _).trans hA) hcen hdeg hloc
  simp only [torusGamma, YMFlow.Lib.Resolvent.kernel_eq_of_hessian hN (Fd.W m 0).toLocalTerms _ (Fd.isFlow.2.2.2.1 m).1] at hP hC
  obtain ⟨-, -, -, hmeas, hnorm⟩ := hP
  set Γ := gammaT K.params (F.side (m + 1)) (F.side m) (Kseq K.params m)
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (Kseq K.params m)
  set Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
    fun i => torusYj K (Fd.W m) H i
  set g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
    fun A _ => (zres (freeHat K.b S.RY) Q).eval (periodic (F.side m) A) with hg
  have hfg : localEval f = fun A B => M⁻¹ * g A B := by
    funext A B
    exact localEval_locPoly (F.side_succ hm1) hν.le S.RY hd hS hQ A B
  set Φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V => S.avg (localEval f) V -
    ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V) +
      gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => remainderR F m hm1.prev (Fd.W m) (applyJT J (S.Bfld V) + Z)) with hΦ
  set ρ := Real.log α ^ (10 : ℝ)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hL _
  set E := Real.exp (-(c * ((F.side m : ℕ) : ℝ))) + Real.exp (-(c * (S.RY : ℝ)))
  have hE0 : 0 ≤ E := by positivity
  set Ct := ∑ j ∈ Finset.range (n + 1), CT j
  have hCt : 0 ≤ Ct := Finset.sum_nonneg fun j _ => hCT j
  set w := α ^ (-((n : ℝ) + 1) / 2 + ε₂)
  have hw : 0 ≤ w := Real.rpow_nonneg (by linarith) _
  have hs0 : 0 ≤ S.s := Real.rpow_nonneg (by linarith) _
  have hs1 : S.s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα1 (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcw : α ^ (-((n : ℝ) + 1) + ε₂) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hα1 (by linarith)
  -- pointwise on the event
  have key : ∀ V ∈ S.𝒰, |S.avg g V - ∑ j ∈ Finset.range (n + 1), S.s ^ j *
      (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V))| ≤
      |M * Φ V| + (M * |Cc| * w + Ct * (E * (1 + ρ) ^ (D + n))) := by
    intro V hV
    have hB := Bfld_le S hL V
    have hA' : ∀ e, ‖boxField S.RY (S.Bfld V) e‖ ≤ ρ := fun e => by
      by_cases he : InBox S.RY e
      · rw [boxField_of _ he]; exact hB _
      · rw [boxField_of_not _ he, norm_zero]; exact hρ
    have hcov := (hC V hV).2
    set cv := gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => remainderR F m hm1.prev (Fd.W m) (applyJT J (S.Bfld V) + Z)) with hcv
    have e1 : S.avg (localEval f) V = M⁻¹ * S.avg g V := by rw [hfg, avg_const_mul]
    have e2 : ∀ j, formalAvgT Γ J Y (localEval f) j (S.Bfld V) =
        M⁻¹ * formalAvgT Γ J Y g j (S.Bfld V) := fun j => by rw [hfg, formalAvgT_const_mul]
    have e3 : M * Φ V = S.avg g V - ∑ j ∈ Finset.range (n + 1),
        S.s ^ j * formalAvgT Γ J Y g j (S.Bfld V) + M * cv := by
      simp only [hΦ, e1, e2]
      rw [mul_add, mul_sub, mul_inv_cancel_left₀ hM.ne', Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have hTj : |∑ j ∈ Finset.range (n + 1), S.s ^ j * (formalAvgT Γ J Y g j (S.Bfld V) -
        (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V)))| ≤
        Ct * (E * (1 + ρ) ^ (D + n)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have h3 := hT j H m (F.side (m + 1)) (F.side m) Q (S.Bfld V) (boxField S.RY (S.Bfld V)) ρ S.RY
        (F.side_succ hm1) hd hS hQ hρ hB hA' fun e he => by rw [boxField_of _ he]; rfl
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 j)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)).trans (h3.trans ?_)
      rw [mul_assoc]
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add ?_ ?_)
        (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) hE0) (hCT j)
      · exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hcle j hj) (Nat.cast_nonneg _)))
      · exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hcle j hj) (Nat.cast_nonneg _)))
    have hcv' : |M * cv| ≤ M * |Cc| * w := by
      rw [abs_mul, abs_of_pos hM, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hcov.trans ?_) hM.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left hcw (abs_nonneg _))
    have e4 : S.avg g V - ∑ j ∈ Finset.range (n + 1), S.s ^ j *
        (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V)) =
        M * Φ V + -(M * cv) + ∑ j ∈ Finset.range (n + 1), S.s ^ j * (formalAvgT Γ J Y g j (S.Bfld V) -
          (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V))) := by
      rw [e3]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e4]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith
  refine (normPU_le_add_const hp S.𝒰_meas (YMFlow.Lib.Misc.law_ne_zero S) (measure_ne_top _ _)
    (hmeas.const_mul M) key).trans ?_
  rw [normPU_const_mul (by linarith), abs_of_pos hM, abs_of_nonneg (a := M * |Cc| * w + _) (by positivity)]
  have hexp : -min ((n : ℝ) + 1 + 1 / 2) (((n : ℝ) + 1) / 2) + ε₂ = -((n : ℝ) + 1) / 2 + ε₂ := by
    rw [min_eq_right (by linarith)]; ring
  rw [hexp] at hnorm
  calc _ ≤ ENNReal.ofReal M * ENNReal.ofReal (|Cp| * w) +
        ENNReal.ofReal (M * |Cc| * w + Ct * (E * (1 + ρ) ^ (D + n))) := by
        gcongr
        exact hnorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hw))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 : 0 ≤ Ct * w := by positivity
        have k2 : 0 ≤ (M * |Cp| + M * |Cc|) * (E * (1 + ρ) ^ (D + n)) := by positivity
        nlinarith

end YMFlow.M2.Proofs.BackstepM
