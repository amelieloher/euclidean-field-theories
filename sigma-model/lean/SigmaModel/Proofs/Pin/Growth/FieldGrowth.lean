module

public import SigmaModel.Proofs.Pin.Growth.Iteration
public import SigmaModel.Proofs.Pin.Growth.Telescope

/-! Iterating the second square comparison for sitewise moments, L4679–L4682. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinGrowthProof

variable {X : TorusChain} {Ω E : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ}
  (f : ∀ i, X.Grp i → Ω → E) (k : ℕ)

noncomputable def fieldPeak (i : ℕ) : ℝ≥0∞ :=
  max 1 ((Finset.Icc i k).sup fun j => pinSup μ p (f j))

theorem fieldPeak_ne_top (hmem : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ)
    (i : ℕ) : fieldPeak (μ := μ) (p := p) f k i ≠ ⊤ := by
  apply ne_of_lt
  unfold fieldPeak
  rw [max_lt_iff]
  exact ⟨by simp, Finset.sup_lt_iff (by simp) |>.mpr fun j hj =>
    (sup_ne_top (hmem j (Finset.mem_Icc.mp hj).2)).lt_top⟩

theorem field_le_peak {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    pinSup μ p (f j) ≤ fieldPeak (μ := μ) (p := p) f k i :=
  (Finset.le_sup (f := fun l => pinSup μ p (f l)) (Finset.mem_Icc.mpr ⟨hij,hjk⟩)).trans
    (le_max_right _ _)

private theorem peak_attained (i : ℕ) (hi : i ≤ k) :
    ∃ j, i ≤ j ∧ j ≤ k ∧ ((fieldPeak (μ := μ) (p := p) f k i).toReal ≤ 1 ∨
      (fieldPeak (μ := μ) (p := p) f k i).toReal ≤ (pinSup μ p (f j)).toReal) := by
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_sup _ (⟨i, Finset.mem_Icc.mpr ⟨le_rfl,hi⟩⟩)
    (fun j => pinSup μ p (f j))
  refine ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, ?_⟩
  unfold fieldPeak
  rw [hEq]
  rcases le_total 1 (pinSup μ p (f j)) with h | h
  · exact Or.inr (by rw [max_eq_right h])
  · exact Or.inl (by rw [max_eq_left h, ENNReal.toReal_one])

theorem square_sup (hp : 0 < p) (i : ℕ)
    (hf : ∀ x, AEStronglyMeasurable (f i x) μ) :
    pinSup μ (p/2) (fun x q => ‖f i x q‖^2) = pinSup μ p (f i)^2 := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (X.Grp i)).Nonempty)
    (fun x => eLpNorm (f i x) (ENNReal.ofReal p) μ)
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    rw [norm_sq_lp hp _ (hf y)]
    gcongr
    exact lp_le_sup (f i) y
  · unfold pinSup
    rw [hx, ← norm_sq_lp hp _ (hf x)]
    exact Finset.le_sup (f := fun y => eLpNorm (fun q => ‖f i y q‖^2)
      (ENNReal.ofReal (p/2)) μ) (Finset.mem_univ x)

variable {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
  {κ : ℕ → Lattice → ℝ} {A : ℕ → ℝ} {F : FormClass}

/-- The square telescope turns local square errors into the backward square recurrence. -/
theorem square_telescope (hp : 2 ≤ p)
    (hg : ∀ j, (g j).IsRegular A) (hκ : ∀ j, IsForm F (κ j))
    (hfree : IsFreeTower g κ C) (hX : X.IsCompatible g k)
    (hmem : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ)
    (hTop : pinSup μ p (f k) ≤ 1)
    (B K : ℝ) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hrow : ∀ i m, i+m ≤ k → ∀ x, ∑ y, |X.liftPred g C i m x y| ≤ B)
    (w D H : ℕ → ℝ) (hw : ∀ j < k, 0 ≤ w j)
    (hErr : ∀ j < k, pinSup μ (p/2) (fun x q => ‖f j x q‖^2 -
      ∑ y, X.liftPred g C j 1 x y * ‖f (j+1) y q‖^2) ≤
      ENNReal.ofReal (K*(D (j+1)^2+w j*H (j+1)^2))) :
    ∀ i ≤ k, (pinSup μ p (f i)).toReal^2 ≤
      B+B*K*∑ j ∈ Finset.Ico i k, (D (j+1)^2+w j*H (j+1)^2) := by
  intro i hi
  let sq (j : ℕ) (x : X.Grp j) (q : Ω) := ‖f j x q‖^2
  have hsq (j : ℕ) (hj : j ≤ k) : pinSup μ (p/2) (sq j) = pinSup μ p (f j)^2 :=
    square_sup f (by linarith) j (fun x => (hmem j hj x).aestronglyMeasurable)
  let m := k-i
  have hm : i+m = k := by dsimp [m]; omega
  have ht := telescope_moment (p := p/2) (μ := μ) hg hκ hfree sq i m
    (by rw [hm]; exact hX) (by linarith) (fun j hj => hrow i j (by omega))
  rw [hsq i hi, hm, hsq k le_rfl] at ht
  have htop : pinSup μ p (f k)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ pinSup μ p (f k) from bot_le) hTop 2
  have herr (j : ℕ) (hj : j < m) :
      pinSup μ (p/2) (LiftPreliminary.errorArray g C sq (i+j)) ≤
        ENNReal.ofReal (K*(D (i+j+1)^2+w (i+j)*H (i+j+1)^2)) := by
    have he : LiftPreliminary.errorArray g C sq (i+j) = fun x q =>
        ‖f (i+j) x q‖^2 - ∑ y, X.liftPred g C (i+j) 1 x y * ‖f (i+j+1) y q‖^2 := by
      funext x q
      simp only [LiftPreliminary.errorArray, ← pred_one, liftKernelAct, sq,
        Pi.sub_apply, smul_eq_mul]
    rw [he]
    exact hErr (i+j) (by omega)
  have hnon (j : ℕ) (hj : j ∈ Finset.range m) :
      0 ≤ K*(D (i+j+1)^2+w (i+j)*H (i+j+1)^2) := by
    have := hw (i+j) (by have := Finset.mem_range.mp hj; omega)
    positivity
  have hBound : pinSup μ p (f i)^2 ≤
      ENNReal.ofReal (B*(1+∑ j ∈ Finset.range m,
        K*(D (i+j+1)^2+w (i+j)*H (i+j+1)^2))) := by
    refine ht.trans ?_
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ B),
      ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hnon), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg hnon]
    exact mul_le_mul_right (add_le_add htop
      (Finset.sum_le_sum fun j hj => herr j (Finset.mem_range.mp hj))) _
  have hnon' : 0 ≤ B*(1+∑ j ∈ Finset.range m,
      K*(D (i+j+1)^2+w (i+j)*H (i+j+1)^2)) := by
    exact mul_nonneg (by linarith) (add_nonneg zero_le_one (Finset.sum_nonneg hnon))
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hnon', ← Finset.mul_sum] at ht'
  have he := Finset.sum_Ico_eq_sum_range (f := fun j =>
    D (j+1)^2+w j*H (j+1)^2) i k
  change (∑ j ∈ Finset.Ico i k, _) = ∑ j ∈ Finset.range m, _ at he
  rw [← he] at ht'
  linarith

/-- From the square telescope and the contracting gradient recurrence, obtain the
logarithmic stiffness-ratio bound for the maximum of all later fields. -/
theorem peak_growth (D w : ℕ → ℝ) (K S : ℝ) (hK : 1 ≤ K) (_hS : 0 ≤ S)
    (hmem : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ)
    (hD : ∀ j ≤ k, 0 ≤ D j) (hTop : D k ≤ 2) (hw : ∀ j < k, 0 ≤ w j)
    (hstep : ∀ j < k, D j ≤ D (j+1)/2 + K*Real.sqrt (w j) *
      (fieldPeak (μ := μ) (p := p) f k (j+1)).toReal)
    (hRec : ∀ j ≤ k, (pinSup μ p (f j)).toReal^2 ≤ K+K*∑ l ∈ Finset.Ico j k,
      (D (l+1)^2+w l*(fieldPeak (μ := μ) (p := p) f k (l+1)).toReal^2))
    (i : ℕ) (hi : i ≤ k) (r : ℝ) (hr : 1 ≤ r)
    (hbudget : ∑ j ∈ Finset.Ico i k, w j ≤ S*(1+Real.log r)) :
    let C := 10*K+4*K^3
    fieldPeak (μ := μ) (p := p) f k i ≤
      ENNReal.ofReal (C*Real.exp (C*S)*r^(C*S)) := by
  intro C
  let H := fun i => (fieldPeak (μ := μ) (p := p) f k i).toReal
  have hH : ∀ j, 0 ≤ H j := fun _ => ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  have h := square_growth k D w H (fun j => (pinSup μ p (f j)).toReal) K hK
    hD hTop hw (fun j _ => hH j) hstep hRec (peak_attained f k) i hi
  have hHi : 1 ≤ H i := by
    change (1 : ℝ≥0∞).toReal ≤ _
    exact ENNReal.toReal_mono (fieldPeak_ne_top f k hmem i) (le_max_left _ _)
  have hreal : H i ≤ C*Real.exp (C*S)*r^(C*S) := calc
    _ ≤ H i ^ 2 := by nlinarith
    _ ≤ C * Real.exp (C * ∑ l ∈ Finset.Ico i k, w l) := h
    _ ≤ C * Real.exp (C * (S*(1+Real.log r))) := by gcongr
    _ = _ := by
      rw [show C*(S*(1+Real.log r)) = C*S+Real.log r*(C*S) by ring, Real.exp_add,
        ← Real.rpow_def_of_pos (by linarith : 0 < r)]
      ring
  rw [← ENNReal.ofReal_toReal (fieldPeak_ne_top f k hmem i)]
  exact ENNReal.ofReal_le_ofReal hreal

end SigmaModel.PinGrowthProof
