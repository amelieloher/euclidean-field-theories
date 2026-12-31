module

public import SigmaModel.Proofs.Pin.Preliminary.Recurrence
public import SigmaModel.Proofs.Pin.Preliminary.Norms
public import SigmaModel.Proofs.Pin.Preliminary.Prediction
public import SigmaModel.Proofs.Pin.Transport.Transport

/-! The preliminary moment estimate on one history, L4661–L4666. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinPreliminary

/-- Maximal site and gradient moments of the rotation field, together with the
maximal moment on the remaining levels. -/
private structure Moments {Ω : Type*} [MeasurableSpace Ω] (X : TorusChain)
    {E : Type*} [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (k : ℕ)
    (f : ∀ j, X.Grp j → Ω → E) : Prop where
  mem : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
  {X : TorusChain} {μ : Measure Ω} {p : ℝ} {k : ℕ} {f : ∀ j, X.Grp j → Ω → E}

private noncomputable def fieldSup (μ : Measure Ω) (p : ℝ) (f : ∀ j, X.Grp j → Ω → E)
    (j : ℕ) : ℝ≥0∞ := pinSup μ p (f j)

private noncomputable def laterSup (μ : Measure Ω) (p : ℝ) (k : ℕ)
    (f : ∀ j, X.Grp j → Ω → E) (j : ℕ) : ℝ≥0∞ :=
  max 1 ((Finset.Icc j k).sup (fieldSup μ p f))

private noncomputable def gradSup (μ : Measure Ω) (p : ℝ)
    (f : ∀ j, X.Grp j → Ω → E) (j : ℕ) : ℝ≥0∞ :=
  pinSup μ p (liftSpatialGrad (X.per j).step (f j))

private theorem fieldSup_ne_top (M : Moments X μ p k f) {j : ℕ} (hj : j ≤ k) :
    fieldSup μ p f j ≠ ⊤ := sup_ne_top (M.mem j hj)

private theorem laterSup_ne_top (M : Moments X μ p k f) (j : ℕ) :
    laterSup μ p k f j ≠ ⊤ := by
  unfold laterSup
  apply ne_of_lt
  rw [max_lt_iff]
  exact ⟨by simp, Finset.sup_lt_iff (by simp) |>.mpr fun l hl =>
    lt_top_iff_ne_top.mpr (fieldSup_ne_top M (Finset.mem_Icc.mp hl).2)⟩

private theorem grad_mem (M : Moments X μ p k f) {j : ℕ} (hj : j ≤ k) (e : EdgeOf (X.Grp j)) :
    MemLp (liftSpatialGrad (X.per j).step (f j) e) (ENNReal.ofReal p) μ :=
  (M.mem j hj _).sub (M.mem j hj _)

private theorem gradSup_ne_top (M : Moments X μ p k f) {j : ℕ} (hj : j ≤ k) :
    gradSup μ p f j ≠ ⊤ := sup_ne_top (grad_mem M hj)

private theorem later_square_bound (M : Moments X μ p k f) (j : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (h : ∀ l ∈ Finset.Icc j k, (fieldSup μ p f l).toReal ^ 2 ≤ t) :
    (laterSup μ p k f j).toReal ^ 2 ≤ t := by
  have hs : laterSup μ p k f j ≤ ENNReal.ofReal (Real.sqrt t) := by
    apply max_le
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        simpa using ht)
    · apply Finset.sup_le
      intro l hl
      rw [← ENNReal.ofReal_toReal (fieldSup_ne_top M (Finset.mem_Icc.mp hl).2)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.le_sqrt ENNReal.toReal_nonneg (by linarith)]
      exact h l hl
  have hreal := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg t) hs
  calc
    _ ≤ (Real.sqrt t) ^ 2 := by gcongr
    _ = t := Real.sq_sqrt (by linarith)

private theorem real_gradient_step {d d' H : ℝ≥0∞} (hd : d' ≠ ⊤) (hH : H ≠ ⊤)
    {ρ K ε : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h : d ≤ ENNReal.ofReal ρ * d' + ENNReal.ofReal (K * ε) * H) :
    d.toReal ^ 2 ≤ ρ * d'.toReal ^ 2 + (K ^ 2 / (1 - ρ)) * (ε ^ 2 * H.toReal ^ 2) := by
  rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_toReal hH,
    ← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul (mul_nonneg hK hε),
    ← ENNReal.ofReal_add (mul_nonneg hρ ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg hK hε) ENNReal.toReal_nonneg)] at h
  have hc : 0 ≤ K * ε * H.toReal :=
    mul_nonneg (mul_nonneg hK hε) ENNReal.toReal_nonneg
  have hs := ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg hρ ENNReal.toReal_nonneg) hc) h
  refine (square_contracting ENNReal.toReal_nonneg ENNReal.toReal_nonneg hc hρ hρ' hs).trans ?_
  rw [mul_pow, mul_pow]
  ring_nf
  rfl

private theorem real_square_error {e d H : ℝ≥0∞} (hd : d ≠ ⊤) (hH : H ≠ ⊤)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h : e ≤ ENNReal.ofReal K * (d ^ 2 + (ENNReal.ofReal ε * H) ^ 2)) :
    e ≤ ENNReal.ofReal (K * (d.toReal ^ 2 + ε ^ 2 * H.toReal ^ 2)) := by
  rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_toReal hH, ← ENNReal.ofReal_mul hε,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hK, mul_pow] at h
  exact h

/-- Data for the square-growth argument on a finite chain of predictions. -/
structure SquareData {Ω : Type*} [MeasurableSpace Ω] (X : TorusChain)
    {E : Type*} [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (k : ℕ)
    (f : ∀ j, X.Grp j → Ω → E) (ε : ℕ → ℝ) (K ρ U : ℝ)
    (P : ∀ j, X.Grp j → X.Grp (j + 1) → ℝ)
    (T : ∀ i j, X.Grp i → X.Grp j → ℝ) : Prop where
  mem : ∀ j ≤ k, ∀ x, MemLp (f j x) (ENNReal.ofReal p) μ
  start : ∀ x q, ‖f k x q‖ ≤ 1
  eps_nonneg : ∀ j < k, 0 ≤ ε j
  row : ∀ i j, i ≤ j → j ≤ k → ∀ x, ∑ y, |T i j x y| ≤ U
  diag : ∀ i, T i i = kerOne
  compose : ∀ i j, i ≤ j → j < k → ∀ x y,
    T i (j + 1) x y = ∑ z, T i j x z * P j z y
  grad : ∀ j < k,
    pinSup μ p (liftSpatialGrad (X.per j).step (f j)) ≤
      ENNReal.ofReal ρ * pinSup μ p (liftSpatialGrad (X.per (j + 1)).step (f (j + 1))) +
        ENNReal.ofReal (K * ε j) *
          max 1 ((Finset.Icc (j + 1) k).sup fun l => pinSup μ p (f l))
  square : ∀ j < k,
    pinSup μ (p / 2) (fun x q => ‖f j x q‖ ^ 2 -
      ∑ y, P j x y * ‖f (j + 1) y q‖ ^ 2) ≤ ENNReal.ofReal K *
        (pinSup μ p (liftSpatialGrad (X.per (j + 1)).step (f (j + 1))) ^ 2 +
          (ENNReal.ofReal (ε j) *
            max 1 ((Finset.Icc (j + 1) k).sup fun l => pinSup μ p (f l))) ^ 2)

/-- Backward Gronwall with the square comparison and a geometric gradient contraction. -/
theorem history_growth (K ρ U : ℝ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
      [NormedAddCommGroup E] (X : TorusChain) (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ℝ) (_hp : 2 ≤ p) (k : ℕ) (f : ∀ j, X.Grp j → Ω → E) (ε : ℕ → ℝ)
      (P : ∀ j, X.Grp j → X.Grp (j + 1) → ℝ)
      (T : ∀ i j, X.Grp i → X.Grp j → ℝ),
      SquareData X μ p k f ε K ρ U P T →
      ∀ i ≤ k, pinSup μ p (f i) ≤
        ENNReal.ofReal (C * Real.exp (C * ∑ l ∈ Finset.Ico i k, ε l ^ 2)) := by
  classical
  let K' := max K (K ^ 2 / (1 - ρ))
  have hK' : 0 ≤ K' := hK.trans (le_max_left _ _)
  obtain ⟨C, hC, hrec⟩ := square_growth ρ K' U hρ' hK' hU
  refine ⟨C, hC, ?_⟩
  intro Ω _ E _ X μ _ p hp k f ε P T data
  let M : Moments X μ p k f := ⟨data.mem⟩
  let S := fun j => (fieldSup μ p f j).toReal ^ 2
  let H := fun j => (laterSup μ p k f j).toReal ^ 2
  let D := fun j => (gradSup μ p f j).toReal ^ 2
  let w := fun j => ε j ^ 2
  have hstart : fieldSup μ p f k ≤ 1 := by
    simpa only [fieldSup, ENNReal.ofReal_one] using
      sup_of_pointwise (μ := μ) (p := p) (f k) (data.mem k le_rfl) data.start
  have hgrad : gradSup μ p f k ≤ ENNReal.ofReal 2 := by
    apply sup_of_pointwise _ (grad_mem M le_rfl)
    intro e q
    have h₁ := data.start (e.1 + (X.per k).step e.2) q
    have h₂ := data.start e.1 q
    exact (norm_sub_le _ _).trans (by linarith)
  have hD : D k ≤ 4 := by
    have h := ENNReal.toReal_le_of_le_ofReal (by norm_num : (0 : ℝ) ≤ 2) hgrad
    dsimp only [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (show 0 ≤ (2 : ℝ) by norm_num) (ENNReal.toReal_nonneg (a := gradSup μ p f k)))]
  have hstep j (hj : j < k) : D j ≤ ρ * D (j+1) + K' * (w j * H (j+1)) := by
    have hh := real_gradient_step (gradSup_ne_top M (Nat.succ_le_of_lt hj))
      (laterSup_ne_top M (j+1)) hρ hρ' hK (data.eps_nonneg j hj) (data.grad j hj)
    refine hh.trans ?_
    dsimp only [D, w, H]
    gcongr
    exact le_max_right _ _
  have herror j (hj : j < k) :
      pinSup μ (p / 2) (fun x q => ‖f j x q‖ ^ 2 -
        ∑ y, P j x y * ‖f (j + 1) y q‖ ^ 2) ≤
        ENNReal.ofReal (K' * (D (j+1) + w j * H (j+1))) := by
    refine (real_square_error (gradSup_ne_top M (Nat.succ_le_of_lt hj))
      (laterSup_ne_top M (j+1)) hK (data.eps_nonneg j hj) (data.square j hj)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp only [D, w, H]
    gcongr
    exact le_max_left _ _
  have hS j (hj : j ≤ k) : S j ≤ U *
      (1 + K' * ∑ l ∈ Finset.Ico j k, (D (l+1) + w l * H (l+1))) := by
    let a l := ENNReal.ofReal (K' * (D (l+1) + w l * H (l+1)))
    have ht := telescope (μ := μ) (p := p/2) (by linarith) j k hj (T j) P
      (fun l x q => ‖f l x q‖ ^ 2) U a (data.compose j)
      (by intro x q; rw [data.diag]; simp [kerOne]) (data.row j)
      (fun l _ hl => herror l hl)
    rw [sup_square (by linarith : 0 ≤ p) (data.mem j hj),
      sup_square (by linarith : 0 ≤ p) (data.mem k le_rfl)] at ht
    have hterminal : (pinSup μ p (f k)) ^ 2 ≤ 1 := by
      simpa [fieldSup] using (ENNReal.pow_le_pow_left (n := 2) hstart)
    have hh := ht.trans (mul_le_mul' le_rfl (add_le_add hterminal le_rfl))
    have ha' l : 0 ≤ K' * (D (l+1) + w l * H (l+1)) := by
      dsimp only [D, w, H]
      positivity
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sum_of_nonneg
      (fun l _ => ha' l), ← ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun l _ => ha' l), ← ENNReal.ofReal_mul hU,
      ← Finset.mul_sum] at hh
    dsimp only [S, fieldSup]
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_le_of_le_ofReal (by
      apply mul_nonneg hU
      exact add_nonneg zero_le_one (mul_nonneg hK' (Finset.sum_nonneg fun l _ => by
        dsimp only [D, w, H]
        positivity))) hh
  have hgrowth := hrec k S H D w (fun _ _ => ⟨sq_nonneg _, sq_nonneg _⟩)
    (fun _ _ => sq_nonneg _) (fun j _ t ht h => later_square_bound M j t ht h)
    hD hstep hS
  intro i hi
  have hle : fieldSup μ p f i ≤ laterSup μ p k f i :=
    (Finset.le_sup (f := fieldSup μ p f) (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)).trans
      (le_max_right _ _)
  have hs : (fieldSup μ p f i).toReal ^ 2 ≤ H i := by
    dsimp only [H]
    gcongr
    exact laterSup_ne_top M i
  have hb : 1 ≤ C * Real.exp (C * ∑ l ∈ Finset.Ico i k, w l) := by
    have hsum : 0 ≤ ∑ l ∈ Finset.Ico i k, w l := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he := Real.one_le_exp (mul_nonneg (by linarith : 0 ≤ C) hsum)
    nlinarith
  change fieldSup μ p f i ≤ _
  rw [← ENNReal.ofReal_toReal (fieldSup_ne_top M hi)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [w] at hb ⊢
  have hbound := hs.trans (hgrowth i hi)
  dsimp only [w] at hbound
  by_contra! hn
  have h₁ : 1 ≤ (fieldSup μ p f i).toReal := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
    (ENNReal.toReal_nonneg (a := fieldSup μ p f i))]

end SigmaModel.PinPreliminary

