module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.RowKernel
public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-! Integrating one row of a closed path for `CountStripLaw`, L7295–L7302. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ExcessHilbertSchmidt

noncomputable section

variable {X : Type*}

section Convolution

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- Compose real kernels by integrating the intermediate row. -/
def composeRows (μ : Measure X) (k l : X × X → ℝ) (p : X × X) : ℝ :=
  ∫ y, k (p.1, y) * l (y, p.2) ∂μ

private theorem composeRows_assoc {k l m : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hm : Continuous m) :
    composeRows μ (composeRows μ k l) m = composeRows μ k (composeRows μ l m) := by
  funext p
  let F (x y : X) := k (p.1, x) * l (x, y) * m (y, p.2)
  have hc : Continuous (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := by
      simp only [composeRows, F, integral_mul_const]
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := (integral_integral_swap hi).symm
    _ = _ := by simp only [composeRows, F, mul_assoc, integral_const_mul]

end Convolution

private theorem map_snd_withDensity {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (ρ : Measure α) (ν : Measure γ) [SFinite ρ] [SFinite ν]
    {f : α × γ → ℝ≥0∞} (hf : Measurable f) :
    ((ρ.prod ν).withDensity f).map Prod.snd =
      ν.withDensity (fun y => ∫⁻ x, f (x, y) ∂ρ) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_snd hs), ← lintegral_indicator hs,
    lintegral_prod_symm' _ (hf.indicator (measurable_snd hs))]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s
  · simp [hy]
  · simp [hy]

/-- The path on consecutive rows, closed by the kernel supplied for the discarded segment. -/
@[expose] def closedPath {a : ℕ} (k l : X × X → ℝ) (q : Fin (a + 1) → X) : ℝ :=
  (∏ i : Fin a, k (q i.castSucc, q i.succ)) * l (q (Fin.last a), q 0)

theorem continuous_closedPath [TopologicalSpace X] {a : ℕ} {k l : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) : Continuous (closedPath (a := a) k l) := by
  unfold closedPath
  fun_prop

theorem closedPath_nonneg {a : ℕ} {k l : X × X → ℝ} (hk : ∀ p, 0 ≤ k p)
    (hl : ∀ p, 0 ≤ l p) (q : Fin (a + 1) → X) : 0 ≤ closedPath k l q :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hk _) (hl _)

private theorem closedPath_snoc {a : ℕ} (k l : X × X → ℝ)
    (q : Fin (a + 1) → X) (x : X) :
    closedPath k l (Fin.snoc q x) =
      (∏ i : Fin a, k (q i.castSucc, q i.succ)) * (k (q (Fin.last a), x) * l (x, q 0)) := by
  simp only [closedPath, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
    Fin.succ_last, Fin.snoc_last]
  rw [show (0 : Fin (a + 2)) = (0 : Fin (a + 1)).castSucc from rfl, Fin.snoc_castSucc]
  rw [mul_assoc]

section Marginal

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem lintegral_closedPath_snoc {a : ℕ} {k l : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hk₀ : ∀ p, 0 ≤ k p) (hl₀ : ∀ p, 0 ≤ l p)
    (q : Fin (a + 1) → X) :
    (∫⁻ x, ENNReal.ofReal (closedPath k l (Fin.snoc q x)) ∂μ) =
      ENNReal.ofReal (closedPath k (composeRows μ k l) q) := by
  let c := ∏ i : Fin a, k (q i.castSucc, q i.succ)
  let g (x : X) := k (q (Fin.last a), x) * l (x, q 0)
  have hc : 0 ≤ c := Finset.prod_nonneg fun _ _ => hk₀ _
  have hg : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hk₀ _) (hl₀ _)
  have hcont : Continuous (fun x => c * g x) := by dsimp [g]; fun_prop
  have hi := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  simp only [closedPath_snoc]
  change (∫⁻ x, ENNReal.ofReal (c * g x) ∂μ) = ENNReal.ofReal (c * ∫ x, g x ∂μ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_nonneg hc (hg x)),
    integral_const_mul]

private theorem map_dropLast {a : ℕ} {k l : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hk₀ : ∀ p, 0 ≤ k p) (hl₀ : ∀ p, 0 ≤ l p) :
    ((Measure.pi fun _ : Fin (a + 2) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath k l q))).map
        (fun q i => q (Fin.castSucc i : Fin (a + 2))) =
    (Measure.pi fun _ : Fin (a + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath k (composeRows μ k l) q)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 2) => X) (Fin.last (a + 1))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (a + 2) => μ) (Fin.last (a + 1))
  let F (p : X × (Fin (a + 1) → X)) := ENNReal.ofReal (closedPath k l (e.symm p))
  have hF : Measurable F := (continuous_closedPath hk hl).measurable.ennreal_ofReal.comp
    e.symm.measurable
  have hdrop (q : Fin (a + 2) → X) : (fun i => q i.castSucc) = (e q).2 := by
    change (fun i => q i.castSucc) = fun i => q ((Fin.last (a + 1)).succAbove i)
    rw [Fin.succAbove_last]
  have hsnoc (p : X × (Fin (a + 1) → X)) : e.symm p = Fin.snoc p.2 p.1 := by
    exact Fin.insertNth_last' p.1 p.2
  rw [show (fun (q : Fin (a + 2) → X) (i : Fin (a + 1)) => q i.castSucc) =
    Prod.snd ∘ e from funext hdrop]
  change Measure.map (Prod.snd ∘ e) ((Measure.pi fun _ => μ).withDensity
    (fun q => ENNReal.ofReal (closedPath k l q))) = _
  rw [← Measure.map_map measurable_snd e.measurable]
  have hmap := Bg.LawTower.map_withDensity_comp he hF
  change Measure.map e ((Measure.pi fun _ => μ).withDensity (F ∘ e)) = _ at hmap
  have hcomp : (F ∘ e) = fun q => ENNReal.ofReal (closedPath k l q) := by
    funext q
    simp [F]
  rw [← hcomp, hmap, map_snd_withDensity _ _ hF]
  congr 1
  funext q
  simp only [F, hsnoc]
  exact lintegral_closedPath_snoc hk hl hk₀ hl₀ q

/-- Restrict to the initial rows of the path. -/
@[expose] def prefixRows {a t : ℕ} (h : a + 1 ≤ t) (q : Fin t → X) : Fin (a + 1) → X :=
  fun i => q (i.castLE h)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem measurable_prefixRows {a t : ℕ} (h : a + 1 ≤ t) :
    Measurable (prefixRows (X := X) h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem map_closedPath_prefix (k : ℕ → X × X → ℝ) (hk : ∀ j, Continuous (k j))
    (hk₀ : ∀ j p, 0 ≤ k j p) (hstep : ∀ j, composeRows μ (k 0) (k j) = k (j + 1))
    (a d j : ℕ) :
    ((Measure.pi fun _ : Fin (a + d + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath (k 0) (k j) q))).map
        (prefixRows (a := a) (by omega)) =
    (Measure.pi fun _ : Fin (a + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath (k 0) (k (j + d)) q)) := by
  induction d generalizing j with
  | zero =>
    have h : prefixRows (X := X) (a := a) (t := a + 0 + 1) (by omega) = id := by
      funext q i
      rfl
    rw [h, Measure.map_id]
    rfl
  | succ d ih =>
    let drop (q : Fin (a + d + 2) → X) (i : Fin (a + d + 1)) := q i.castSucc
    have hd : Measurable drop := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcomp : prefixRows (a := a) (t := a + (d + 1) + 1) (by omega) =
        prefixRows (a := a) (t := a + d + 1) (by omega) ∘ drop := by
      funext q i
      rfl
    rw [hcomp, ← Measure.map_map (measurable_prefixRows _) hd]
    have hdrop : ((Measure.pi fun _ : Fin (a + d + 2) => μ).withDensity
        (fun q => ENNReal.ofReal (closedPath (k 0) (k j) q))).map drop =
        (Measure.pi fun _ : Fin (a + d + 1) => μ).withDensity
          (fun q => ENNReal.ofReal (closedPath (k 0) (k (j + 1)) q)) := by
      rw [← hstep j]
      exact map_dropLast (hk 0) (hk j) (hk₀ 0) (hk₀ j)
    calc
      _ = ((Measure.pi fun _ : Fin (a + d + 1) => μ).withDensity
          (fun q => ENNReal.ofReal (closedPath (k 0) (k (j + 1)) q))).map
            (prefixRows (a := a) (by omega)) := congrArg (Measure.map _) hdrop
      _ = _ := by
        simpa only [Nat.add_right_comm j 1 d, Nat.add_assoc] using ih (j + 1)

end Marginal

private theorem kernel_succ_right {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (j : ℕ) :
    (fun p : Row n w × Row n w => D.kernel (j + 2) p.1 p.2) =
      composeRows (productUnif (Fin w) n) (fun p => D.kernel (j + 1) p.1 p.2)
        (fun p => D.kernel 1 p.1 p.2) := by
  funext p
  let ν := productUnif (Fin w) n
  let K := Bg.kernelPow ν (rowTransferKernel (n := n) (w := w) β) (j + 1)
  have h (y : Row n w) : K (p.1, y) * rowTransferKernel β (y, p.2) =
      ((K (p.1, y)).re * (rowTransferKernel β (y, p.2)).re : ℝ) := by
    rw [Complex.ofReal_mul, ofReal_rowKernel]
    congr 1
    exact (ofReal_iteratedRowKernel β (j + 1) (p.1, y)).symm
  change (Bg.kernelComp ν K (rowTransferKernel β) p).re / ‖D.operator‖ ^ (j + 2) = _
  simp only [Bg.kernelComp, h, integral_complex_ofReal, Complex.ofReal_re]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  change _ = ((K (p.1, y)).re / ‖D.operator‖ ^ (j + 1)) *
    ((rowTransferKernel β (y, p.2)).re / ‖D.operator‖ ^ 1)
  rw [div_mul_div_comm, ← pow_add]

theorem kernel_succ_left {n w : ℕ} {β : ℝ} [IsProbabilityMeasure (productUnif (Fin w) n)]
    (D : CountSpectrum n β w) (j : ℕ) :
    composeRows (productUnif (Fin w) n) (fun p => D.kernel 1 p.1 p.2)
      (fun p => D.kernel (j + 1) p.1 p.2) =
        fun p => D.kernel (j + 2) p.1 p.2 := by
  induction j with
  | zero => exact (kernel_succ_right D 0).symm
  | succ j ih =>
    have h := kernel_succ_right D j
    change composeRows (productUnif (Fin w) n) (fun p => D.kernel 1 p.1 p.2)
      (fun p => D.kernel (j + 2) p.1 p.2) = (fun p => D.kernel (j + 3) p.1 p.2)
    conv_lhs => rw [h]
    rw [← composeRows_assoc (continuous_kernel D le_rfl)
      (continuous_kernel D (by omega : 1 ≤ j + 1)) (continuous_kernel D le_rfl), ih]
    exact (kernel_succ_right D (j + 1)).symm

theorem kernel_nonneg {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (j : ℕ)
    (p : Row n w × Row n w) : 0 ≤ D.kernel (j + 1) p.1 p.2 := by
  induction j generalizing p with
  | zero =>
    exact div_nonneg (rowKernelReal_pos β p).le (pow_nonneg D.norm_pos.le _)
  | succ j ih =>
    have h := congrFun (kernel_succ_right D j) p
    rw [h]
    exact integral_nonneg fun y => mul_nonneg (ih (p.1, y))
      (div_nonneg (rowKernelReal_pos β (y, p.2)).le (pow_nonneg D.norm_pos.le _))

end

end SigmaModel.ExcessHilbertSchmidt

