module

public import Phi44.Proofs.P1.DynExist.MatchCoupling
public import Phi44.Proofs.P1.DynExist.Tent
public import Phi44.Defs.P1.Gibbs

/-!
# Couplings of a limit law with its approximants on a window of sites

The weights `cellWeight δ w a` are the product tents at scale `δ` of the spins `x (w k)`, `k < d`. Laws of fields that converge
locally with all moments (`ConvergesLocallyWithMoments`) have masses of the cells that converge; the matching coupling of
`MatchCoupling` then costs little on the window `w` (Skorokhod's representation, in the form needed for Lemma 13.1).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {d : ℕ}

/-- The weight at `x` of the cell `a ∈ ℤ^d` at scale `δ` of the window `w`. -/
noncomputable def cellWeight (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) (x : Field) : ℝ≥0∞ :=
  ∏ k, ENNReal.ofReal (tent (x (w k) / δ - a k))

theorem measurable_cellWeight (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) :
    Measurable (cellWeight δ w a) := by
  unfold cellWeight
  refine Finset.measurable_prod _ fun k _ => ?_
  exact ENNReal.measurable_ofReal.comp
    (continuous_tent.measurable.comp (by fun_prop))

theorem tsum_cellWeight (δ : ℝ) (w : Fin d → Site) (x : Field) : ∑' a, cellWeight δ w a x = 1 :=
  tsum_tent_pi d (fun k => x (w k) / δ)

theorem abs_lt_one_of_cellWeight_ne_zero {δ : ℝ} {w : Fin d → Site} {a : Fin d → ℤ} {x : Field}
    (h : cellWeight δ w a x ≠ 0) (k : Fin d) : |x (w k) / δ - a k| < 1 := by
  unfold cellWeight at h
  have := (Finset.prod_ne_zero_iff.mp h) k (Finset.mem_univ k)
  refine abs_lt_one_of_tent_ne_zero fun h0 => this ?_
  simp [h0]

theorem abs_sub_lt_of_cellWeight_ne_zero {δ : ℝ} (hδ : 0 < δ) {w : Fin d → Site} {a : Fin d → ℤ} {x x' : Field}
    (h : cellWeight δ w a x ≠ 0) (h' : cellWeight δ w a x' ≠ 0) (k : Fin d) :
    |x (w k) - x' (w k)| < 2 * δ := by
  have h1 := abs_lt_one_of_cellWeight_ne_zero h k
  have h2 := abs_lt_one_of_cellWeight_ne_zero h' k
  rw [abs_lt] at h1 h2
  rw [abs_lt]
  have e1 : x (w k) = δ * (x (w k) / δ) := by field_simp
  have e2 : x' (w k) = δ * (x' (w k) / δ) := by field_simp
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The window `{w k}` as a finite set of sites. -/
noncomputable def windowSet (w : Fin d → Site) : Finset Site := Finset.univ.image w

theorem mem_windowSet (w : Fin d → Site) (k : Fin d) : w k ∈ windowSet w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- `cellWeight` as a function of the spins in the window. -/
noncomputable def cellFun (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) (z : windowSet w → ℝ) : ℝ :=
  ∏ k, tent (z ⟨w k, mem_windowSet w k⟩ / δ - a k)

theorem continuous_cellFun (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) : Continuous (cellFun δ w a) := by
  unfold cellFun
  refine continuous_finsetProd _ fun k _ => continuous_tent.comp ?_
  fun_prop

theorem cellFun_nonneg (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) (z : windowSet w → ℝ) : 0 ≤ cellFun δ w a z :=
  Finset.prod_nonneg fun _ _ => tent_nonneg _

theorem cellFun_le_one (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) (z : windowSet w → ℝ) : cellFun δ w a z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => tent_nonneg _) fun _ _ => tent_le_one _

theorem cellWeight_eq (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) (x : Field) :
    cellWeight δ w a x = ENNReal.ofReal (cellFun δ w a (restrictTo (windowSet w) x)) := by
  unfold cellWeight cellFun
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => tent_nonneg _]
  rfl

theorem polyBounded_cellFun (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) : PolyBounded (cellFun δ w a) :=
  ⟨1, 0, fun z => by simpa [abs_of_nonneg (cellFun_nonneg δ w a z)] using cellFun_le_one δ w a z⟩

variable {Y : ℕ → Type*} [∀ M, MeasurableSpace (Y M)]

/-- The `lintegral` of a nonnegative continuous function of finitely many spins converges along a sequence of laws that
converge locally with all moments. -/
theorem tendsto_lintegral_restrict {ν : ∀ M, Measure (Y M)} {p : ∀ M, Y M → Field} (hp : ∀ M, Measurable (p M))
    {μ : Measure Field} (hconv : ConvergesLocallyWithMoments (fun M => (ν M).map (p M)) μ) (s : Finset Site)
    (F : (s → ℝ) → ℝ) (hF : Continuous F) (hpb : PolyBounded F) (hnn : ∀ z, 0 ≤ F z) :
    ∫⁻ x, ENNReal.ofReal (F (restrictTo s x)) ∂μ < ⊤ ∧
    Tendsto (fun M => ∫⁻ y, ENNReal.ofReal (F (restrictTo s (p M y))) ∂ν M) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (F (restrictTo s x)) ∂μ)) := by
  obtain ⟨hint, hevent, htend⟩ := hconv s F hF hpb
  have hmeas : Measurable fun x : Field => ENNReal.ofReal (F (restrictTo s x)) :=
    ENNReal.measurable_ofReal.comp (hF.measurable.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hform : ∀ (m : Measure Field), Integrable (fun x => F (restrictTo s x)) m →
      ∫⁻ x, ENNReal.ofReal (F (restrictTo s x)) ∂m = ENNReal.ofReal (∫ x, F (restrictTo s x) ∂m) := fun m hm => by
    rw [ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall fun x => hnn _)]
  refine ⟨by rw [hform μ hint]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [hform μ hint]
  refine (ENNReal.tendsto_ofReal htend).congr' ?_
  filter_upwards [hevent] with M hM
  rw [← hform _ hM, lintegral_map hmeas (hp M)]

/-- The mass of the cell `a`, seen from the `M`-th approximant, converges. -/
theorem tendsto_cellMass (δ : ℝ) (w : Fin d → Site) (a : Fin d → ℤ) {ν : ∀ M, Measure (Y M)}
    {p : ∀ M, Y M → Field} (hp : ∀ M, Measurable (p M)) {μ : Measure Field}
    (hconv : ConvergesLocallyWithMoments (fun M => (ν M).map (p M)) μ) :
    Tendsto (fun M => ∫⁻ y, cellWeight δ w a (p M y) ∂ν M) atTop (𝓝 (∫⁻ x, cellWeight δ w a x ∂μ)) := by
  have := (tendsto_lintegral_restrict hp hconv (windowSet w) (cellFun δ w a) (continuous_cellFun δ w a)
    (polyBounded_cellFun δ w a) (cellFun_nonneg δ w a)).2
  simpa only [cellWeight_eq] using this

/-- The unmatched mass tends to `0`. -/
theorem tendsto_unmatched (δ : ℝ) (w : Fin d → Site) {ν : ∀ M, Measure (Y M)}
    {p : ∀ M, Y M → Field} (hp : ∀ M, Measurable (p M)) {μ : Measure Field} [IsProbabilityMeasure μ]
    (hconv : ConvergesLocallyWithMoments (fun M => (ν M).map (p M)) μ) :
    Tendsto (fun M => 1 - ∑' a, min (∫⁻ x, cellWeight δ w a x ∂μ) (∫⁻ y, cellWeight δ w a (p M y) ∂ν M)) atTop
      (𝓝 0) := by
  have hsum : ∑' a, ∫⁻ x, cellWeight δ w a x ∂μ = 1 := by
    rw [← lintegral_tsum fun a => (measurable_cellWeight δ w a).aemeasurable]
    simp [tsum_cellWeight]
  have key : Tendsto (fun M => ∑' a, min (∫⁻ x, cellWeight δ w a x ∂μ) (∫⁻ y, cellWeight δ w a (p M y) ∂ν M))
      atTop (𝓝 1) := by
    simp_rw [← lintegral_count]
    have := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure (Fin d → ℤ)))
      (F := fun M a => min (∫⁻ x, cellWeight δ w a x ∂μ) (∫⁻ y, cellWeight δ w a (p M y) ∂ν M))
      (f := fun a => ∫⁻ x, cellWeight δ w a x ∂μ) (fun a => ∫⁻ x, cellWeight δ w a x ∂μ)
      (fun M => measurable_of_countable _) (fun M => Filter.Eventually.of_forall fun a => min_le_left _ _)
      (by rw [lintegral_count, hsum]; exact ENNReal.one_ne_top)
      (Filter.Eventually.of_forall fun a => by
        have := tendsto_cellMass δ w a hp hconv
        simpa using (tendsto_const_nhds (x := ∫⁻ x, cellWeight δ w a x ∂μ)).min this)
    rwa [lintegral_count, hsum] at this
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) key (Or.inl ENNReal.one_ne_top)
  simpa using this

/-- The squared norm of the window spins. -/
noncomputable def winSq (w : Fin d → Site) (x : Field) : ℝ := ∑ k, x (w k) ^ 2

/-- The squared distance of the window spins of two fields. -/
noncomputable def winCost (w : Fin d → Site) (x x' : Field) : ℝ := ∑ k, (x (w k) - x' (w k)) ^ 2

theorem winSq_nonneg (w : Fin d → Site) (x : Field) : 0 ≤ winSq w x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem winCost_le (w : Fin d → Site) (x x' : Field) : winCost w x x' ≤ 2 * winSq w x + 2 * winSq w x' := by
  unfold winCost winSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (x (w k) + x' (w k))]

/-- `winSq` as a function of the spins in the window. -/
noncomputable def winSqF (w : Fin d → Site) (z : windowSet w → ℝ) : ℝ :=
  ∑ k, z ⟨w k, mem_windowSet w k⟩ ^ 2

theorem winSq_eq (w : Fin d → Site) (x : Field) : winSq w x = winSqF w (restrictTo (windowSet w) x) := rfl

theorem measurable_winSq (w : Fin d → Site) : Measurable (winSq w) := by
  unfold winSq; fun_prop

theorem polyBounded_sq_winSqF (w : Fin d → Site) : PolyBounded fun z => (2 * winSqF w z) ^ 2 := by
  refine ⟨4 * (d : ℝ) ^ 2, 4, fun z => ?_⟩
  have h1 : ∀ k : Fin d, z ⟨w k, mem_windowSet w k⟩ ^ 2 ≤ (1 + ∑ i, |z i|) ^ 2 := by
    intro k
    have : |z ⟨w k, mem_windowSet w k⟩| ≤ ∑ i, |z i| :=
      Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h0 := abs_nonneg (z ⟨w k, mem_windowSet w k⟩)
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have h2 : winSqF w z ≤ d * (1 + ∑ i, |z i|) ^ 2 := by
    unfold winSqF
    calc ∑ k, z ⟨w k, mem_windowSet w k⟩ ^ 2 ≤ ∑ _k : Fin d, (1 + ∑ i, |z i|) ^ 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = d * (1 + ∑ i, |z i|) ^ 2 := by simp
  have h3 : 0 ≤ winSqF w z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg (sq_nonneg _)]
  calc (2 * winSqF w z) ^ 2 ≤ (2 * (d * (1 + ∑ i, |z i|) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 4 * (d : ℝ) ^ 2 * (1 + ∑ i, |z i|) ^ 4 := by ring

theorem continuous_sq_winSqF (w : Fin d → Site) : Continuous fun z => (2 * winSqF w z) ^ 2 := by
  unfold winSqF; fun_prop

/-- A lower bound by truncation: an integral against a part `μr ≤ μ` of small mass. -/
theorem lintegral_le_trunc {X : Type*} [MeasurableSpace X] {μ μr : Measure X} (h : μr ≤ μ) (G : X → ℝ≥0∞)
    (hG : Measurable G) (K : ℝ≥0∞) (hK0 : K ≠ 0) (hKt : K ≠ ⊤) :
    ∫⁻ x, G x ∂μr ≤ K * μr Set.univ + K⁻¹ * ∫⁻ x, G x ^ 2 ∂μ := by
  have hpt : ∀ x, G x ≤ K + K⁻¹ * G x ^ 2 := by
    intro x
    by_cases hx : G x ≤ K
    · exact hx.trans le_self_add
    · have hx := not_le.mp hx
      refine le_add_left ?_
      rcases eq_or_ne (G x) ⊤ with ht | ht
      · rw [ht]; simp [ENNReal.inv_ne_zero.mpr hKt]
      · calc G x = K⁻¹ * K * G x := by
              rw [ENNReal.inv_mul_cancel hK0 hKt, one_mul]
          _ ≤ K⁻¹ * G x * G x := by gcongr
          _ = K⁻¹ * G x ^ 2 := by ring
  calc ∫⁻ x, G x ∂μr ≤ ∫⁻ x, (K + K⁻¹ * G x ^ 2) ∂μr := lintegral_mono hpt
    _ = K * μr Set.univ + K⁻¹ * ∫⁻ x, G x ^ 2 ∂μr := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hG.pow_const 2)]
    _ ≤ K * μr Set.univ + K⁻¹ * ∫⁻ x, G x ^ 2 ∂μ := by
        gcongr

/-- **Skorokhod-type coupling on a window.** If laws converge locally with all moments, then eventually there are couplings
of the limit and of the `M`-th law under which the window spins are within `ε` in `L²` (in the sense `∫ ∑ₖ (xₖ − yₖ)² ≤ ε`). -/
theorem exists_window_coupling {ν : ∀ M, Measure (Y M)} [∀ M, IsProbabilityMeasure (ν M)]
    {p : ∀ M, Y M → Field} (hp : ∀ M, Measurable (p M)) {μ : Measure Field} [IsProbabilityMeasure μ]
    (hconv : ConvergesLocallyWithMoments (fun M => (ν M).map (p M)) μ) (w : Fin d → Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∃ π : Measure (Field × Y M), π.map Prod.fst = μ ∧ π.map Prod.snd = ν M ∧
      ∫⁻ z, ENNReal.ofReal (winCost w z.1 (p M z.2)) ∂π ≤ ENNReal.ofReal ε := by
  obtain ⟨hJ, hJt⟩ := tendsto_lintegral_restrict hp hconv (windowSet w) _ (continuous_sq_winSqF w)
    (polyBounded_sq_winSqF w) (fun z => sq_nonneg _)
  set J : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ((2 * winSqF w (restrictTo (windowSet w) x)) ^ 2) ∂μ with hJdef
  set Jr : ℝ := J.toReal with hJr
  have hJeq : J = ENNReal.ofReal Jr := (ENNReal.ofReal_toReal hJ.ne).symm
  have hJr0 : 0 ≤ Jr := ENNReal.toReal_nonneg
  -- the scale
  set δ : ℝ := min 1 (ε / (2 * (4 * d + 2 * Jr + 1))) with hδ
  have hden : 0 < 2 * (4 * (d : ℝ) + 2 * Jr + 1) := by positivity
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (4 * d + 2 * Jr + 1)) := min_le_right _ _
  have hδ3 : δ * (4 * d + 2 * Jr + 1) ≤ ε / 2 := by
    have := (le_div_iff₀ hden).mp hδ2
    linarith
  -- unmatched mass small, moments bounded
  have hr : ∀ᶠ M in atTop, 1 - ∑' a, min (∫⁻ x, cellWeight δ w a x ∂μ) (∫⁻ y, cellWeight δ w a (p M y) ∂ν M) <
      ENNReal.ofReal (ε * δ / 4) := (tendsto_unmatched δ w hp hconv).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hmom : ∀ᶠ M in atTop, ∫⁻ y, ENNReal.ofReal ((2 * winSqF w (restrictTo (windowSet w) (p M y))) ^ 2) ∂ν M <
      J + 1 := hJt.eventually (gt_mem_nhds (ENNReal.lt_add_right hJ.ne one_ne_zero))
  filter_upwards [hr, hmom] with M hrM hmomM
  obtain ⟨π, μr, νr, h1, h2, hμr, hνr, hμu, hνu, hcost⟩ := exists_matching_coupling μ (ν M)
    (cellWeight δ w) (fun a y => cellWeight δ w a (p M y)) (measurable_cellWeight δ w)
    (fun a => (measurable_cellWeight δ w a).comp (hp M)) (tsum_cellWeight δ w) (fun y => tsum_cellWeight δ w (p M y))
  refine ⟨π, h1, h2, ?_⟩
  set r : ℝ≥0∞ := 1 - ∑' a, min (∫⁻ x, cellWeight δ w a x ∂μ) (∫⁻ y, cellWeight δ w a (p M y) ∂ν M) with hrdef
  have hGm : Measurable fun x : Field => ENNReal.ofReal (2 * winSq w x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_winSq w))
  have hHm : Measurable fun y : Y M => ENNReal.ofReal (2 * winSq w (p M y)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_winSq w).comp (hp M)))
  have hbound := hcost (ENNReal.ofReal (4 * δ ^ 2 * d))
    (fun z => ENNReal.ofReal (winCost w z.1 (p M z.2))) (fun x => ENNReal.ofReal (2 * winSq w x))
    (fun y => ENNReal.ofReal (2 * winSq w (p M y))) hGm hHm
    (fun a x y hx hy => by
      refine ENNReal.ofReal_le_ofReal ?_
      unfold winCost
      calc ∑ k, (x (w k) - p M y (w k)) ^ 2 ≤ ∑ _k : Fin d, 4 * δ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have := abs_sub_lt_of_cellWeight_ne_zero hδ0 hx hy k
            have h0 := abs_nonneg (x (w k) - p M y (w k))
            nlinarith [sq_abs (x (w k) - p M y (w k))]
        _ = 4 * δ ^ 2 * d := by simp; ring)
    (fun x y => by
      rw [← ENNReal.ofReal_add (by have := winSq_nonneg w x; positivity)
        (by have := winSq_nonneg w (p M y); positivity)]
      exact ENNReal.ofReal_le_ofReal (winCost_le w x (p M y)))
  refine hbound.trans ?_
  -- bound the unmatched parts by truncation
  set K : ℝ≥0∞ := ENNReal.ofReal δ⁻¹ with hK
  have hK0 : K ≠ 0 := by simp [hK, hδ0]
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKinv : K⁻¹ = ENNReal.ofReal δ := by
    rw [hK, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hδ0), inv_inv]
  have hG2 : ∫⁻ x, (ENNReal.ofReal (2 * winSq w x)) ^ 2 ∂μ = J := by
    rw [hJdef]; refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_pow (by have := winSq_nonneg w x; positivity), winSq_eq]
  have hH2 : ∫⁻ y, (ENNReal.ofReal (2 * winSq w (p M y))) ^ 2 ∂ν M <  J + 1 := by
    refine lt_of_eq_of_lt ?_ hmomM
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_pow (by have := winSq_nonneg w (p M y); positivity), winSq_eq]
  have t1 := lintegral_le_trunc hμr _ hGm K hK0 hKt
  have t2 := lintegral_le_trunc hνr _ hHm K hK0 hKt
  rw [hG2, hKinv] at t1
  rw [hKinv] at t2
  have hKr : K * r ≤ ENNReal.ofReal (ε / 4) := by
    calc K * r ≤ K * ENNReal.ofReal (ε * δ / 4) := by gcongr
      _ = ENNReal.ofReal (δ⁻¹ * (ε * δ / 4)) := by rw [hK, ← ENNReal.ofReal_mul (inv_pos.mpr hδ0).le]
      _ = ENNReal.ofReal (ε / 4) := by rw [show δ⁻¹ * (ε * δ / 4) = ε / 4 by field_simp]
  rw [hμu] at t1
  rw [hνu] at t2
  have e1 : ENNReal.ofReal δ * J = ENNReal.ofReal (δ * Jr) := by
    rw [hJeq, ← ENNReal.ofReal_mul hδ0.le]
  have e2 : ENNReal.ofReal δ * (J + 1) = ENNReal.ofReal (δ * (Jr + 1)) := by
    have : J + 1 = ENNReal.ofReal (Jr + 1) := by
      rw [ENNReal.ofReal_add hJr0 zero_le_one, ENNReal.ofReal_one, hJeq]
    rw [this, ← ENNReal.ofReal_mul hδ0.le]
  have hfin : ENNReal.ofReal (4 * δ ^ 2 * d) + (K * r + ENNReal.ofReal δ * J) +
      (K * r + ENNReal.ofReal δ * (J + 1)) ≤ ENNReal.ofReal ε := by
    rw [e1, e2]
    calc _ ≤ ENNReal.ofReal (4 * δ ^ 2 * d) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (δ * Jr)) +
          (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (δ * (Jr + 1))) := by gcongr
      _ = ENNReal.ofReal (4 * δ ^ 2 * d + (ε / 4 + δ * Jr) + (ε / 4 + δ * (Jr + 1))) := by
          have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [mul_nonneg hδ0.le hd, mul_nonneg (sub_nonneg.mpr hδ1) (mul_nonneg hδ0.le hd)]
  exact (add_le_add (add_le_add le_rfl t1) (t2.trans (add_le_add le_rfl (mul_le_mul' le_rfl hH2.le)))).trans hfin

end Phi44.Proofs.DynExist
