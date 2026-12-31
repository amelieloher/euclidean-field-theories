module

public import SigmaModel.Proofs.Moves.InitialSelectors.Flow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# CompactNoiseCandidate: the explicit flow and weight (P2:L1716–1720)

The observation flows towards the unit block mean for the time `η κ₁(‖m‖)`, where `κ₁` is one
above `1/2` and zero below `1/4`. The ambient formulas of the flow and of the selection weight
are smooth in the mean `m` and in the observation, also at `m = 0`.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesInitialSelectors

variable {n : ℕ}

/-! ### The cutoff of the mean length -/

/-- One above length `1/2` and zero below `1/4`. -/
@[expose] noncomputable def meanCut (m : Amb n) : ℝ :=
  Real.smoothTransition ((‖m‖ ^ 2 - 1 / 16) / (3 / 16))

theorem meanCut_eq_zero {m : Amb n} (h : ‖m‖ ≤ 1 / 4) : meanCut m = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [norm_nonneg m]

theorem meanCut_eq_one {m : Amb n} (h : 1 / 2 ≤ ‖m‖) : meanCut m = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem meanCut_nonneg (m : Amb n) : 0 ≤ meanCut m := Real.smoothTransition.nonneg _

theorem meanCut_le_one (m : Amb n) : meanCut m ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_meanCut : ContDiff ℝ (⊤ : ℕ∞) (meanCut : Amb n → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem meanCut_map (o : Amb n ≃ₗᵢ[ℝ] Amb n) (m : Amb n) : meanCut (o m) = meanCut m := by
  simp [meanCut]

theorem contDiffAt_hat {m : Amb n} (h : m ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) m :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

theorem norm_hat {m : Amb n} (h : m ≠ 0) : ‖hat m‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem hat_coe (v : Sph n) : hat (v : Amb n) = v := by
  rw [hat, norm_eq_of_mem_sphere, inv_one, one_smul]

/-! ### The flow -/

/-- The ambient formula of the flow of `v` towards the direction of `m`. -/
@[expose] noncomputable def flowForm (η : ℝ) (m v : Amb n) : Amb n :=
  (Real.cosh (η * meanCut m) + inner ℝ (hat m) v * Real.sinh (η * meanCut m))⁻¹ •
    (v - inner ℝ (hat m) v • hat m +
      (inner ℝ (hat m) v * Real.cosh (η * meanCut m) + Real.sinh (η * meanCut m)) • hat m)

theorem flowForm_of_time_zero {η : ℝ} {m : Amb n} (h : η * meanCut m = 0) (v : Amb n) :
    flowForm η m v = v := by
  simp [flowForm, h]

/-- An open set on which the formula is smooth. -/
@[expose] def flowDomain (n : ℕ) : Set ((ℝ × Amb n) × Amb n) :=
  {x | ‖x.1.2‖ < 1 / 4} ∪
    {x | x.1.2 ≠ 0 ∧ Real.cosh (x.1.1 * meanCut x.1.2) +
      inner ℝ (hat x.1.2) x.2 * Real.sinh (x.1.1 * meanCut x.1.2) ≠ 0}

theorem isOpen_flowDomain : IsOpen (flowDomain n) := by
  refine (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst))
    continuous_const).union ?_
  have hU : IsOpen {x : (ℝ × Amb n) × Amb n | x.1.2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const
  refine ContinuousOn.isOpen_inter_preimage
    (f := fun x : (ℝ × Amb n) × Amb n => Real.cosh (x.1.1 * meanCut x.1.2) +
      inner ℝ (hat x.1.2) x.2 * Real.sinh (x.1.1 * meanCut x.1.2))
    (t := {r : ℝ | r ≠ 0}) ?_ hU isOpen_ne
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hm : ContinuousAt (fun x : (ℝ × Amb n) × Amb n => hat x.1.2) x :=
    (contDiffAt_hat hx).continuousAt.comp (f := fun x : (ℝ × Amb n) × Amb n => x.1.2)
      (continuous_snd.comp continuous_fst).continuousAt
  have ha : Continuous fun x : (ℝ × Amb n) × Amb n => x.1.1 * meanCut x.1.2 :=
    (continuous_fst.comp continuous_fst).mul
      (contDiff_meanCut.continuous.comp (continuous_snd.comp continuous_fst))
  exact (Real.continuous_cosh.comp ha).continuousAt.add
    ((hm.inner continuous_snd.continuousAt).mul (Real.continuous_sinh.comp ha).continuousAt)

theorem contDiffOn_flowForm :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => flowForm x.1.1 x.1.2 x.2)
      (flowDomain n) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => x.2) x :=
    contDiff_snd.contDiffAt
  rcases hx with hx | hx
  · refine hv.congr_of_eventuallyEq ?_
    have ho : IsOpen {x : (ℝ × Amb n) × Amb n | ‖x.1.2‖ < 1 / 4} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst)) continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    exact flowForm_of_time_zero (by rw [meanCut_eq_zero (le_of_lt hy), mul_zero]) _
  · have hm : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => x.1.2) x :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × Amb n) × Amb n => hat x.1.2) x :=
      ContDiffAt.comp (g := (hat : Amb n → Amb n))
        (f := fun x : (ℝ × Amb n) × Amb n => x.1.2) x (contDiffAt_hat hx.1) hm
    have ha : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × Amb n) × Amb n => x.1.1 * meanCut x.1.2) x :=
      (contDiff_fst.comp contDiff_fst).contDiffAt.mul (contDiff_meanCut.contDiffAt.comp x hm)
    have hc := hz.inner ℝ hv
    have hC := Real.contDiff_cosh.contDiffAt.comp x ha
    have hS := Real.contDiff_sinh.contDiffAt.comp x ha
    exact ((hC.add (hc.mul hS)).inv hx.2).smul
      ((hv.sub (hc.smul hz)).add (((hc.mul hC).add hS).smul hz))

theorem mem_flowDomain (η : ℝ) (m : Amb n) (v : Sph n) :
    ((η, m), (v : Amb n)) ∈ flowDomain n := by
  by_cases h : m = 0
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨h, (flow_den_pos _ ⟨hat m, mem_sphere_zero_iff_norm.mpr (norm_hat h)⟩ v).ne'⟩

/-! ### The flow as a map of the sphere -/

/-- The direction of the mean, with a fixed value at zero. -/
@[expose] noncomputable def dir (hn : 3 ≤ n) (m : Amb n) : Sph n :=
  if h : m = 0 then
    ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  else unitSpin m h

theorem dir_coe (hn : 3 ≤ n) {m : Amb n} (h : m ≠ 0) : (dir hn m : Amb n) = hat m := by
  rw [dir, dite_eq_right h]
  rfl

/-- The flow towards the direction of `m` for the time `η meanCut m`. -/
@[expose] noncomputable def spinMap (hn : 3 ≤ n) (η : ℝ) (m : Amb n) : Sph n ≃ Sph n :=
  flowSphere hn (η * meanCut m) (dir hn m)

theorem spinMap_coe (hn : 3 ≤ n) (η : ℝ) (m : Amb n) (v : Sph n) :
    (spinMap hn η m v : Amb n) = flowForm η m v := by
  by_cases h : m = 0
  · have h0 : η * meanCut m = 0 := by
      rw [meanCut_eq_zero (by simp [h]), mul_zero]
    rw [flowForm_of_time_zero h0, spinMap, h0, flowSphere_zero]
    rfl
  · rw [spinMap, flowSphere_coe]
    simp only [projectedFlow, flowForm, one_mul, dir_coe hn h]

theorem spinMap_symm (hn : 3 ≤ n) (η : ℝ) (m : Amb n) :
    (spinMap hn η m).symm = spinMap hn (-η) m := by
  rw [spinMap, flowSphere_symm, spinMap, neg_mul]

theorem spinMap_zero (hn : 3 ≤ n) (m : Amb n) (v : Sph n) : spinMap hn 0 m v = v := by
  rw [spinMap, zero_mul, flowSphere_zero]
  rfl

theorem spinMap_rot (hn : 3 ≤ n) (o : Amb n ≃ₗᵢ[ℝ] Amb n) (η : ℝ) (m : Amb n) (v : Sph n) :
    spinMap hn η (o m) (rotSpin o v) = rotSpin o (spinMap hn η m v) := by
  apply Subtype.ext
  rw [spinMap_coe]
  change flowForm η (o m) (o v) = o (spinMap hn η m v : Amb n)
  have hh : hat (o m) = o (hat m) := by simp [hat]
  rw [spinMap_coe]
  simp only [flowForm, meanCut_map, hh, o.inner_map_map, map_smul, map_add, map_sub]

theorem continuous_spinMap (hn : 3 ≤ n) {α : Type*} [TopologicalSpace α] {η : α → ℝ}
    {m : α → Amb n} {v : α → Sph n} (hη : Continuous η) (hm : Continuous m) (hv : Continuous v) :
    Continuous fun x => spinMap hn (η x) (m x) (v x) := by
  have h : Continuous fun x => flowForm (η x) (m x) (v x : Amb n) :=
    contDiffOn_flowForm.continuousOn.comp_continuous
      (f := fun x => ((η x, m x), (v x : Amb n)))
      ((hη.prodMk hm).prodMk (continuous_subtype_val.comp hv))
      fun x => mem_flowDomain _ _ _
  refine Continuous.subtype_mk ?_ (fun x => (spinMap hn (η x) (m x) (v x)).2) |>.congr
    fun x => rfl
  exact h.congr fun x => (spinMap_coe hn _ _ _).symm

/-! ### The selection weight -/

/-- Zero up to chord `δ` and from chord `3ν`, one between `2δ` and `2ν`; `s` is the squared
chord. -/
@[expose] noncomputable def chordWeight (δ ν s : ℝ) : ℝ :=
  Real.smoothTransition ((s - δ ^ 2) / (3 * δ ^ 2)) *
    Real.smoothTransition ((9 * ν ^ 2 - s) / (5 * ν ^ 2))

/-- The ambient formula of the weight. -/
@[expose] noncomputable def weightForm (δ ν : ℝ) (m v : Amb n) : ℝ :=
  chordWeight δ ν (‖v - hat m‖ ^ 2) * meanCut m

theorem chordWeight_nonneg (δ ν s : ℝ) : 0 ≤ chordWeight δ ν s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem chordWeight_le_one (δ ν s : ℝ) : chordWeight δ ν s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem weightForm_nonneg (δ ν : ℝ) (m v : Amb n) : 0 ≤ weightForm δ ν m v :=
  mul_nonneg (chordWeight_nonneg _ _ _) (meanCut_nonneg _)

theorem weightForm_le_one (δ ν : ℝ) (m v : Amb n) : weightForm δ ν m v ≤ 1 :=
  (mul_le_of_le_one_left (meanCut_nonneg _) (chordWeight_le_one _ _ _)).trans (meanCut_le_one _)

theorem contDiff_weightForm (δ ν : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Amb n × Amb n => weightForm δ ν x.1 x.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.1 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {y : Amb n × Amb n | ‖y.1‖ < 1 / 4} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    filter_upwards [ho.mem_nhds (show ‖x.1‖ < 1 / 4 by simp [hx])] with y hy
    rw [weightForm, meanCut_eq_zero (le_of_lt hy), mul_zero]
  · have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Amb n × Amb n => hat y.1) x :=
      (contDiffAt_hat hx).comp x contDiff_fst.contDiffAt
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Amb n × Amb n => ‖y.2 - hat y.1‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt.comp x (contDiff_snd.contDiffAt.sub hz)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : Amb n × Amb n => chordWeight δ ν (‖y.2 - hat y.1‖ ^ 2)) x :=
      (Real.smoothTransition.contDiff.contDiffAt.comp x
        ((hs.sub contDiffAt_const).div_const _)).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const.sub hs).div_const _))
    exact h1.mul (contDiff_meanCut.contDiffAt.comp x contDiff_fst.contDiffAt)

end SigmaModel.CompactNoiseCandidate
