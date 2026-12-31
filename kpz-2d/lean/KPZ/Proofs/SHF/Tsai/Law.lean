module

public import KPZ.Defs.SHF.LimitPoint
public import KPZ.Proofs.SHF.LimitPoints.SeqScale
import KPZ.Proofs.SHF.Scaling

/-!
# Laws of limit points: tools for the Tsai-conditional corollaries

* `subNoise N φ` — the noise sequence `N` read along the indices `φ k`, and
  `flowTendsto_comp` — convergence in law passes to subsequences.
* `flowTendsto_of_sameFddLaw` — convergence in law to `Z₁` is convergence in law to every `Z₂`
  with the finite-dimensional laws of `Z₁` (the pairings of `Z₂` being a.e. measurable).
* `aemeasurable_flowPairings_of_isLimitPoint` — the pairings of a θ-limit point are a.e.
  measurable.
* `sameFddLaw_dilate` — dilations preserve the equality of finite-dimensional laws.
* `unitLength_thetaStar`, `isLimitPoint_thetaStar` — reference limit points are the
  `θ_*`-limit points.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped CompactlySupported

namespace KPZ.SHF.TsaiProof

open LimitPointsProof

/-- The noise sequence `N` read along the indices `φ k`. -/
@[expose] public def subNoise (N : NoiseSequence) (φ : ℕ → ℕ) : NoiseSequence where
  Ω k := N.Ω (φ k)
  m k := N.m (φ k)
  P k := N.P (φ k)
  prob k := N.prob (φ k)
  ξ k := N.ξ (φ k)
  white k := N.white (φ k)

section Seq

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Z : ∀ k, Flow (Ω k)}
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Z₁ : Flow Ω₁}
  {Z₂ : Flow Ω₂}

/-- **Convergence in law passes to subsequences** (along any `φ k → ∞`). -/
public theorem flowTendsto_comp (h : FlowTendsto P Z P₁ Z₁) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    FlowTendsto (fun k => P (φ k)) (fun k => Z (φ k)) P₁ Z₁ := fun n j =>
  ⟨fun k => (h n j).forall_aemeasurable (φ k), (h n j).aemeasurable_limit,
    (h n j).tendsto.comp hφ⟩

/-- **The limit in law is determined by its finite-dimensional laws.** If the flows `Z k`
converge in law to `Z₁`, and `Z₂` has the finite-dimensional laws of `Z₁` (with a.e. measurable
pairings), then the flows `Z k` converge in law to `Z₂`. -/
public theorem flowTendsto_of_sameFddLaw (h : FlowTendsto P Z P₁ Z₁)
    (hs : SameFddLaw P₁ (flowPairings Z₁) P₂ (flowPairings Z₂))
    (hm : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings Z₂ (j i) ω) P₂) :
    FlowTendsto P Z P₂ Z₂ := by
  intro n j
  have h1 := h n j
  refine ⟨h1.forall_aemeasurable, hm n j, ?_⟩
  have e : (⟨P₂.map (fun ω (i : Fin n) => flowPairings Z₂ (j i) ω), inferInstance⟩ :
      ProbabilityMeasure (Fin n → ℝ)) =
      ⟨P₁.map (fun ω (i : Fin n) => flowPairings Z₁ (j i) ω), inferInstance⟩ :=
    Subtype.ext (hs n j).symm
  rw [e]
  exact h1.tendsto

/-- The pairings of a limit in law are a.e. measurable. -/
public theorem aemeasurable_of_flowTendsto (h : FlowTendsto P Z P₁ Z₁) (n : ℕ)
    (j : Fin n → FlowTest) : AEMeasurable (fun ω (i : Fin n) => flowPairings Z₁ (j i) ω) P₁ :=
  (h n j).aemeasurable_limit

end Seq

/-- The test `(s/a², t/a², f(a ·))` of `Z` that gives the pairing of `dilate a Z` at
`(s, t, f)`. -/
@[expose] public noncomputable def dilateTest (a : ℝ) (ha : a ≠ 0) (q : FlowTest) : FlowTest :=
  ⟨(q.1.1 / a ^ 2, q.1.2.1 / a ^ 2, testScale a ha q.1.2.2),
    div_lt_div_of_pos_right q.2 (by positivity)⟩

/-- The pairings of `dilate a Z` are `a²` times pairings of `Z` at the moved tests. -/
public theorem flowPairings_dilate {Ω : Type} (Z : Flow Ω) {a : ℝ} (ha : a ≠ 0) (q : FlowTest)
    (ω : Ω) : flowPairings (dilate a Z) q ω = a ^ 2 * flowPairings Z (dilateTest a ha q) ω :=
  pairing_dilate Z ha _ _ _ ω

/-- The vector of pairings of `dilate a Z` is the image of the vector of pairings of `Z` under
the linear map `x ↦ a² x`. -/
theorem vec_dilate {Ω : Type} (Z : Flow Ω) {a : ℝ} (ha : a ≠ 0) {n : ℕ} (j : Fin n → FlowTest) :
    (fun ω (i : Fin n) => flowPairings (dilate a Z) (j i) ω) =
      (fun x : Fin n → ℝ => (a ^ 2) • x) ∘
        fun ω (i : Fin n) => flowPairings Z (dilateTest a ha (j i)) ω := by
  funext ω i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  exact flowPairings_dilate Z ha (j i) ω

/-- A.e. measurability of the pairings passes to dilations. -/
public theorem aemeasurable_dilate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Flow Ω}
    (hm : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings Z (j i) ω) P) {a : ℝ} (ha : a ≠ 0)
    (n : ℕ) (j : Fin n → FlowTest) :
    AEMeasurable (fun ω (i : Fin n) => flowPairings (dilate a Z) (j i) ω) P := by
  rw [vec_dilate Z ha j]
  exact (continuous_const_smul (a ^ 2)).measurable.comp_aemeasurable
    (hm n fun i => dilateTest a ha (j i))

/-- **Dilations preserve the finite-dimensional laws.** -/
public theorem sameFddLaw_dilate {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Z₁ : Flow Ω₁} {Z₂ : Flow Ω₂}
    (hs : SameFddLaw P₁ (flowPairings Z₁) P₂ (flowPairings Z₂))
    (hm₁ : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings Z₁ (j i) ω) P₁)
    (hm₂ : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings Z₂ (j i) ω) P₂) {a : ℝ} (ha : a ≠ 0) :
    SameFddLaw P₁ (flowPairings (dilate a Z₁)) P₂ (flowPairings (dilate a Z₂)) := by
  intro n j
  have hL : Measurable fun x : Fin n → ℝ => (a ^ 2) • x :=
    (continuous_const_smul (a ^ 2)).measurable
  rw [vec_dilate Z₁ ha j, vec_dilate Z₂ ha j,
    ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (hm₁ n _),
    ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (hm₂ n _),
    hs n fun i => dilateTest a ha (j i)]

/-- `R_*(θ_*) = 1`. -/
public theorem unitLength_thetaStar (η : Mollifier) : unitLength η (thetaStar η) = 1 := by
  simp [unitLength]

/-- The pairings of a reference limit point are a.e. measurable. -/
public theorem aemeasurable_of_isRefLimitPoint {η : Mollifier} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z)
    (n : ℕ) (j : Fin n → FlowTest) :
    AEMeasurable (fun ω (i : Fin n) => flowPairings Z (j i) ω) P := by
  obtain ⟨-, v, -, -, N, hconv⟩ := hZ
  exact aemeasurable_of_flowTendsto hconv n j

/-- The pairings of a θ-limit point are a.e. measurable. -/
public theorem aemeasurable_of_isLimitPoint {η : Mollifier} {θ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (hZ : IsLimitPoint η θ P Z) (n : ℕ) (j : Fin n → FlowTest) :
    AEMeasurable (fun ω (i : Fin n) => flowPairings Z (j i) ω) P := by
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  exact aemeasurable_dilate (aemeasurable_of_isRefLimitPoint hZ₀)
    (Real.exp_pos _).ne' n j

/-- **Reference limit points are `θ_*`-limit points.** -/
public theorem isLimitPoint_thetaStar {η : Mollifier} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z) :
    IsLimitPoint η (thetaStar η) P Z :=
  ⟨Z, hZ, by rw [unitLength_thetaStar, dilate_one]⟩

/-- **A θ-limit point is the dilation of a reference limit point with its laws**: undoing the
dilation, `SameFddLaw` of two θ-limit points gives `SameFddLaw` of their reference points. -/
public theorem sameFddLaw_ref {η : Mollifier} {θ : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {Z₁ : Flow Ω₁} {Z₂ : Flow Ω₂} (hZ₁ : IsRefLimitPoint η P₁ Z₁)
    (hZ₂ : IsRefLimitPoint η P₂ Z₂)
    (hs : SameFddLaw P₁ (flowPairings (dilate (unitLength η θ) Z₁)) P₂
      (flowPairings (dilate (unitLength η θ) Z₂))) :
    SameFddLaw P₁ (flowPairings Z₁) P₂ (flowPairings Z₂) := by
  have hR : unitLength η θ ≠ 0 := (Real.exp_pos _).ne'
  have h := sameFddLaw_dilate hs
    (aemeasurable_dilate (aemeasurable_of_isRefLimitPoint hZ₁) hR)
    (aemeasurable_dilate (aemeasurable_of_isRefLimitPoint hZ₂) hR) (inv_ne_zero hR)
  rwa [dilate_dilate, dilate_dilate, inv_mul_cancel₀ hR, dilate_one, dilate_one] at h

end KPZ.SHF.TsaiProof
