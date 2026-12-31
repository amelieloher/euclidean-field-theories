module

public import KPZ.Defs.Sec08
public import KPZ.Defs.SHF.Junction
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper: splitting the path at several times

`paper-shf/sections/03-junction.tex:235`: "Splitting the bridge at the times `t_i` shows that
`𝒵_{t₀,…,t_m}(Φ) = β 𝐌^{I₀}(Φ̃)`". For times `r₀ < r₁ < … < r_{k+1}`, an active set `I` and a
deterministic law of ends with density `A(x) p_T(y - x) B(y)` (`T = r_{k+1} - r₀`), almost surely

`∫ A(x) B(y) p_T(y-x) E^{x,y}[𝒲_{I∩[r₀,r_{k+1}]}(X) G(X_{r₀},…,X_{r_{k+1}})] dx dy`
`  = ∫ A(x₀) B(x_{k+1}) ∏_j K^I_{r_j,r_{j+1}}(x_j, x_{j+1}) G(x) dx`

(`multi_split_ends`). The weight factorises over the pieces almost surely for a fixed path
(`multi_weight_pieces`, as in the proof of Chapman–Kolmogorov), hence for almost every path of
almost every bridge (Fubini, `multi_weight_pieces_ae`); then the multi-time bridge split
`CutsProof.bridge_cut_integral_density` of the proof of Lemma 8.7 of the original paper applies.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
  (η : Mollifier) {d v : ℝ}

/-- For a fixed path, the weight of `I ∩ [r₀, r_{k+1}]` is almost surely the product of the
weights of the pieces `I ∩ [r_j, r_{j+1}]`. -/
public theorem multi_weight_pieces (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) :
    ∀ {k : ℕ} (r : Fin (k + 2) → ℝ), StrictMono r → ∀ X : Path,
    ∀ᵐ ω ∂P, weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω =
      ∏ j : Fin (k + 1), weight η d v ξ (I ∩ Icc (r j.castSucc) (r j.succ)) X ω
  | 0, r, _, X => by
    refine Eventually.of_forall fun ω => ?_
    rw [Fin.prod_univ_one]
    rfl
  | k + 1, r, hr, X => by
    let r' : Fin (k + 2) → ℝ := fun i => r i.succ
    have hr' : StrictMono r' := fun _ _ h => hr (Fin.succ_lt_succ_iff.2 h)
    have ih := multi_weight_pieces hξ hd hv hl hI r' hr' X
    set s := r 0
    set u := r 1
    set t := r (Fin.last (k + 2))
    have hsu : s < u := hr (show (0 : Fin (k + 3)) < 1 from Fin.zero_lt_one)
    have hut : u < t := hr (show (1 : Fin (k + 3)) < Fin.last (k + 2) by
      rw [Fin.lt_def]
      simp)
    have hr'0 : r' 0 = u := rfl
    have hr'L : r' (Fin.last (k + 1)) = t := by
      change r (Fin.last (k + 1)).succ = t
      rw [Fin.succ_last]
    rw [hr'0, hr'L] at ih
    have hfin : ∀ J : Set ℝ, J ⊆ Icc s t → volume J < ⊤ := fun J hJ =>
      (measure_mono hJ).trans_lt measure_Icc_lt_top
    have hsub₁ : I ∩ Icc s u ⊆ Icc s t :=
      inter_subset_right.trans (Icc_subset_Icc le_rfl hut.le)
    have hsub₂ : I ∩ Ioc u t ⊆ Icc s t :=
      inter_subset_right.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc hsu.le le_rfl))
    have hsub₃ : I ∩ Icc u t ⊆ Icc s t :=
      inter_subset_right.trans (Icc_subset_Icc hsu.le le_rfl)
    have hK : I ∩ Icc s t = (I ∩ Icc s u) ∪ (I ∩ Ioc u t) := by
      ext w
      simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_union]
      constructor
      · rintro ⟨h0, h1, h2⟩
        by_cases h : w ≤ u
        · exact Or.inl ⟨h0, h1, h⟩
        · exact Or.inr ⟨h0, not_le.1 h, h2⟩
      · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
        · exact ⟨h0, h1, h2.trans hut.le⟩
        · exact ⟨h0, hsu.le.trans h1.le, h2⟩
    have hdisj : Disjoint (I ∩ Icc s u) (I ∩ Ioc u t) := by
      rw [Set.disjoint_left]
      rintro w ⟨-, -, h1⟩ ⟨-, h2, -⟩
      exact absurd h1 (not_le.2 h2)
    have hae : (I ∩ Icc u t) =ᵐ[volume] (I ∩ Ioc u t) := by
      filter_upwards [Ioc_ae_eq_Icc (a := u) (b := t) (μ := volume)] with w hw
      have h' : w ∈ Ioc u t ↔ w ∈ Icc u t := Iff.of_eq hw
      exact propext (and_congr_right fun _ => h'.symm)
    have hunion := Foundations.Additivity.weight_union_ae η hξ hd hv hl
      (hI.inter measurableSet_Icc) (hI.inter measurableSet_Ioc) (hfin _ hsub₁) (hfin _ hsub₂)
      hdisj X
    filter_upwards [hunion, ih] with ω h₁ h₂
    rw [hK, h₁, Fin.prod_univ_succ]
    congr 1
    rw [← Foundations.Additivity.weight_eq_of_ae η hd hv hl (hI.inter measurableSet_Icc)
      (hI.inter measurableSet_Ioc) (hfin _ hsub₃) (hfin _ hsub₂) hae X ω, h₂]
    refine Finset.prod_congr rfl fun j _ => ?_
    rfl

/-- The kernel `K^I_{s,t}(x, y)` is jointly measurable in the ends and the sample point. -/
public theorem multi_measurable_transitionKernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) :
    Measurable fun q : (Plane × Plane) × Ω => transitionKernel η d v ξ I s t q.1.1 q.1.2 q.2 := by
  have h := Foundations.Measurability.measurable_inner η hd hv hl hm hI s t (G := 1)
    measurable_const
  have hh : Measurable fun q : (Plane × Plane) × Ω => ENNReal.ofReal
      (heatKernel (t - s) (q.1.2 - q.1.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  refine hh.mul ?_
  simpa only [Pi.one_apply, one_mul] using h

/-- Almost surely, for almost every pair of ends and almost every path of the bridge, the weight
factorises over the pieces. -/
public theorem multi_weight_pieces_ae (hξ : IsWhiteNoise l ξ P) [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (r : Fin (k + 2) → ℝ) (hr : StrictMono r) (μ : Measure (Plane × Plane)) [SFinite μ] :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂μ, ∀ᵐ X ∂bridge (r 0) (r (Fin.last (k + 1))) z.1 z.2,
      weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω =
        ∏ j : Fin (k + 1), weight η d v ξ (I ∩ Icc (r j.castSucc) (r j.succ)) X ω := by
  have hm := hξ.measurable_uncurry
  have hw : ∀ a b : ℝ, Measurable fun p : Path × Ω => weight η d v ξ (I ∩ Icc a b) p.1 p.2 :=
    fun a b => Foundations.Measurability.measurable_weight η hd hv hl hm
      (hI.inter measurableSet_Icc) ((Metric.isBounded_Icc a b).subset inter_subset_right)
  let μ' : Measure Path := bridgeKernel (r 0) (r (Fin.last (k + 1))) ∘ₘ μ
  have hS : MeasurableSet {p : Path × Ω |
      weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) p.1 p.2 =
        ∏ j : Fin (k + 1), weight η d v ξ (I ∩ Icc (r j.castSucc) (r j.succ)) p.1 p.2} :=
    measurableSet_eq_fun (hw _ _) (Finset.measurable_prod _ fun j _ => hw _ _)
  have h1 : ∀ᵐ X ∂μ', ∀ᵐ ω ∂P,
      weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω =
        ∏ j : Fin (k + 1), weight η d v ξ (I ∩ Icc (r j.castSucc) (r j.succ)) X ω :=
    Eventually.of_forall fun X => multi_weight_pieces η hξ hd hv hl hI r hr X
  have h2 := (Measure.ae_ae_comm hS).1 h1
  filter_upwards [h2] with ω hω
  filter_upwards [Measure.ae_ae_of_ae_comp hω] with z hz
  rwa [Foundations.Measurability.bridgeKernel_apply] at hz

/-- The cut positions are jointly measurable in the ends and the interior points. -/
public theorem multi_measurable_cutPositions {k : ℕ} :
    Measurable fun p : (Plane × Plane) × (Fin k → Plane) => cutPositions p.1.1 p.1.2 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun a => ?_) j) i
  · simpa only [cutPositions, Fin.cons_zero] using measurable_fst.fst
  · simpa only [cutPositions, Fin.cons_succ, Fin.snoc_last] using measurable_fst.snd
  · simp only [cutPositions, Fin.cons_succ, Fin.snoc_castSucc]
    exact (measurable_pi_apply a).comp measurable_snd

private theorem multi_lintegral_cons {k : ℕ} {f : (Fin (k + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : Plane, ∫⁻ z : Fin k → Plane, f (Fin.cons a z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
  calc
    _ = ∫⁻ p, f (e.symm p) := he.symm.lintegral_map_equiv f e.symm
    _ = _ := by
      change (∫⁻ p, f (e.symm p) ∂(volume : Measure Plane).prod volume) = _
      have hm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun a => lintegral_congr fun z => ?_
      change f (Fin.insertNth 0 a z) = f (Fin.cons a z)
      rw [Fin.insertNth_zero']

private theorem multi_lintegral_snoc {k : ℕ} {f : (Fin (k + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ b : Plane, ∫⁻ z : Fin k → Plane, f (Fin.snoc z b) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) (Fin.last k)
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) (Fin.last k)
  calc
    _ = ∫⁻ p, f (e.symm p) := he.symm.lintegral_map_equiv f e.symm
    _ = _ := by
      change (∫⁻ p, f (e.symm p) ∂(volume : Measure Plane).prod volume) = _
      have hm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun b => lintegral_congr fun z => ?_
      change f (Fin.insertNth (Fin.last k) b z) = f (Fin.snoc z b)
      rw [Fin.insertNth_last']

/-- Integration over `(ℝ²)^{k+2}` as an integral over the two ends and the `k` interior points. -/
public theorem multi_lintegral_cutPositions {k : ℕ} {F : (Fin (k + 2) → Plane) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ z : Plane × Plane, ∫⁻ u : Fin k → Plane, F (cutPositions z.1 z.2 u) := by
  have hc : ∀ a : Plane, Measurable fun w : Fin (k + 1) → Plane =>
      (Fin.cons a w : Fin (k + 2) → Plane) := by
    intro a
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hcut := multi_measurable_cutPositions (k := k)
  have hG : Measurable fun p : (Plane × Plane) × (Fin k → Plane) =>
      F (cutPositions p.1.1 p.1.2 p.2) := hF.comp hcut
  have hg : Measurable fun z : Plane × Plane => ∫⁻ u : Fin k → Plane, F (cutPositions z.1 z.2 u) :=
    hG.lintegral_prod_right'
  rw [multi_lintegral_cons hF, show (∫⁻ z : Plane × Plane, ∫⁻ u : Fin k → Plane,
      F (cutPositions z.1 z.2 u)) = ∫⁻ a, ∫⁻ b, ∫⁻ u : Fin k → Plane,
      F (cutPositions (a, b).1 (a, b).2 u) from lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact multi_lintegral_snoc (f := fun w => F (Fin.cons a w)) (hF.comp (hc a))

@[simp] public theorem multi_cutPositions_zero {k : ℕ} (x y : Plane) (u : Fin k → Plane) :
    cutPositions x y u 0 = x := by
  simp only [cutPositions, Fin.cons_zero]

@[simp] public theorem multi_cutPositions_last {k : ℕ} (x y : Plane) (u : Fin k → Plane) :
    cutPositions x y u (Fin.last (k + 1)) = y := by
  rw [cutPositions, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- `𝐌^I(G)` for a deterministic law of ends `ω₀`:
`∫ G d𝐌^I = ∬ E^{x,y}_{s,t}[𝒲_{I∩[s,t]} G] ω₀(dx, dy)`. -/
public theorem multi_lintegral_pathMeasure (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ω₀ : Measure (Plane × Plane)) {G : Path → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    ∫⁻ X, G X ∂pathMeasure η d v ξ I s t (Kernel.const Ω ω₀) ω =
      ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) * G X
        ∂bridge s t z.1 z.2 ∂ω₀ := by
  have hW : Measurable fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hm (hI.inter measurableSet_Icc) ((Metric.isBounded_Icc s t).subset inter_subset_right) ω)
  unfold pathMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hG, Kernel.lintegral_comp _ _ _ (hW.mul hG)]
  simp only [Kernel.const_apply, Foundations.Measurability.bridgeKernel_apply, Pi.mul_apply]

/-- **Splitting the bridge at the times `r_j`**, for fixed ends: almost surely, for almost every
pair of ends `(x, y)`,
`p_T(y-x) E^{x,y}[𝒲_{I∩[r₀,r_{k+1}]} G(X_{r₀},…)] = ∫ ∏_j K^I_{r_j,r_{j+1}}(x_j,x_{j+1}) G(x) du`,
with `x = (x, u, y)`. -/
public theorem multi_split_point (hξ : IsWhiteNoise l ξ P) [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (r : Fin (k + 2) → ℝ) (hr : StrictMono r) {G : (Fin (k + 2) → Plane) → ℝ≥0∞}
    (hG : Measurable G) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      ENNReal.ofReal (heatKernel (r (Fin.last (k + 1)) - r 0) (z.2 - z.1)) *
        ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω) *
          G (fun i => X (r i)) ∂bridge (r 0) (r (Fin.last (k + 1))) z.1 z.2 =
      ∫⁻ u : Fin k → Plane, (∏ j : Fin (k + 1), transitionKernel η d v ξ I (r j.castSucc)
          (r j.succ) (cutPositions z.1 z.2 u j.castSucc) (cutPositions z.1 z.2 u j.succ) ω) *
        G (cutPositions z.1 z.2 u) := by
  have hm := hξ.measurable_uncurry
  filter_upwards [multi_weight_pieces_ae η hξ hd hv hl hI r hr volume] with ω hω
  filter_upwards [hω] with z hz
  obtain ⟨x, y⟩ := z
  dsimp only at hz ⊢
  let W : Fin (k + 1) → Path → ℝ≥0∞ := fun j X =>
    ENNReal.ofReal (weight η d v ξ (I ∩ Icc (r j.castSucc) (r j.succ)) X ω)
  have hW : ∀ j, Measurable (W j) := fun j => ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv hl hm (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc _ _).subset inter_subset_right) ω)
  let φ : (Fin k → Plane) → ℝ≥0∞ := fun u => G (cutPositions x y u)
  have hφ : Measurable φ :=
    hG.comp (measurable_pi_iff.2 fun i => CutsProof.measurable_cutPositions x y i)
  have hin : (∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω) *
          G (fun i => X (r i)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y) =
      ∫⁻ X, (∏ j : Fin (k + 1), W j (Path.clamp (r j.castSucc) (r j.succ) X)) *
          φ (fun i => X (r i.castSucc.succ)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hz, CutsProof.ae_cutPositions r hr x y] with X hX hcut
    have hwn : ∀ (J : Set ℝ) (X : Path), 0 ≤ weight η d v ξ J X ω := fun _ _ =>
      (Real.exp_pos _).le
    rw [hX, ENNReal.ofReal_prod_of_nonneg (fun j _ => hwn _ _)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [W]
      rw [Foundations.Additivity.weight_clamp η inter_subset_right X ω]
    · simp only [φ]
      congr 1
      funext i
      exact (hcut i).symm
  rw [hin, CutsProof.bridge_cut_integral_density r hr x y W hW φ hφ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have hpT : 0 < heatKernel (r (Fin.last (k + 1)) - r 0) (y - x) :=
    Foundations.HeightHeat.kernel_pos (sub_pos.2 (hr (Fin.last_pos))) _
  have hpos (j : Fin (k + 1)) : 0 < heatKernel (r j.succ - r j.castSucc)
      (cutPositions x y u j.succ - cutPositions x y u j.castSucc) :=
    Foundations.HeightHeat.kernel_pos (sub_pos.2 (hr (Fin.castSucc_lt_succ (i := j)))) _
  have he : ENNReal.ofReal (heatKernel (r (Fin.last (k + 1)) - r 0) (y - x)) *
      ENNReal.ofReal (bridgeCutDensity r x y u) =
      ∏ j : Fin (k + 1), ENNReal.ofReal (heatKernel (r j.succ - r j.castSucc)
        (cutPositions x y u j.succ - cutPositions x y u j.castSucc)) := by
    rw [← ENNReal.ofReal_mul hpT.le, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (hpos j).le)]
    congr 1
    unfold bridgeCutDensity
    rw [mul_comm, div_mul_cancel₀ _ hpT.ne']
  have hK : ∀ j : Fin (k + 1), transitionKernel η d v ξ I (r j.castSucc) (r j.succ)
      (cutPositions x y u j.castSucc) (cutPositions x y u j.succ) ω =
      ENNReal.ofReal (heatKernel (r j.succ - r j.castSucc)
        (cutPositions x y u j.succ - cutPositions x y u j.castSucc)) *
      ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ) (cutPositions x y u j.castSucc)
        (cutPositions x y u j.succ) := fun j => rfl
  rw [Finset.prod_congr rfl fun j _ => hK j, Finset.prod_mul_distrib, ← he]
  simp only [φ]
  rw [← mul_assoc, ← mul_assoc]

/-- The product `∏_j K^I_{r_j,r_{j+1}}(x_j, x_{j+1})` is measurable in `x`. -/
public theorem multi_measurable_prodKernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (r : Fin (k + 2) → ℝ) (ω : Ω) :
    Measurable fun x : Fin (k + 2) → Plane => ∏ j : Fin (k + 1),
      transitionKernel η d v ξ I (r j.castSucc) (r j.succ) (x j.castSucc) (x j.succ) ω := by
  have hKj : ∀ j : Fin (k + 1), Measurable fun x : Fin (k + 2) → Plane =>
      transitionKernel η d v ξ I (r j.castSucc) (r j.succ) (x j.castSucc) (x j.succ) ω := by
    intro j
    have h1 := multi_measurable_transitionKernel η hd hv hl hm hI (r j.castSucc) (r j.succ)
    have h2 : Measurable fun x : Fin (k + 2) → Plane => ((x j.castSucc, x j.succ), ω) :=
      ((measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ)).prodMk
        measurable_const
    exact (h1.comp h2 : _)
  exact Finset.measurable_prod _ fun j _ => hKj j

/-- The weight factor `A(x₀) B(x_{k+1})` is measurable in `x`. -/
public theorem multi_measurable_ends {k : ℕ} {A B : Plane → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) :
    Measurable fun x : Fin (k + 2) → Plane => A (x 0) * B (x (Fin.last (k + 1))) := by
  have h0 : Measurable fun x : Fin (k + 2) → Plane => x 0 := measurable_pi_apply 0
  have hL : Measurable fun x : Fin (k + 2) → Plane => x (Fin.last (k + 1)) :=
    measurable_pi_apply _
  exact ((hA.comp h0).mul (hB.comp hL) : _)

/-- **Splitting the bridge at the times `r_j`**, integrated over a law of ends with density
`A(x) B(y) p_T(y-x)`: almost surely
`∬ A(x) B(y) p_T(y-x) E^{x,y}[𝒲 G] dx dy = ∫ A(x₀) B(x_{k+1}) ∏_j K^I_{r_j,r_{j+1}} G(x) dx`. -/
public theorem multi_split_ends (hξ : IsWhiteNoise l ξ P) [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (r : Fin (k + 2) → ℝ) (hr : StrictMono r) {A B : Plane → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) {G : (Fin (k + 2) → Plane) → ℝ≥0∞} (hG : Measurable G) :
    ∀ᵐ ω ∂P, ∫⁻ z : Plane × Plane, A z.1 * B z.2 *
        (ENNReal.ofReal (heatKernel (r (Fin.last (k + 1)) - r 0) (z.2 - z.1)) *
        ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc (r 0) (r (Fin.last (k + 1)))) X ω) *
          G (fun i => X (r i)) ∂bridge (r 0) (r (Fin.last (k + 1))) z.1 z.2) =
      ∫⁻ x : Fin (k + 2) → Plane, A (x 0) * B (x (Fin.last (k + 1))) *
        ((∏ j : Fin (k + 1), transitionKernel η d v ξ I (r j.castSucc) (r j.succ)
          (x j.castSucc) (x j.succ) ω) * G x) := by
  have hm := hξ.measurable_uncurry
  filter_upwards [multi_split_point η hξ hd hv hl hI r hr hG] with ω hω
  have hK := multi_measurable_prodKernel η hd hv hl hm hI r ω
  have hF : Measurable fun x : Fin (k + 2) → Plane => A (x 0) * B (x (Fin.last (k + 1))) *
      ((∏ j : Fin (k + 1), transitionKernel η d v ξ I (r j.castSucc) (r j.succ)
        (x j.castSucc) (x j.succ) ω) * G x) :=
    ((multi_measurable_ends hA hB).mul (hK.mul hG) : _)
  rw [multi_lintegral_cutPositions hF]
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with z hz
  have hcm : Measurable fun u : Fin k → Plane => cutPositions z.1 z.2 u :=
    multi_measurable_cutPositions.comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable fun u : Fin k → Plane => (∏ j : Fin (k + 1),
      transitionKernel η d v ξ I (r j.castSucc) (r j.succ) (cutPositions z.1 z.2 u j.castSucc)
        (cutPositions z.1 z.2 u j.succ) ω) * G (cutPositions z.1 z.2 u) :=
    ((hK.mul hG).comp hcm : _)
  rw [hz, ← lintegral_const_mul _ hm2]
  refine lintegral_congr fun u => ?_
  simp only [multi_cutPositions_zero, multi_cutPositions_last]

end KPZ.SHF
