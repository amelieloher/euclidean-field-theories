module

public import KPZ.Statements.Foundations.Noise
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Additivity.Smooth
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Additivity of the noise along bridges with random end points; Chapman–Kolmogorov

Background statements used in Section 8.2 and Lemma 8.5.

* `additivityAlongBridges`. For a fixed centred bridge `b` the families `z ↦ f^J_{X(z,b)}` are
  smooth in the end points (`PathProfile`), so for a regular white noise additivity holds at all
  end points off one null set (`Additivity.ae_add_all`). Tonelli over the standard bridge and the
  law of the end points, with the joint measurability of `(z, b, ω) ↦ ξ(f_{X(z,b)})(ω)`, gives the
  nested almost sure statement.
* `chapmanKolmogorov`. Split `I ∩ [s,t] = (I ∩ [s,r]) ∪ (I ∩ (r,t])`; for each path the weight
  is multiplicative almost surely (the noise is additive almost surely), and Tonelli gives this for
  bridge-almost every path, almost surely. The two weights see only the clamped paths, so
  `bridgeSplit` applies; the point `r` is a null set of times.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Additivity along bridges, at random end points.** -/
public theorem additivityAlongBridges : AdditivityAlongBridges.Stmt := by
  intro η d v l hd hv hl Ω _ P _ ξ hξ I₁ I₂ hm₁ hm₂ hf₁ hf₂ hdisj s t hst ν hν
  have hm₁₂ : MeasurableSet (I₁ ∪ I₂) := hm₁.union hm₂
  have hf₁₂ : volume (I₁ ∪ I₂) < ⊤ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hf₁, hf₂⟩)
  obtain ⟨-, hc₁, -, hadd₁, hs₁⟩ := _root_.KPZ.Foundations.pathProfile η d v l hd hv hl I₁ hm₁ hf₁
  obtain ⟨-, hc₂, -, -, hs₂⟩ := _root_.KPZ.Foundations.pathProfile η d v l hd hv hl I₂ hm₂ hf₂
  obtain ⟨-, hc₁₂, -, -, -⟩ := _root_.KPZ.Foundations.pathProfile η d v l hd hv hl _ hm₁₂ hf₁₂
  have hadd := hadd₁ I₂ hm₂ hf₂ hdisj
  have hm := hξ.measurable_uncurry
  -- joint measurability of `ξ (f_{X(z,b)}) ω`
  have hΦ : ∀ J : Set ℝ, Continuous (KPZ.pathProfile η d v l J) →
      Measurable fun q : (Ω × (Plane × Plane)) × C(unitInterval, Plane) =>
        ξ (KPZ.pathProfile η d v l J (bridgePath s t q.1.2.1 q.1.2.2 q.2)) q.1.1 := fun J hc =>
    hm.comp ((hc.measurable.comp ((Measurability.measurable_bridgePath s t).comp
      (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_fst.fst)
  set E : Set ((Ω × (Plane × Plane)) × C(unitInterval, Plane)) :=
    {q | ξ (KPZ.pathProfile η d v l (I₁ ∪ I₂) (bridgePath s t q.1.2.1 q.1.2.2 q.2)) q.1.1 =
        ξ (KPZ.pathProfile η d v l I₁ (bridgePath s t q.1.2.1 q.1.2.2 q.2)) q.1.1 +
        ξ (KPZ.pathProfile η d v l I₂ (bridgePath s t q.1.2.1 q.1.2.2 q.2)) q.1.1} with hEdef
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (hΦ _ hc₁₂) ((hΦ _ hc₁).add (hΦ _ hc₂))
  -- for a fixed bridge `b`, almost surely at all end points
  have hA : ∀ b : C(unitInterval, Plane), ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      ξ (KPZ.pathProfile η d v l (I₁ ∪ I₂) (bridgePath s t z.1 z.2 b)) ω =
        ξ (KPZ.pathProfile η d v l I₁ (bridgePath s t z.1 z.2 b)) ω +
        ξ (KPZ.pathProfile η d v l I₂ (bridgePath s t z.1 z.2 b)) ω := by
    intro b
    filter_upwards [Additivity.ae_add_all hξ (hs₁ s t b) (hs₂ s t b)] with ω h z
    rw [hadd, ← h z]
  -- Tonelli over the end points and the standard bridge
  have hQ : ∀ᵐ q ∂((P ⊗ₘ ν).prod stdBridge), q ∈ E := by
    rw [ae_iff]
    change ((P ⊗ₘ ν).prod stdBridge) Eᶜ = 0
    rw [Measure.prod_apply_symm hE.compl]
    have : ∀ b : C(unitInterval, Plane), (P ⊗ₘ ν) ((fun p => (p, b)) ⁻¹' E)ᶜ = 0 := by
      intro b
      have h : ∀ᵐ p ∂(P ⊗ₘ ν), (p, b) ∈ E := by
        rw [Measure.ae_compProd_iff (hE.preimage measurable_prodMk_right)]
        filter_upwards [hA b] with ω h
        exact Filter.Eventually.of_forall fun z => h z
      exact ae_iff.1 h
    exact (lintegral_congr this).trans lintegral_zero
  have hN := Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_prod hQ)
  filter_upwards [hN] with ω hω
  filter_upwards [hω] with z hz
  have hb : Measurable (bridgePath s t z.1 z.2) :=
    (Measurability.measurable_bridgePath s t).comp measurable_prodMk_left
  have hX : ∀ J : Set ℝ, Continuous (KPZ.pathProfile η d v l J) →
      Measurable fun X : Path => ξ (KPZ.pathProfile η d v l J X) ω := fun J hc =>
    hm.comp (hc.measurable.prodMk measurable_const)
  exact (ae_map_iff hb.aemeasurable
    (measurableSet_eq_fun (hX _ hc₁₂) ((hX _ hc₁).add (hX _ hc₂)))).2 hz
/-- **Chapman–Kolmogorov.** -/
public theorem chapmanKolmogorov : ChapmanKolmogorov.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I hI s r t hsr hrt x y
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hst := hsr.trans hrt
  have hsub₁ : I ∩ Set.Icc s r ⊆ Set.Icc s t :=
    Set.inter_subset_right.trans (Set.Icc_subset_Icc le_rfl hrt.le)
  have hsub₂ : I ∩ Set.Ioc r t ⊆ Set.Icc s t :=
    Set.inter_subset_right.trans (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hsr.le le_rfl))
  have hsub₃ : I ∩ Set.Icc r t ⊆ Set.Icc s t :=
    Set.inter_subset_right.trans (Set.Icc_subset_Icc hsr.le le_rfl)
  have hfin : ∀ J : Set ℝ, J ⊆ Set.Icc s t → volume J < ⊤ := fun J hJ =>
    (measure_mono hJ).trans_lt measure_Icc_lt_top
  have hbd : ∀ J : Set ℝ, J ⊆ Set.Icc s t → Bornology.IsBounded J := fun J hJ =>
    (Metric.isBounded_Icc s t).subset hJ
  have hm₁ : MeasurableSet (I ∩ Set.Icc s r) := hI.inter measurableSet_Icc
  have hm₂ : MeasurableSet (I ∩ Set.Ioc r t) := hI.inter measurableSet_Ioc
  have hm₃ : MeasurableSet (I ∩ Set.Icc r t) := hI.inter measurableSet_Icc
  have hm₀ : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  have hK : I ∩ Set.Icc s t = (I ∩ Set.Icc s r) ∪ (I ∩ Set.Ioc r t) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨h0, h1, h2⟩
      by_cases h : u ≤ r
      · exact Or.inl ⟨h0, h1, h⟩
      · exact Or.inr ⟨h0, not_le.1 h, h2⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h0, h1, h2.trans hrt.le⟩
      · exact ⟨h0, hsr.le.trans h1.le, h2⟩
  have hdisj : Disjoint (I ∩ Set.Icc s r) (I ∩ Set.Ioc r t) := by
    rw [Set.disjoint_left]
    rintro u ⟨-, -, h1⟩ ⟨-, h2, -⟩
    exact absurd h1 (not_le.2 h2)
  have hae : (I ∩ Set.Icc r t) =ᵐ[volume] (I ∩ Set.Ioc r t) :=
    by
    filter_upwards [Ioc_ae_eq_Icc (a := r) (b := t) (μ := volume)] with u hu
    have h' : u ∈ Set.Ioc r t ↔ u ∈ Set.Icc r t := Iff.of_eq hu
    exact propext (and_congr_right fun _ => h'.symm)
  have hw : ∀ (J : Set ℝ), MeasurableSet J → J ⊆ Set.Icc s t →
      Measurable fun q : Path × Ω => weight η d v ξ J q.1 q.2 := fun J hJm hJ =>
    Measurability.measurable_weight η hd hv hl hm hJm (hbd J hJ)
  -- the weights multiply for bridge-almost every path, almost surely
  have hgood : ∀ᵐ ω ∂P, ∀ᵐ X ∂bridge s t x y,
      weight η d v ξ (I ∩ Set.Icc s t) X ω = weight η d v ξ (I ∩ Set.Icc s r) X ω *
        weight η d v ξ (I ∩ Set.Ioc r t) X ω := by
    refine (Measure.ae_ae_comm (μ := bridge s t x y) (ν := P) ?_).1
      (Filter.Eventually.of_forall fun X => ?_)
    · exact measurableSet_eq_fun (hw _ hm₀ Set.inter_subset_right)
        ((hw _ hm₁ hsub₁).mul (hw _ hm₂ hsub₂))
    · rw [hK]
      exact Additivity.weight_union_ae η hξ hd hv hl hm₁ hm₂ (hfin _ hsub₁) (hfin _ hsub₂)
        hdisj X
  filter_upwards [hgood] with ω hω
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 hst) (y - x)
  have hw₂ : ∀ X : Path, weight η d v ξ (I ∩ Set.Icc r t) X ω =
      weight η d v ξ (I ∩ Set.Ioc r t) X ω := fun X =>
    Additivity.weight_eq_of_ae η hd hv hl hm₃ hm₂ (hfin _ hsub₃) (hfin _ hsub₂) hae X ω
  let G₁ : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s r) X ω)
  let G₂ : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Ioc r t) X ω)
  have hG₁ : Measurable G₁ := ENNReal.measurable_ofReal.comp
    (Measurability.measurable_weight_path η hd hv hl hm hm₁ (hbd _ hsub₁) ω)
  have hG₂ : Measurable G₂ := ENNReal.measurable_ofReal.comp
    (Measurability.measurable_weight_path η hd hv hl hm hm₂ (hbd _ hsub₂) ω)
  have hsplit := bridgeSplit s r t hsr hrt x y G₁ G₂ hG₁ hG₂
  have hL : ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t x y =
      ∫⁻ X, G₁ (Path.clamp s r X) * G₂ (Path.clamp r t X) ∂bridge s t x y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hω] with X hX
    have hnn : 0 ≤ weight η d v ξ (I ∩ Set.Icc s r) X ω := (Real.exp_pos _).le
    rw [hX, ENNReal.ofReal_mul hnn]
    simp only [G₁, G₂]
    rw [Additivity.weight_clamp η (a := s) (b := r) (A := I ∩ Set.Icc s r)
      Set.inter_subset_right X ω, Additivity.weight_clamp η (a := r) (b := t) (A := I ∩ Set.Ioc r t)
      (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self) X ω]
  unfold transitionKernel
  simp only [hw₂]
  rw [hL, hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have ha := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 hsr) (z - x)
  have hb := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 hrt) (y - z)
  have hab : ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      ENNReal.ofReal (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) /
        heatKernel (t - s) (y - x)) = ENNReal.ofReal (heatKernel (r - s) (z - x)) *
      ENNReal.ofReal (heatKernel (t - r) (y - z)) := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp
  calc _ = (ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      ENNReal.ofReal (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) /
        heatKernel (t - s) (y - x))) *
      ((∫⁻ X, G₁ X ∂bridge s r x z) * ∫⁻ X, G₂ X ∂bridge r t z y) := by ring
    _ = _ := by
      rw [hab]
      ring

end KPZ.Foundations
