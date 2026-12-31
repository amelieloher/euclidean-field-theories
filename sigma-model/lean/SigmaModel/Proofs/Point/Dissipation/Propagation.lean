module

public import SigmaModel.Statements.Point.RangeHeat
public import SigmaModel.Proofs.Point.Dissipation.WeightedHeat
public import SigmaModel.Proofs.Point.Dissipation.Weights
public import SigmaModel.Proofs.Bg.Forms.Hodge.FormsHodge
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkGradient
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-! RangeHeatPropagation, L7454–L7457 and L7468–L7488.
Intertwining of the scalar gradient and Hodge heat transfers the weighted estimate. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel

open FormCalc Bg RangeDissipationTools

private theorem rangeWeightedNorm_eq {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (J : FormSp ℂ μ 1 →ₗᵢ[ℂ] FormL2 μ)
    (hJ : ∀ V, ∀ᵐ z ∂μ.prod Measure.count, ∀ i,
      J V z i = V.val z.1 (fun _ => (z.2, i))) (w : ι → ℝ) (V : FormSp ℂ μ 1) :
    rangeWeightedNorm w (J V) = ENNReal.ofReal ‖weightMap w V‖ := by
  have hw := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := (Measure.count : Measure ι))).ae (weightMap_ae w V)
  have he : (fun z : Config ι n × ι => w z.2 • J V z) =ᵐ[μ.prod Measure.count]
      J (weightMap w V) := by
    filter_upwards [hw, hJ V, hJ (weightMap w V)] with z hw hV hW
    apply PiLp.ext
    intro i
    rw [hW i, hw (fun _ => (z.2, i))]
    change (w z.2 : ℂ) * J V z i = _
    rw [hV i]
    rfl
  rw [rangeWeightedNorm, eLpNorm_congr_ae he, ← J.norm_map (weightMap w V),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

private theorem graph_gradient_unique {ι : Type} [Fintype ι] {n : ℕ}
    {μ : Measure (Config ι n)} {F : FormSp ℂ μ 0} {V W : FormSp ℂ μ 1}
    (hG : Spectrum.IsClosedGraph (extGraph ℂ μ (fun _ => 1) 0))
    (hV : WithLp.toLp 2 (F, V) ∈ extGraph ℂ μ (fun _ => 1) 0)
    (hW : WithLp.toLp 2 (F, W) ∈ extGraph ℂ μ (fun _ => 1) 0) : V = W := by
  have h := (extGraph ℂ μ (fun _ => 1) 0).sub_mem hV hW
  have hh : WithLp.toLp 2 ((0 : FormSp ℂ μ 0), V - W) ∈
      extGraph ℂ μ (fun _ => 1) 0 := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using h
  exact sub_eq_zero.mp (hG.single_valued _ hh)

theorem RangeHeatPropagation.proof : RangeHeatPropagation.Stmt := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro n t w hn ht hw β hβ P A hAP g c μ α s τ hα hs hst f d₀ d₁ hd₀ hd₁ weight
  let b := bondCount (Subtype.val : P → Site t w)
  let U := fun u => pairPotential β b g u + c
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (Tools.pairPotential_contDiff β b g).add contDiff_const
  let : IsFiniteMeasure μ := Codifferential.finite_expLaw hU.continuous
  obtain ⟨J₀, J₁, _, hJ₁, hlink, _, hheat⟩ := LinkGradient.proof P n μ
  obtain ⟨hG, _, P₀, PH, hP₀, hPH, hcomm⟩ :=
    FormsHodge.proof P n U hU (fun _ => 1)
  obtain ⟨v₀, hv₀, hgraph₀⟩ := (hlink _ _).mp hd₀
  obtain ⟨v₁, hv₁, hgraph₁⟩ := (hlink _ _).mp hd₁
  have hstep := (hcomm (Spectrum.heatSymbol (τ - s))
    (HeatCalculus.heatSymbol_isSymbol _)).1 _ _ hgraph₀
  have he : P₀ (Spectrum.heatSymbol (τ - s)) (J₀ (heat μ s f)) =
      J₀ (heat μ τ f) := by
    rw [hheat P₀ hP₀ s f, hheat P₀ hP₀ τ f]
    change Spectrum.heat P₀ (τ - s) (Spectrum.heat P₀ s (J₀ f)) =
      Spectrum.heat P₀ τ (J₀ f)
    rw [← mul_apply_eq_comp,
      ← (SpectrumHeatSemigroup.proof _ _ _ P₀ hP₀).2.1 _ _ (sub_nonneg.mpr hst) hs,
      sub_add_cancel]
  rw [he] at hstep
  have hv : Spectrum.heat (PH 0) (τ - s) v₀ = v₁ :=
    graph_gradient_unique (hG 0) hstep hgraph₁
  have hbound := weighted_hodge_heat (ι := P) (n := n) (by omega)
    β (Real.exp α - 1) hβ.le b g c weight (Tools.bondCount_symm _)
    (Tools.bondCount_nonneg _) (Tools.bondCount_row_le_four _ Subtype.val_injective)
    (fun x y hxy => rangeWeight_diff_sq A hα (ScreenInterior.boxBond_dist hxy))
    (PH 0) (hPH 0) v₀ (τ - s) (sub_nonneg.mpr hst)
  rw [hv] at hbound
  rw [hv₀, hv₁, rangeWeightedNorm_eq J₁ hJ₁, rangeWeightedNorm_eq J₁ hJ₁,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbound

end SigmaModel
