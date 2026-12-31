module

public import SigmaModel.Statements.Point.RangeHeat
public import SigmaModel.Proofs.Point.OffSupport.GradientMap
public import SigmaModel.Proofs.Point.OffSupport.Cutoff
public import SigmaModel.Proofs.Point.OffSupport.SupportedCore
public import SigmaModel.Proofs.Point.OffSupport.LabelNorm
public import SigmaModel.Proofs.Point.Dissipation.Weights
public import SigmaModel.Proofs.Bg.Forms.Hodge.FormsHodge
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkGradient
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-! RangeHeatOffSupport, L7452 and L7466–L7488.
The shifted IMS cutoff has zero initial gradient on the source support. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel

open FormCalc Bg RangeDissipationTools RangeOffSupport

private theorem rangeWeight_on_support {t w : ℕ} (A : Finset (Site t w)) (α : ℝ)
    {x : Site t w} (hx : x ∈ A) : rangeWeight A α x = 1 := by
  have hr : rangeRadius A x = 0 := by
    unfold rangeRadius
    rw [dite_eq_left ⟨x, hx⟩]
    apply Nat.eq_zero_of_le_zero
    exact (Finset.inf'_le (siteDist x) hx).trans
      (le_of_eq ((Bg.PathGeometry.dist_zero_iff x x).mpr rfl))
  simp [rangeWeight, hr]

theorem RangeHeatOffSupport.proof : RangeHeatOffSupport.Stmt := by
  classical
  refine ⟨8, by norm_num, ?_⟩
  intro n t w hn ht hw β hβ P A hAP g c μ α τ hα hτ f d hf hd K
  let b := bondCount (Subtype.val : P → Site t w)
  let U := fun u => pairPotential β b g u + c
  let χ (x : P) := rangeWeight A α x - 1
  let B := Finset.univ.filter fun x : P => (x : Site t w) ∈ A
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (Tools.pairPotential_contDiff β b g).add contDiff_const
  let : IsFiniteMeasure μ := Codifferential.finite_expLaw hU.continuous
  obtain ⟨J₀, J₁, _, hJ₁, hlink, _, hheat⟩ := LinkGradient.proof P n μ
  obtain ⟨hG, _, P₀, PH, hP₀, hPH, hcomm⟩ :=
    FormsHodge.proof P n U hU (fun _ => 1)
  obtain ⟨T, hT⟩ := heat_gradient_map hP₀ τ hτ
  let M : FormSp ℂ μ 1 →L[ℂ] FormSp ℂ μ 1 := weightMap χ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hgen := shifted_generator_bound (ι := P) (n := n) (by omega)
    β (Real.exp α - 1) hβ.le b g c (rangeWeight A α ∘ Subtype.val)
    (Tools.bondCount_symm _) (Tools.bondCount_nonneg _)
    (Tools.bondCount_row_le_four _ Subtype.val_injective)
    (fun x y hxy => rangeWeight_diff_sq A hα (ScreenInterior.boxBond_dist hxy))
  let S : Set (FunL2 μ) := {f' | ‖M (T (J₀ f'))‖ ^ 2 ≤ K * Real.exp (K * τ) * ‖f'‖ ^ 2}
  have hclosed : IsClosed S := isClosed_le
    ((M.continuous.comp (T.continuous.comp J₀.continuous)).norm.pow 2)
    ((continuous_norm.pow 2).const_mul _)
  have hsubset : {f' : FunL2 μ | ∃ d' : FormL2 μ,
      WithLp.toLp 2 (f', d') ∈ gradGraph μ ∧
        ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ B → d' z = 0} ⊆ S := by
    rintro f' ⟨d', hgd, hsd⟩
    obtain ⟨v, rfl, hgraph⟩ := (hlink _ _).mp hgd
    have hzero : M v = 0 := weightMap_eq_zero_of_supported J₁ hJ₁ B χ
      (fun x hx => sub_eq_zero.mpr (rangeWeight_on_support A α (Finset.mem_filter.mp hx).2))
      v hsd
    have hstep (s : ℝ) (_ : 0 < s) :
        WithLp.toLp 2 (Spectrum.heat P₀ s (J₀ f'), Spectrum.heat (PH 0) s v) ∈
          extGraph ℂ μ (fun _ => 1) 0 :=
      (hcomm (Spectrum.heatSymbol s) (HeatCalculus.heatSymbol_isSymbol _)).1 _ _ hgraph
    have hb := off_support_energy hP₀ (hPH 0) M K hK hgen (J₀ f') v hzero hstep τ hτ.le
    have hv := gradient_unique (hG 0) (hstep τ hτ) (hT (J₀ f'))
    exact (congrArg (fun w => ‖M w‖ ^ 2) hv).symm.le.trans
      (hb.trans_eq (congrArg (fun a => K * Real.exp (K * τ) * a ^ 2) (J₀.norm_map f')))
  have hb := closure_minimal hsubset hclosed (supported_core_closure B f hf)
  obtain ⟨v, hdv, hgraph⟩ := (hlink _ _).mp hd
  rw [hheat P₀ hP₀] at hgraph
  have hv := gradient_unique (hG 0) hgraph (hT (J₀ f))
  change ‖M (T (J₀ f))‖ ^ 2 ≤ K * Real.exp (K * τ) * ‖f‖ ^ 2 at hb
  rw [hdv, rangeWeightedNorm_eq J₁ hJ₁, ← ENNReal.ofReal_pow (norm_nonneg _) 2, hv]
  exact ENNReal.ofReal_le_ofReal hb

end SigmaModel

