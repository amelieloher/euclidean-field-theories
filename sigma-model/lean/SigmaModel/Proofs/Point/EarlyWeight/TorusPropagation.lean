module

public import SigmaModel.Proofs.Point.OffSupport.OffSupport
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-! Full torus specialization of the propagation argument at L7454–L7457 and L7753–L7757.
The graph intertwining adapts Point/Dissipation/Propagation.lean in this repository. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointEarlyWeightTools

open FormCalc Bg RangeDissipationTools RangeOffSupport

/-- Weighted heat propagation on a finite pair law, in the scalar gradient graph. -/
theorem pair_heat_propagation {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (hn : 2 ≤ n)
    (β k : ℝ) (hβ : 0 ≤ β) (b : ι → ι → ℝ) (g : ι → Amb n) (c : ℝ)
    (w : ι → ℝ) (hb : ∀ x y, b x y = b y x) (hb0 : ∀ x y, 0 ≤ b x y)
    (hrow : ∀ x, ∑ y, b x y ≤ 4)
    (hw : ∀ x y, b x y ≠ 0 → (w x - w y) ^ 2 ≤ k ^ 2 * w x ^ 2) :
    let μ := expLaw (fun u => pairPotential β b g u + c)
    ∀ (s τ : ℝ), 0 ≤ s → s ≤ τ → ∀ (f : FunL2 μ) (d₀ d₁ : FormL2 μ),
      WithLp.toLp 2 (heat μ s f, d₀) ∈ gradGraph μ →
      WithLp.toLp 2 (heat μ τ f, d₁) ∈ gradGraph μ →
      rangeWeightedNorm w d₁ ≤ ENNReal.ofReal (Real.exp (2 * β * k ^ 2 * (τ - s))) *
        rangeWeightedNorm w d₀ := by
  intro μ s τ hs hst f d₀ d₁ hd₀ hd₁
  let U := fun u => pairPotential β b g u + c
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := (Tools.pairPotential_contDiff β b g).add contDiff_const
  let : IsFiniteMeasure μ := Codifferential.finite_expLaw hU.continuous
  obtain ⟨J₀, J₁, _, hJ₁, hlink, _, hheat⟩ := LinkGradient.proof ι n μ
  obtain ⟨hG, _, P₀, PH, hP₀, hPH, hcomm⟩ := FormsHodge.proof ι n U hU (fun _ => 1)
  obtain ⟨v₀, hv₀, hgraph₀⟩ := (hlink _ _).mp hd₀
  obtain ⟨v₁, hv₁, hgraph₁⟩ := (hlink _ _).mp hd₁
  have hstep := (hcomm (Spectrum.heatSymbol (τ - s))
    (HeatCalculus.heatSymbol_isSymbol _)).1 _ _ hgraph₀
  have he : P₀ (Spectrum.heatSymbol (τ - s)) (J₀ (heat μ s f)) = J₀ (heat μ τ f) := by
    rw [hheat P₀ hP₀ s f, hheat P₀ hP₀ τ f]
    change Spectrum.heat P₀ (τ - s) (Spectrum.heat P₀ s (J₀ f)) = _
    rw [← mul_apply_eq_comp,
      ← (SpectrumHeatSemigroup.proof _ _ _ P₀ hP₀).2.1 _ _ (sub_nonneg.mpr hst) hs,
      sub_add_cancel]
    rfl
  rw [he] at hstep
  have hv : Spectrum.heat (PH 0) (τ - s) v₀ = v₁ :=
    gradient_unique (hG 0) hstep hgraph₁
  have hbound := weighted_hodge_heat hn β k hβ b g c w hb hb0 hrow hw
    (PH 0) (hPH 0) v₀ (τ - s) (sub_nonneg.mpr hst)
  rw [hv] at hbound
  rw [hv₀, hv₁, rangeWeightedNorm_eq J₁ hJ₁, rangeWeightedNorm_eq J₁ hJ₁,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem bond_dist {R : ℕ} [NeZero R] {x y : Site R R}
    (h : bondCount (id : Site R R → Site R R) x y ≠ 0) : siteDist x y ≤ 1 := by
  classical
  let P : Finset (Site R R) := Finset.univ
  have hh := ScreenInterior.boxBond_dist (X := P)
    (x := ⟨x, Finset.mem_univ x⟩) (y := ⟨y, Finset.mem_univ y⟩) h
  exact hh

/-- The exponential label weight with rate at most one has a propagation rate
bounded by eight times beta times the squared rate. -/
theorem torus_heat_propagation {R n : ℕ} [NeZero R] (hn : 2 ≤ n)
    (β : ℝ) (hβ : 0 ≤ β) (x : Site R R) (α : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    let μ := torusLaw β R R n
    ∀ (s τ : ℝ), 0 ≤ s → s ≤ τ → ∀ (f : FunL2 μ) (d₀ d₁ : FormL2 μ),
      WithLp.toLp 2 (heat μ s f, d₀) ∈ gradGraph μ →
      WithLp.toLp 2 (heat μ τ f, d₁) ∈ gradGraph μ →
      let w := fun z => Real.exp (α * (siteDist x z : ℝ))
      rangeWeightedNorm w d₁ ≤ ENNReal.ofReal (Real.exp (8 * β * α ^ 2 * (τ - s))) *
        rangeWeightedNorm w d₀ := by
  classical
  obtain ⟨c, hc⟩ := (LawInstances.proof n R R (by omega) β).2
  dsimp only
  rw [hc]
  intro s τ hs hst f d₀ d₁ hd₀ hd₁
  let w := fun z : Site R R => Real.exp (α * (siteDist x z : ℝ))
  change rangeWeightedNorm w d₁ ≤ _ * rangeWeightedNorm w d₀
  have he : w = rangeWeight {x} α := by
    funext z
    simp [w, rangeWeight, rangeRadius, PathGeometry.dist_comm]
  have hk : (Real.exp α - 1) ^ 2 ≤ 4 * α ^ 2 := by
    have h := Real.abs_exp_sub_one_le (show |α| ≤ 1 by rwa [abs_of_nonneg ha])
    rw [abs_of_nonneg ha] at h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    norm_num [sq_abs, mul_pow] at hh ⊢
    exact hh
  have hb := pair_heat_propagation hn β (Real.exp α - 1) hβ
    (bondCount (id : Site R R → Site R R)) (fun _ => 0) c w
    (Tools.bondCount_symm _) (Tools.bondCount_nonneg _)
    (Tools.bondCount_row_le_four _ Function.injective_id)
    (fun y z hyz => by rw [he]; exact rangeWeight_diff_sq {x} ha (bond_dist hyz))
    s τ hs hst f d₀ d₁ hd₀ hd₁
  refine hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl)
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * β by positivity)) (sub_nonneg.mpr hst)]

end SigmaModel.PointEarlyWeightTools
