module

public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.BoundedInput.Spatial
import KPZ.Proofs.Sec08.BoundedInput.FreeMoments
import KPZ.Proofs.Sec08.BoundedInput.FreeTail
import KPZ.Proofs.Sec08.BoundedInput.HeightChange
import KPZ.Proofs.Sec08.BoundedInput.InverseMass
import KPZ.Proofs.Sec08.BoundedInput.Norm
import KPZ.Proofs.Sec08.BoundedInput.Transport
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import KPZ.Proofs.Weak.SmallTorus.BISpatial
import KPZ.Proofs.Weak.SmallTorus.BIFreeMoments
import KPZ.Proofs.Weak.SmallTorus.BIInverseMass

/-!
# Paper 1, Lemma A.7 on tori of side at least one

Copy of `lean/KPZ/Proofs/Sec08/BoundedInput.lean` (original paper, Lemma 8.11, bounded stationary input)
for tori of side `1 ≤ l < ∞` in place of `8 ≤ l < ∞`, in the namespace
`KPZ.BoundedInputProof.SmallTorus`, for paper 1, Lemma A.7 (`l.input`). The side enters only
through the copies (same namespace) of `stationary_spatial_bound`, `free_height_moment` and
`bounded_inverse_mass`, which in turn use `KPZ.Weak.noiseOneInterval` (Lemma 8.5),
`KPZ.Weak.longHeights` (Lemma 8.6) and `KPZ.Weak.stationaryRemoval` for `1 ≤ l`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

/-- The spatial, height-increment and path estimates for a stationary input at bounded
times, with the constants in the order specified by Lemma 8.11. -/
public theorem boundedStationaryInput : KPZ.Weak.SmoothedHeightGrowth.Stmt := by
  intro η C₀ p hC₀ hp
  let Pexp := max 1 p
  have hpP : p ≤ Pexp := le_max_right _ _
  have hP1 : 1 ≤ Pexp := le_max_left _ _
  have hP0 := zero_lt_one.trans_le hP1
  let q := 2 * Pexp
  have hpq : Pexp ≤ q := by dsimp only [q]; linarith
  have hq1 := hP1.trans hpq
  have hq0 := zero_lt_one.trans_le hq1
  obtain ⟨C, hC, hspace⟩ := stationary_spatial_bound η C₀ Pexp hC₀ hP1
  refine ⟨C, hC, ?_⟩
  intro T₁ hT₁
  obtain ⟨Bf, hBf, hfree⟩ := free_height_moment η C₀ q T₁ hC₀ hq1 hT₁
  obtain ⟨Bi, hBi, hinverse⟩ := bounded_inverse_mass η C₀ T₁ hC₀ hT₁
  obtain ⟨Bp, hBp, hpath⟩ := annealed_bridge_tail T₁ q (Bf + Bf) hT₁ hq0 (by positivity)
  let Bh := Pexp * (1 + Bi) ^ (1 / Pexp : ℝ)
  let D₁ := Bh + Bf + (Bp + Bi)
  have hBh : 0 < Bh := by dsimp only [Bh]; positivity
  have hD₁ : 0 < D₁ := by dsimp only [D₁]; positivity
  refine ⟨D₁, hD₁, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ d v hw hdl μ hμ H hH hmap hind
  let : IsProbabilityMeasure μ := hμ.1
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hper := (StationaryProof.start_support hl0 hlt hμ hH hmap).mono fun _ h => h.1
  have hμper := hμ.2.1.mono fun _ h => h.1
  constructor
  · intro r hr
    change MemLp (fun ω => spatialSup r (H ω)) (ENNReal.ofReal p) P ∧ _
    have h := (hspace hw hl hdl hlt hξ hμ hH hmap hind r hr).2
    have hnorm := (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpP)
      (f := fun ω => spatialSup r (H ω)) (μ := P)).trans h
    exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩
  intro t b ht hb y
  let S := t + b
  have hb0 := zero_lt_one.trans_le hb.1
  have hS : 0 < S := add_pos_of_nonneg_of_pos ht.1 hb0
  have hS1 : 1 ≤ S := hb.1.trans (le_add_of_nonneg_left ht.1)
  have hST : S ≤ 2 * T₁ := by dsimp only [S]; linarith only [ht.2, hb.2]
  obtain ⟨κ₀, hκ₀, hκ₀eq⟩ := maximiserMeasurable.2.2.2 S hS l hl0 hlt y
  let := hκ₀
  let κ := κ₀ ×ₖ Kernel.const Height (Measure.dirac y)
  let : IsMarkovKernel κ := inferInstance
  have hκ (h : Height) (hh : IsPeriodic l h) :
      κ h = (maximiser S h y).prod (Measure.dirac y) := by
    rw [show κ h = (κ₀ h).prod (Measure.dirac y) by
      simp only [κ, Kernel.prod_apply, Kernel.const_apply], hκ₀eq h hh]
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  let Q := μ.prod P
  let ν := κ.comap H hH
  let U (ω : Ω) := smoothedHeight b (flow η d v ξ 0 t (H ω) ω) y - smoothedHeight 1 (H ω) y
  let V (ω : Height × Ω) :=
    smoothedHeight b (flow η d v ζ 0 t ω.1 ω) y - smoothedHeight S ω.1 y
  let W (ω : Height × Ω) := smoothedHeight S ω.1 y - smoothedHeight 1 ω.1 y
  have hζ := StationaryProof.product_noise hξ μ
  have hmap' : Q.map (Prod.fst : Height × Ω → Height) = μ :=
    (measurePreserving_fst (μ := μ) (ν := P)).map_eq
  have hind' := StationaryProof.product_indep hξ μ (Ici 0 ×ˢ univ)
  have hinv := hinverse hw hl hdl hlt hξ hμ ht hb.1 y κ hκ
  have hV : eLpNorm V (ENNReal.ofReal Pexp) Q ≤ ENNReal.ofReal Bh :=
    product_noisy_height_bound hw.d_pos hw.v_pos.le hdl hlt hξ hμper ht.1 hb0
      hP1 hBi.le y κ hκ hinv
  have hfreeS := hfree hw hl hdl hlt hζ hμ measurable_fst hmap' hind' S
    ⟨hS1, by linarith only [hST, hT₁]⟩ y
  have hW : eLpNorm W (ENNReal.ofReal Pexp) Q ≤ ENNReal.ofReal Bf :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans hfreeS
  have hU : eLpNorm U (ENNReal.ofReal p) P ≤ ENNReal.ofReal D₁ := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpP)).trans ?_
    have he := height_norm_product (η := η) hw.d_pos hw.v_pos.le hdl hlt hξ hH hmap hper hind
      (b := b) ht.1 y (ENNReal.ofReal Pexp)
    change eLpNorm U (ENNReal.ofReal Pexp) P = _ at he
    rw [he]
    have hsum : (fun q : Height × Ω => smoothedHeight b (flow η d v ζ 0 t q.1 q) y -
        smoothedHeight 1 q.1 y) = fun q => V q + W q := by
      funext ω
      dsimp only [V, W]
      ring
    rw [hsum]
    exact (norm_add hP1 hBh.le hBf.le hV hW).trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (by positivity : 0 ≤ Bp + Bi)))
  -- The free bridge estimate uses the moments of the heat increment on height space.
  have hsmooth (s : ℝ) : Measurable (fun h : Height => smoothedHeight s h y) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hfreeμ (s : ℝ) (hs : s ∈ Icc 1 (4 * T₁)) :
      eLpNorm (fun h : Height => smoothedHeight s h y - smoothedHeight 1 h y) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal Bf := by
    have e := eLpNorm_map_measure (μ := Q) (p := ENNReal.ofReal q)
      ((hsmooth s).sub (hsmooth 1)).aestronglyMeasurable measurable_fst.aemeasurable
    rw [hmap'] at e
    exact e.le.trans (hfree hw hl hdl hlt hζ hμ measurable_fst hmap' hind' s hs y)
  have hgap : eLpNorm (fun h : Height => smoothedHeight (2 * S) h y - smoothedHeight S h y)
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Bf + Bf) := by
    have h₁ := hfreeμ (2 * S) ⟨by linarith only [hS1], by linarith only [hST]⟩
    have h₂ := hfreeμ S ⟨hS1, by linarith only [hST, hT₁]⟩
    let X (h : Height) := smoothedHeight (2 * S) h y - smoothedHeight 1 h y
    let Y (h : Height) := smoothedHeight S h y - smoothedHeight 1 h y
    have hy : eLpNorm (fun h => -Y h) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Bf := by
      change eLpNorm (-Y) (ENNReal.ofReal q) μ ≤ _
      rw [eLpNorm_neg]
      exact h₂
    have he : (fun h : Height => smoothedHeight (2 * S) h y - smoothedHeight S h y) =
        fun h => X h + -Y h := by funext h; dsimp only [X, Y]; ring
    rw [he]
    exact norm_add hq1 hBf.le hBf.le h₁ hy
  have hνeq : ∀ᵐ ω ∂P, ν ω = (maximiser S (H ω) y).prod (Measure.dirac y) :=
    hper.mono fun ω hω => hκ (H ω) hω
  obtain ⟨hprob, htransport⟩ := sampled_path_product (η := η) hw.d_pos hw.v_pos.le hdl hlt hξ
    hμ hH hmap hind ht.1 (le_add_of_nonneg_right hb0.le) hS y κ hκ
  refine ⟨hU.trans_lt ENNReal.ofReal_lt_top, hU, ν, inferInstance, hνeq, hprob, ?_⟩
  intro D hD
  let E := excursion S D y
  have hE := measurable_excursion S D y
  have hD0 := zero_lt_one.trans_le hD
  let a := ENNReal.ofReal (D ^ Pexp)
  change sampledLaw η d v P ξ (Icc 0 t) 0 S ν (Prod.snd ⁻¹' E) ≤ _
  rw [htransport E hE]
  have hsamp := product_sampled_le (η := η) hξ hw.d_pos hw.v_pos.le hdl μ κ
    (J := Icc 0 t) measurableSet_Icc S hE (a := a)
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hD0 _)).ne' ENNReal.ofReal_ne_top
  have hbridge := hpath hl0 hlt hμper hS hST y hgap κ hκ D hD
  refine hsamp.trans ((add_le_add (mul_le_mul_of_nonneg_left hbridge (zero_le))
    (mul_le_mul_of_nonneg_left hinv (zero_le))).trans ?_)
  have ha_inv : a⁻¹ = ENNReal.ofReal (D ^ (-Pexp)) := by
    dsimp only [a]
    rw [← ENNReal.rpow_neg_one, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hD0 _),
      ← Real.rpow_mul hD0.le, mul_neg_one]
  rw [ha_inv]
  dsimp only [a]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : D ^ Pexp * D ^ (-q) = D ^ (-Pexp) := by
    rw [← Real.rpow_add hD0]
    congr 1
    dsimp only [q]
    ring
  calc
    _ = (Bp + Bi) * D ^ (-Pexp) := by
      rw [mul_left_comm (D ^ Pexp), hpow]
      ring
    _ ≤ _ := mul_le_mul
      (le_add_of_nonneg_left (by positivity : 0 ≤ Bh + Bf))
      (Real.rpow_le_rpow_of_exponent_le hD (neg_le_neg hpP)) (by positivity) hD₁.le

end KPZ.BoundedInputProof.SmallTorus

namespace KPZ.Weak

/-- **Lemma A.7 of paper 1, first bound** (`l.input`), with the other bounds of Lemma 8.11 of the original paper,
on every torus of side `1 ≤ l < ∞`. -/
public theorem smoothedHeightGrowth : SmoothedHeightGrowth.Stmt :=
  KPZ.BoundedInputProof.SmallTorus.boundedStationaryInput

end KPZ.Weak
