module

public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
public import Mathlib.Probability.IdentDistrib
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Convexity.SemiconvexCube
import Mathlib.Analysis.PSeries

/-!
# The lattice vertex bound

The exponential moment bound is applied to integer endpoints, and the semiconvex
cube bound interpolates between the vertices, as in the proof of Lemma 9.3.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- The one-point form of the time and shear invariance used in (9.1) and (9.3). -/
public theorem deficit_height_identDistrib {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (s t : ℝ) (hst : s + 2 ≤ t) (x y : Plane) :
    IdentDistrib (twoEndedHeight η d v ξ s t x y)
      (twoEndedHeight η d v ξ 0 (t - s) 0 0) P P := by
  have ht : 2 ≤ t - s := by linarith
  let α : Plane := (t - s)⁻¹ • (y - x)
  have hy : x + (t - s) • α = y := by
    dsimp only [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : t - s ≠ 0), one_smul]
    abel
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ x α s 1
    (fun _ => 0) (fun _ => t - s) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using ht)).1
  have hshift : t - s + s = t := sub_add_cancel _ _
  simp only [zero_add, zero_smul, add_zero, hshift, hy] at h
  have hm a b (hab : a + 2 ≤ b) u w :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1 u w
  have h₁ := hm s t hst x y
  have h₂ := hm 0 (t - s) (by linarith) 0 0
  refine ⟨h₁.aemeasurable, h₂.aemeasurable, ?_⟩
  let ev (f : Fin 1 → ℝ) := f 0
  have hev : Measurable ev := measurable_pi_apply 0
  have lift₁ : Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ s t x y ω) :=
    Measurable.of_eval fun _ => h₁
  have lift₂ : Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 (t - s) 0 0 ω) :=
    Measurable.of_eval fun _ => h₂
  have hh := congrArg (Measure.map ev) h
  rw [Measure.map_map hev lift₁, Measure.map_map hev lift₂] at hh
  exact hh

private theorem semiconvex_height {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (s : ℝ) (hs : 2 ≤ s) (ω : Ω) :
    ConvexOn ℝ univ fun z : Plane × Plane =>
      twoEndedHeight η d v ξ 0 s z.1 z.2 ω + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2 := by
  have h := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 s
    (by simpa only [zero_add] using hs)).2.2.1 ω
  let L : (Plane × Plane) →ₗ[ℝ] Plane := LinearMap.snd ℝ Plane Plane - LinearMap.fst ℝ Plane Plane
  have hnorm : ConvexOn ℝ univ (fun z : Plane => ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (convexOn_univ_norm.2
      (mem_univ x) (mem_univ y) ha hb hab) 2).trans
      ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  have hq : ConvexOn ℝ univ (fun z : Plane × Plane => ‖z.2 - z.1‖ ^ 2) := by
    simpa only [preimage_univ, Function.comp_def, L, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] using hnorm.comp_linearMap L
  have hp : ∀ z : Plane, Real.log (heatKernel (s - 0) z) =
      Real.log (2 * Real.pi * s)⁻¹ - ‖z‖ ^ 2 / (2 * s) := by
    intro z
    have hc : 0 < (2 * Real.pi * s)⁻¹ := by positivity
    rw [sub_zero, heatKernel, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine (h.add ((hq.smul (by positivity : 0 ≤ (2 * s)⁻¹)).add_const
    (-Real.log (2 * Real.pi * s)⁻¹))).congr ?_
  intro z _
  simp only [Pi.add_apply, smul_eq_mul, hp]
  ring

private def endpointsOfCoordinates : (Fin 4 → ℝ) →ₗ[ℝ] (Plane × Plane) where
  toFun w := (WithLp.toLp 2 (fun i => w (Fin.castAdd 2 i)),
    WithLp.toLp 2 (fun i => w (Fin.natAdd 2 i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinate_quadratic (w : Fin 4 → ℝ) :
    ‖(endpointsOfCoordinates w).1‖ ^ 2 + ‖(endpointsOfCoordinates w).2‖ ^ 2 =
      ∑ i, w i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add (a := 2) (b := 2)]
  rfl

private noncomputable def latticeRadius (z : Fin 4 → ℤ) : ℝ :=
  let e := endpointsOfCoordinates (fun i => (z i : ℝ))
  2 + ‖e.1‖ + ‖e.2‖

private theorem latticeRadius_pos (z : Fin 4 → ℤ) : 0 < latticeRadius z := by
  unfold latticeRadius
  positivity

private theorem lattice_coordinate_le (z : Fin 4 → ℤ) (i : Fin 4) :
    |(z i : ℝ)| ≤ latticeRadius z := by
  let e := endpointsOfCoordinates (fun i => (z i : ℝ))
  have h₁ : ‖e.1‖ ≤ latticeRadius z := by
    change ‖e.1‖ ≤ 2 + ‖e.1‖ + ‖e.2‖
    linarith [norm_nonneg e.2]
  have h₂ : ‖e.2‖ ≤ latticeRadius z := by
    change ‖e.2‖ ≤ 2 + ‖e.1‖ + ‖e.2‖
    linarith [norm_nonneg e.1]
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    have h := PiLp.norm_apply_le e.1 j
    rw [Real.norm_eq_abs, show e.1.ofLp j = (z (Fin.castAdd 2 j) : ℝ) from rfl] at h
    exact h.trans h₁
  · intro j
    have h := PiLp.norm_apply_le e.2 j
    rw [Real.norm_eq_abs, show e.2.ofLp j = (z (Fin.natAdd 2 j) : ℝ) from rfl] at h
    exact h.trans h₂

private theorem lattice_coordinate_summable :
    Summable (fun j : ℤ => (max 1 |(j : ℝ)|) ^ (-(5 / 4) : ℝ)) := by
  apply (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 5 / 4)).congr_cofinite
  have hfin : {j : ℤ | j ≠ 0} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]
    exact (Set.finite_singleton (0 : ℤ)).subset fun j hj => by simpa using hj
  filter_upwards [hfin] with j hj
  have hn : j ≠ 0 := hj
  have h : (1 : ℝ) ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]
    have hp := abs_pos.mpr hn
    exact_mod_cast (show 1 ≤ |j| by omega)
  rw [max_eq_right h]

private theorem lattice_product_sum_lt_top (a : ℤ → ℝ≥0∞) (ha : (∑' j, a j) < ⊤)
    (n : ℕ) : (∑' z : Fin n → ℤ, ∏ i, a (z i)) < ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top ha ih

private theorem lattice_weight_sum_lt_top :
    (∑' z : Fin 4 → ℤ, ENNReal.ofReal ((latticeRadius z ^ 5)⁻¹)) < ⊤ := by
  let a (j : ℤ) := (max 1 |(j : ℝ)|) ^ (-(5 / 4) : ℝ)
  have han (j : ℤ) : 0 ≤ a j := by dsimp only [a]; positivity
  have ha : (∑' j, ENNReal.ofReal (a j)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg han lattice_coordinate_summable]
    exact ENNReal.ofReal_lt_top
  refine (ENNReal.tsum_le_tsum (fun z => ?_)).trans_lt (lattice_product_sum_lt_top _ ha 4)
  have hR := latticeRadius_pos z
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => han (z i))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∏ _i : Fin 4, latticeRadius z ^ (-(5 / 4) : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_mul_natCast hR.le]
      norm_num [Real.rpow_neg hR.le, Real.rpow_natCast]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hR.le _) fun i _ => by
      have hb : (0 : ℝ) < max 1 |(z i : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hr : 1 ≤ latticeRadius z := by
        change 1 ≤ 2 + ‖(endpointsOfCoordinates (fun i => (z i : ℝ))).1‖ + _
        linarith [norm_nonneg (endpointsOfCoordinates (fun i => (z i : ℝ))).1,
          norm_nonneg (endpointsOfCoordinates (fun i => (z i : ℝ))).2]
      exact Real.rpow_le_rpow_of_nonpos hb (max_le hr (lattice_coordinate_le z i)) (by norm_num)

private theorem nearby_endpoint_norm (w w' : Fin 4 → ℝ)
    (h : ∀ i, |w' i - w i| ≤ 1) :
    ‖(endpointsOfCoordinates w').1‖ ≤ ‖(endpointsOfCoordinates w).1‖ + 2 ∧
    ‖(endpointsOfCoordinates w').2‖ ≤ ‖(endpointsOfCoordinates w).2‖ + 2 := by
  let e := endpointsOfCoordinates
  have hd (i : Fin 4) : (w' i - w i) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have hnorm (p : Plane) (hp : ∀ j, p.ofLp j ^ 2 ≤ 1) : ‖p‖ ≤ 2 := by
    have hb : ‖p‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_le_sum (fun j _ => hp j)).trans_eq (by simp)
    nlinarith [norm_nonneg p]
  have h₁ : ‖(e w').1 - (e w).1‖ ≤ 2 :=
    hnorm _ fun j => hd (Fin.castAdd 2 j)
  have h₂ : ‖(e w').2 - (e w).2‖ ≤ 2 :=
    hnorm _ fun j => hd (Fin.natAdd 2 j)
  exact ⟨by linarith [norm_sub_norm_le (e w').1 (e w).1],
    by linarith [norm_sub_norm_le (e w').2 (e w).2]⟩

private theorem lattice_to_plane (F : Plane × Plane → ℝ)
    (hF : ConvexOn ℝ univ fun z => F z + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)
    (m B V : ℝ) (hB : 0 ≤ B)
    (h : ∀ z : Fin 4 → ℤ, F (endpointsOfCoordinates (fun i => (z i : ℝ))) ≤
      m + B * (V + 5 * Real.log (latticeRadius z))) (x y : Plane) :
    F (x, y) ≤ m + B * (V + 5 * Real.log (3 * (2 + ‖x‖ + ‖y‖))) + 1 / 2 := by
  let e := endpointsOfCoordinates
  let w := Fin.append x.ofLp y.ofLp
  have hw : e w = (x, y) := by
    apply Prod.ext
    · exact PiLp.ext fun i => Fin.append_left _ _ _
    · exact PiLp.ext fun i => Fin.append_right _ _ _
  let f (z : Fin 4 → ℝ) := F (e z)
  have hf : ConvexOn ℝ univ (fun z => f z + (∑ i, z i ^ 2) / 2) := by
    simpa only [preimage_univ, Function.comp_def, f, e, coordinate_quadratic] using
      hF.comp_linearMap e
  let center (i : Fin 4) := (⌊w i⌋ : ℝ) + 1 / 2
  have hcenter (i : Fin 4) : |w i - center i| ≤ 1 / 2 := by
    rw [abs_le]
    have hl := Int.floor_le (w i)
    have hu := Int.lt_floor_add_one (w i)
    dsimp only [center]
    constructor <;> linarith
  have hcube := (Foundations.semiconvexCube 4 f hf (1 / 2) (by norm_num)
    center w hcenter).1
  norm_num at hcube
  have hverts : (⨆ ε : Fin 4 → Bool, f (fun i => center i + if ε i then 1 / 2 else -(1 / 2))) ≤
      m + B * (V + 5 * Real.log (3 * (2 + ‖x‖ + ‖y‖))) := by
    apply ciSup_le
    intro ε
    let z (i : Fin 4) := ⌊w i⌋ + if ε i then 1 else 0
    have hz : (fun i => center i + if ε i then (1 : ℝ) / 2 else -(1 / 2)) =
        fun i => (z i : ℝ) := by
      funext i
      cases hi : ε i
      · simp [center, z, hi]
      · simp [center, z, hi]
        ring
    rw [hz]
    have hd (i : Fin 4) : |(z i : ℝ) - w i| ≤ 1 := by
      rw [← congrFun hz i]
      have hh := abs_le.mp (hcenter i)
      cases ε i <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_le] <;>
        constructor <;> linarith [hh.1, hh.2]
    obtain ⟨hx, hy⟩ := nearby_endpoint_norm w (fun i => (z i : ℝ)) hd
    rw [show endpointsOfCoordinates w = (x, y) from hw] at hx hy
    have hR : latticeRadius z ≤ 3 * (2 + ‖x‖ + ‖y‖) := by
      unfold latticeRadius
      dsimp only
      linarith [norm_nonneg x, norm_nonneg y]
    exact (h z).trans (by gcongr; exact latticeRadius_pos z)
  have hwf : f w = F (x, y) := congrArg F hw
  linarith only [hcube, hverts, hwf]

/-- The uniform two-ended height bound (9.3). -/
public theorem vertexBound_of
    (h3 : ConcavityTails.partHeight.Stmt) :
    VertexBound.Stmt := by
  obtain ⟨C₀, c, hC₀, hc, htail⟩ := h3
  let S := ∑' z : Fin 4 → ℤ, ENNReal.ofReal ((latticeRadius z ^ 5)⁻¹)
  have hS : S < ⊤ := lattice_weight_sum_lt_top
  let K := 5 * Real.log 3 + c / 2
  let D := Real.exp K * (1 + S.toReal * C₀)
  let C := 1 + 5 / c + D
  have hD : 0 ≤ D := by positivity
  have hC : 0 < C := by positivity
  intro η Cw _hCw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs
  have hd := hw.toWindow.d_pos
  have hv := hw.toWindow.v_pos
  have hs' : 0 + 2 ≤ s := by simpa only [zero_add] using hs
  let A := twoEndedGrowthSize η d v P ξ s
  have hA : 1 ≤ A := by simp [A, twoEndedGrowthSize, Real.sqrt_nonneg]
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let m := meanHeight η d v P ξ s
  let F (z : Fin 4 → ℤ) := let e := endpointsOfCoordinates (fun i => (z i : ℝ))
    twoEndedHeight η d v ξ 0 s e.1 e.2
  let weight (z : Fin 4 → ℤ) := ENNReal.ofReal ((latticeRadius z ^ 5)⁻¹)
  let a (z : Fin 4 → ℤ) (ω : Ω) :=
    weight z * ENNReal.ofReal (Real.exp (c * (F z ω - m) / A))
  have hF (z : Fin 4 → ℤ) : Measurable (F z) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 s hs').2.1 _ _
  have ha (z : Fin 4 → ℤ) : Measurable (a z) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((hF z).sub_const m)).div_const A).exp)
  have ham (z : Fin 4 → ℤ) : (∫⁻ ω, a z ω ∂P) ≤ weight z * ENNReal.ofReal C₀ := by
    let e := endpointsOfCoordinates (fun i => (z i : ℝ))
    have hi := deficit_height_identDistrib (η := η) hξ.toIsWhiteNoise hd hv.le 0 s hs' e.1 e.2
    have hm : (∫ ω, F z ω ∂P) = m := by
      simpa only [sub_zero, F, m, meanHeight, e] using hi.integral_eq
    have hb := (htail η d v ⊤ hd hv le_top Ω P ξ hξ 0 s hs' e.1 e.2).2.1
    change (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F z ω - (∫ ω', F z ω' ∂P)| /
      twoEndedGrowthSize η d v P ξ (s - 0))) ∂P) ≤ ENNReal.ofReal C₀ at hb
    rw [hm, sub_zero] at hb
    rw [show (fun ω => a z ω) = _ from rfl, lintegral_const_mul _ (by fun_prop)]
    gcongr
    refine le_trans (lintegral_mono fun ω => ?_) hb
    gcongr
    exact le_abs_self _
  let W (ω : Ω) := 1 + ∑' z, a z ω
  have hW : Measurable W := measurable_const.add (Measurable.tsum ha)
  have hW1 (ω : Ω) : 1 ≤ W ω := le_self_add
  have hWi : (∫⁻ ω, W ω ∂P) ≤ 1 + S * ENNReal.ofReal C₀ := by
    dsimp only [W]
    rw [lintegral_add_right _ (Measurable.tsum ha), lintegral_const, lintegral_tsum (fun z => (ha z).aemeasurable),
      ← ENNReal.tsum_mul_right]
    simp only [measure_univ, mul_one]
    exact add_le_add_right (ENNReal.tsum_le_tsum ham) 1
  have hWfin : (∫⁻ ω, W ω ∂P) < ⊤ :=
    hWi.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hS ENNReal.ofReal_lt_top⟩)
  let V (ω : Ω) := Real.log (W ω).toReal + K
  have hmV : Measurable V := (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hW)).add_const K
  have hExp (ω : Ω) : ENNReal.ofReal (Real.exp (V ω)) ≤ ENNReal.ofReal (Real.exp K) * W ω := by
    by_cases hfin : W ω = ⊤
    · simp [hfin, ENNReal.mul_top, (ENNReal.ofReal_pos.2 (Real.exp_pos K)).ne']
    have hpos : 0 < (W ω).toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (hW1 ω)).ne' hfin
    rw [show V ω = Real.log (W ω).toReal + K from rfl, Real.exp_add, Real.exp_log hpos,
      ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal hfin, mul_comm]
  have hVi : (∫⁻ ω, ENNReal.ofReal (Real.exp (V ω)) ∂P) ≤ ENNReal.ofReal D := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp K) * (1 + S * ENNReal.ofReal C₀) := by
        refine (lintegral_mono hExp).trans ?_
        rw [lintegral_const_mul _ hW]
        gcongr
      _ = _ := by
        unfold D
        rw [ENNReal.ofReal_mul (Real.exp_pos K).le,
          ENNReal.ofReal_add zero_le_one (mul_nonneg ENNReal.toReal_nonneg hC₀.le),
          ENNReal.ofReal_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS.ne]
  have hInt : Integrable (fun ω => Real.exp (V ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hmV.exp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (hVi.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨V, hmV, hInt, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hInt.1]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hVi).trans_eq
      (ENNReal.toReal_ofReal hD)).trans (by dsimp only [C]; linarith [div_pos (by norm_num : (0 : ℝ) < 5) hc])
  · filter_upwards [ae_lt_top hW hWfin.ne] with ω hω
    let W₀ := (W ω).toReal
    have hW₀ : 1 ≤ W₀ := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hω.ne (hW1 ω)
    have hW₀pos : 0 < W₀ := zero_lt_one.trans_le hW₀
    have hgrid (z : Fin 4 → ℤ) : F z ω ≤ m + (A / c) *
        (Real.log W₀ + 5 * Real.log (latticeRadius z)) := by
      have hterm : a z ω ≤ W ω :=
        (ENNReal.le_tsum (f := fun i => a i ω) z).trans (le_add_self (b := 1))
      have hR := latticeRadius_pos z
      have hR5 : 0 < latticeRadius z ^ 5 := pow_pos hR 5
      have hreal : (latticeRadius z ^ 5)⁻¹ * Real.exp (c * (F z ω - m) / A) ≤ W₀ :=
        (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR5.le)]
          exact hterm)
      have hprod : Real.exp (c * (F z ω - m) / A) ≤ W₀ * latticeRadius z ^ 5 := by
        apply (div_le_iff₀ hR5).1
        simpa only [div_eq_mul_inv, mul_comm] using hreal
      have hlog := Real.log_le_log (Real.exp_pos _) hprod
      rw [Real.log_exp, Real.log_mul hW₀pos.ne' hR5.ne', Real.log_pow] at hlog
      norm_num at hlog
      have hb : F z ω - m ≤ (A / c) * (Real.log W₀ + 5 * Real.log (latticeRadius z)) := by
        apply (mul_le_mul_iff_right₀ hc).1
        rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hc.ne']
        nlinarith only [(div_le_iff₀ hApos).1 hlog]
      linarith only [hb]
    intro x y
    have hup := lattice_to_plane
      (fun p => twoEndedHeight η d v ξ 0 s p.1 p.2 ω)
      (semiconvex_height hξ.toIsWhiteNoise hd hv.le s hs ω)
      m (A / c) (Real.log W₀) (div_nonneg hApos.le hc.le) hgrid x y
    let R := 2 + ‖x‖ + ‖y‖
    have hr : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg x, norm_nonneg y]
    have hrp : 0 < R := zero_lt_one.trans_le hr
    change twoEndedHeight η d v ξ 0 s x y ω ≤ m + C * A * (V ω + Real.log R)
    change twoEndedHeight η d v ξ 0 s x y ω ≤
      m + A / c * (Real.log W₀ + 5 * Real.log (3 * R)) + 1 / 2 at hup
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hrp.ne'] at hup
    have hK : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (by positivity)
    have hV : 0 ≤ V ω := add_nonneg (Real.log_nonneg hW₀) hK
    have hCa : 5 / c ≤ C := by dsimp only [C]; linarith
    refine hup.trans ?_
    have hscale : A / c * (Real.log W₀ + 5 * (Real.log 3 + Real.log R)) + 1 / 2 ≤
        (5 / c) * A * (V ω + Real.log R) := by
      dsimp only [V, K, W₀]
      have h := Real.log_nonneg hW₀
      have h₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
      apply (mul_le_mul_iff_right₀ hc).1
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) hc.le, mul_nonneg hApos.le h,
        mul_nonneg hApos.le h₃, mul_nonneg hApos.le hc.le]
    have hlast : (5 / c) * A * (V ω + Real.log R) ≤ C * A * (V ω + Real.log R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hApos.le)
        (add_nonneg hV (Real.log_nonneg hr))
    linarith only [hscale, hlast]

end KPZ
