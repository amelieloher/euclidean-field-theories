module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Proofs.Sec08.BoundedInput.PlaneConvex
public import KPZ.Defs.Growth
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.BoundedInput.LatticeMoment
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import KPZ.Proofs.Weak.SmallTorus.LongHeights

/-! The two-ended field envelope in Step 2 of Lemma 8.11. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

private theorem mean_twoEnded {η : Mollifier} {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {S : ℝ} (hS : 2 ≤ S) (x y : Plane) :
    (∫ ω, twoEndedHeight η d v ξ 0 S x y ω ∂P) =
      ∫ ω, twoEndedHeight η d v ξ 0 S 0 0 ω ∂P := by
  let α : Plane := S⁻¹ • (y - x)
  have he : x + S • α = y := by
    dsimp only [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : S ≠ 0), one_smul]
    abel
  have hh (x y : Plane) := (twoEndedConvex η d v l hd hv hdl Ω P ξ hξ 0 S (by simpa using hS)).2.1 x y
  have hlaw := (twoEndedInvariance η d v l hd hv hdl Ω P ξ hξ x α 0 1
    (fun _ => 0) (fun _ => S) (fun _ => 0) (fun _ => 0) (fun _ => by simpa using hS)).1
  simp only [add_zero, zero_add, zero_smul, he] at hlaw
  let e (f : Fin 1 → ℝ) := f 0
  have hm : Measurable e := measurable_pi_apply _
  have hm₁ : Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 S x y ω) :=
    Measurable.of_eval fun _ => hh x y
  have hm₂ : Measurable (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 S 0 0 ω) :=
    Measurable.of_eval fun _ => hh 0 0
  have hmap := congrArg (Measure.map e) hlaw
  rw [Measure.map_map hm hm₁, Measure.map_map hm hm₂] at hmap
  change P.map (twoEndedHeight η d v ξ 0 S x y) = P.map (twoEndedHeight η d v ξ 0 S 0 0) at hmap
  have hi (x y : Plane) : Integrable (twoEndedHeight η d v ξ 0 S x y) P := by
    apply memLp_one_iff_integrable.mp
    exact twoEndedIntegrable η d v l hd hv hdl Ω P ξ hξ 0 S (by simpa using hS) x y 1 ENNReal.one_ne_top
  have h₁ := integral_map (hi x y).aestronglyMeasurable.aemeasurable
    (stronglyMeasurable_id.aestronglyMeasurable (μ := P.map (twoEndedHeight η d v ξ 0 S x y)))
  have h₂ := integral_map (hi 0 0).aestronglyMeasurable.aemeasurable
    (stronglyMeasurable_id.aestronglyMeasurable (μ := P.map (twoEndedHeight η d v ξ 0 S 0 0)))
  exact h₁.symm.trans ((congrArg (fun μ : Measure ℝ => ∫ z, id z ∂μ) hmap).trans h₂)

private theorem semiconvex_twoEnded {f : Plane → Plane → ℝ} {S : ℝ} (hS : 0 < S)
    (hc : ConvexOn ℝ univ fun z : Plane × Plane =>
      f z.1 z.2 + Real.log (heatKernel S (z.2 - z.1)) + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) :
    (∀ y : Plane, ConvexOn ℝ univ (fun x => f x y + ‖x‖ ^ 2 / 2)) ∧
    ∀ x : Plane, ConvexOn ℝ univ (fun y => f x y + ‖y‖ ^ 2 / 2) := by
  let L : Plane × Plane →ₗ[ℝ] Plane := LinearMap.snd ℝ Plane Plane - LinearMap.fst ℝ Plane Plane
  have hcv : ConvexOn ℝ univ (fun z : Plane × Plane => ‖z.2 - z.1‖ ^ 2) := by
    simpa only [preimage_univ, Function.comp_def, L, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] using convex_norm_sq.comp_linearMap L
  have hneg : ConvexOn ℝ univ (fun z : Plane × Plane =>
      -Real.log (heatKernel S (z.2 - z.1))) := by
    refine ((hcv.smul (by positivity : 0 ≤ (2 * S)⁻¹)).add_const (Real.log (2 * Real.pi * S))).congr ?_
    intro z _
    simp only [Pi.add_apply, heatKernel]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
      smul_eq_mul, ← div_eq_inv_mul]
    ring
  have H : ConvexOn ℝ univ (fun z : Plane × Plane => f z.1 z.2 + ‖z.1‖ ^ 2 / 2 + ‖z.2‖ ^ 2 / 2) := by
    refine (hc.add hneg).congr ?_
    intro z _
    simp only [Pi.add_apply]
    ring
  constructor
  · intro y
    have H' := H.comp_affineMap ((AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane y))
    rw [preimage_univ] at H'
    refine (H'.add_const (-(‖y‖ ^ 2 / 2))).congr ?_
    intro z _
    simp only [Pi.add_apply, Function.comp_def, AffineMap.prod_apply, AffineMap.id_apply,
      AffineMap.const_apply, add_neg_cancel_right]
  · intro x
    have H' := H.comp_affineMap ((AffineMap.const ℝ Plane x).prod (AffineMap.id ℝ Plane))
    rw [preimage_univ] at H'
    refine (H'.add_const (-(‖x‖ ^ 2 / 2))).congr ?_
    intro z _
    simp only [Pi.add_apply, Function.comp_def, AffineMap.prod_apply, AffineMap.id_apply, AffineMap.const_apply]
    ring

private theorem scale_fluctuation {r : ℝ} (hr : 1 ≤ r) :
    Real.sqrt (r ^ (5 / 4 : ℝ) + 1) / r ^ (3 / 4 : ℝ) ≤ 2 * r ^ (-(1 / 8) : ℝ) := by
  have hr0 := zero_lt_one.trans_le hr
  have ht : 1 ≤ r ^ (5 / 4 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have h := Real.sqrt_le_sqrt (show r ^ (5 / 4 : ℝ) + 1 ≤ 2 * r ^ (5 / 4 : ℝ) by linarith)
  have h₂ : Real.sqrt (2 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have he : Real.sqrt (r ^ (5 / 4 : ℝ)) = r ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
    norm_num
  rw [he] at h
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hr0 _)).2
  rw [mul_assoc, ← Real.rpow_add hr0, show -(1 / 8 : ℝ) + 3 / 4 = 5 / 8 by norm_num]
  exact h.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr0.le _))

/-- The random coefficient in the two-ended bound has uniformly bounded moments.
Here `q ≥ 64` covers the counting estimate directly. -/
public theorem twoEnded_envelope (η : Mollifier) (C₀ q : ℝ) (hC₀ : 1 ≤ C₀) (hq : 64 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {r : ℝ}, 1 ≤ r → ∃ θ : Ω → ℝ,
        MemLp θ (ENNReal.ofReal q) P ∧ eLpNorm θ (ENNReal.ofReal q) P ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P, 1 ≤ θ ω ∧ ∀ x y : Plane, ‖y‖ ≤ 4 * r →
          |twoEndedHeight η d v ξ 0 (r ^ (5 / 4 : ℝ) + 1) x y ω -
            (∫ ω', twoEndedHeight η d v ξ 0 (r ^ (5 / 4 : ℝ) + 1) 0 0 ω' ∂P)| ≤
            r ^ (3 / 4 : ℝ) * θ ω * (1 + ‖x‖ / r) := by
  obtain ⟨_, Cp, _, hCp, hrough⟩ := KPZ.Weak.longHeights η C₀ hC₀
  refine ⟨6480 * (2 * Cp q) + 8, by positivity [hCp q], ?_⟩
  intro d v hw l hl hdl Ω _ P _ ξ hξ r hr
  have hql : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 := zero_lt_one.trans_le hr
  let S := r ^ (5 / 4 : ℝ) + 1
  let h := r ^ (3 / 4 : ℝ)
  have hS : 2 ≤ S := by dsimp only [S]; linarith [Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hh : 1 ≤ h := Real.one_le_rpow hr (by norm_num)
  have hh0 := zero_lt_one.trans_le hh
  let F (x y : Plane) := twoEndedHeight η d v ξ 0 S x y
  let Fmean := ∫ ω, F 0 0 ω ∂P
  obtain ⟨_, hFm, hFc, _⟩ := twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ω P ξ
    hξ.toIsWhiteNoise 0 S (by simpa using hS)
  let X (k : Fin 2 ⊕ Fin 2 → ℤ) (ω : Ω) :=
    (F (latticePoint (k ∘ Sum.inl)) (latticePoint (k ∘ Sum.inr)) ω - Fmean) / h
  have hXm (k : Fin 2 ⊕ Fin 2 → ℤ) : Measurable (X k) :=
    ((hFm _ _).sub measurable_const).div_const _
  have hXnorm (k : Fin 2 ⊕ Fin 2 → ℤ) :
      eLpNorm (X k) (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((2 * Cp q) * r ^ (-(1 / 8) : ℝ)) := by
    let x := latticePoint (k ∘ Sum.inl)
    let y := latticePoint (k ∘ Sum.inr)
    have hmean := mean_twoEnded (η := η) hw.d_pos hw.v_pos.le hdl hξ.toIsWhiteNoise hS x y
    have H := (hrough d v hw l hl hdl Ω P ξ hξ 0 S (by simpa using hS) x y).2.2 q hql
    rw [hmean, sub_zero] at H
    rw [show X k = h⁻¹ • (fun ω => F x y ω - Fmean) from funext fun ω => by
      change (F x y ω - Fmean) / h = h⁻¹ * (F x y ω - Fmean)
      rw [div_eq_inv_mul]]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hh0.le)]
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Cp q * (Real.sqrt S / h) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc, mul_comm 2 (Cp q)] using
          mul_le_mul_of_nonneg_left (scale_fluctuation hr) (hCp q).le
  obtain ⟨T, hTm, hT, hTall⟩ :=
    lattice_moment (ι := Fin 2 ⊕ Fin 2) (by simp) hq (by positivity [hCp q]) hr hXm hXnorm
  let θ (ω : Ω) := 81 * T ω + 8
  have hθm := (hTm.const_smul (81 : ℝ)).add (memLp_const (8 : ℝ))
  have hθnorm : eLpNorm θ (ENNReal.ofReal q) P ≤ ENNReal.ofReal (6480 * (2 * Cp q) + 8) := by
    have hq' : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hql
    change eLpNorm ((81 : ℝ) • T + fun _ => (8 : ℝ)) (ENNReal.ofReal q) P ≤ _
    apply (eLpNorm_add_le (μ := P) hq').trans
    have hP0 : P ≠ 0 := by
      intro hp0
      have he := measure_univ (μ := P)
      simp [hp0] at he
    rw [eLpNorm_const_smul, eLpNorm_const _ (by positivity : ENNReal.ofReal q ≠ 0) hP0,
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 81), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ ENNReal.ofReal 81)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity [hCp q]) (by norm_num)]
    ring_nf
    exact le_rfl
  refine ⟨θ, hθm, hθnorm, ?_⟩
  filter_upwards [hTall] with ω ⟨hT0, hω⟩
  refine ⟨by dsimp only [θ]; linarith only [hT0], fun x y hy => ?_⟩
  let f (z w : Plane) := F z w ω - Fmean
  have hsep := semiconvex_twoEnded (f := fun z w => F z w ω) (zero_lt_two.trans_le hS)
    (by simpa only [sub_zero] using hFc ω)
  have hneg (z : ℝ) (g : Plane → ℝ) (hc : ConvexOn ℝ univ (fun x => g x + ‖x‖ ^ 2 / 2)) :
      ConvexOn ℝ univ (fun x => (g x - z) + ‖x‖ ^ 2 / 2) :=
    (hc.add_const (-z)).congr (fun _ _ => by simp only [Pi.add_apply]; ring)
  let W := 8 + ‖x‖ / r
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hgrid (k m : Fin 2 → ℤ) (hk : ‖latticePoint k - x‖ ≤ 4) (hm : ‖latticePoint m - y‖ ≤ 4) :
      |f (latticePoint k) (latticePoint m)| ≤ h * T ω * (1 + W) := by
    let i := Sum.elim k m
    have hk' : ‖latticePoint k‖ ≤ r * W := calc
      _ ≤ ‖latticePoint k - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (latticePoint k - x) x
      _ ≤ _ := by
        have hW' : r * W = 8 * r + ‖x‖ := by dsimp only [W]; field_simp
        rw [hW']
        linarith only [hk, hr]
    have hm' : ‖latticePoint m‖ ≤ r * W := calc
      _ ≤ ‖latticePoint m - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (latticePoint m - y) y
      _ ≤ _ := by
        have hW' : r * W = 8 * r + ‖x‖ := by dsimp only [W]; field_simp
        rw [hW']
        linarith only [hm, hr, hy, norm_nonneg x]
    have hi (j : Fin 2 ⊕ Fin 2) : |(i j : ℝ)| ≤ r * W := by
      cases j with
      | inl j => exact (PiLp.norm_apply_le (latticePoint k) j).trans hk'
      | inr j => exact (PiLp.norm_apply_le (latticePoint m) j).trans hm'
    have hle := hω i W hW hi
    change |f (latticePoint k) (latticePoint m) / h| ≤ _ at hle
    rw [abs_div, abs_of_pos hh0] at hle
    nlinarith only [(div_le_iff₀ hh0).1 hle]
  have hsnd (k : Fin 2 → ℤ) (hk : ‖latticePoint k - x‖ ≤ 4) :
      |f (latticePoint k) y| ≤ 3 * (h * T ω * (1 + W)) + 2 :=
    abs_le_of_plane_lattice (hneg Fmean (fun w => F (latticePoint k) w ω) (hsep.2 _))
      y (fun m hm => hgrid k m hk hm)
  have hout := abs_le_of_plane_lattice (hneg Fmean (fun z => F z y ω) (hsep.1 _)) x hsnd
  change |f x y| ≤ h * (81 * T ω + 8) * (1 + ‖x‖ / r)
  have hδ : 0 ≤ ‖x‖ / r := by positivity
  dsimp only [W] at hout
  nlinarith only [hout, mul_nonneg (mul_nonneg hh0.le hT0) hδ,
    mul_nonneg hh0.le hδ, hh]

end KPZ.BoundedInputProof.SmallTorus
