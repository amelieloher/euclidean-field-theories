module

public import KPZ.Defs.Bridge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Function
import KPZ.Proofs.Common.Bridge

/-!
# Finite-dimensional bridge densities

Repeated bridge splitting gives the density of positions at ordered interior
times, as needed in Step 3 of the proof of Lemma 8.2. The logarithm is written as a sum
of Gaussian heat-kernel logarithms.
-/

open Filter MeasureTheory Set
open scoped ENNReal unitInterval InnerProductSpace

namespace KPZ.TailsHeight

noncomputable section

@[expose] public def logHeat (T : ℝ) (z : Plane) :=
  Real.log (2 * Real.pi * T)⁻¹ - ‖z‖ ^ 2 / (2 * T)

private theorem exp_logHeat (T : ℝ) (hT : 0 < T) (z : Plane) :
    Real.exp (logHeat T z) = heatKernel T z := by
  rw [logHeat, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity), heatKernel]
  congr 1
  ring_nf

/-- The log density of the positions, obtained by successively exposing the first position. -/
@[expose] public def logBridgeMeshDensity (s t : ℝ) (x y : Plane) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → Plane) → ℝ
  | 0, _, _ => 0
  | _n + 1, r, a =>
    logHeat (r 0 - s) (a 0 - x) + logHeat (t - r 0) (y - a 0) -
      logHeat (t - s) (y - x) +
        logBridgeMeshDensity (r 0) t (a 0) y (r ∘ Fin.succ) (a ∘ Fin.succ)

private theorem continuous_logHeat (T : ℝ) : Continuous (logHeat T) := by
  unfold logHeat
  fun_prop

/-- For fixed times and ending point, the log density is jointly continuous in the start and
the mesh positions. -/
public theorem continuous_logBridgeMeshDensity (s t : ℝ) (y : Plane) {n : ℕ} (r : Fin n → ℝ) :
    Continuous fun q : Plane × (Fin n → Plane) => logBridgeMeshDensity s t q.1 y r q.2 := by
  induction n generalizing s with
  | zero =>
    simp only [logBridgeMeshDensity]
    exact continuous_const
  | succ n ih =>
    simp only [logBridgeMeshDensity]
    have h₀ : Continuous fun q : Plane × (Fin (n + 1) → Plane) => q.2 0 :=
      (continuous_apply 0).comp continuous_snd
    exact (((continuous_logHeat _).comp (h₀.sub continuous_fst)).add
      ((continuous_logHeat _).comp (continuous_const.sub h₀))).sub
      ((continuous_logHeat _).comp (continuous_const.sub continuous_fst)) |>.add
      ((ih (r 0) (r ∘ Fin.succ)).comp
        (h₀.prodMk (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)))

private def unnormalizedLog (s t : ℝ) (y : Plane) {n : ℕ} (r : Fin n → ℝ)
    (p : Plane × (Fin n → Plane)) : ℝ :=
  logBridgeMeshDensity s t p.1 y r p.2 + logHeat (t - s) (y - p.1)

private def firstStep {n : ℕ} : Plane × (Fin (n + 1) → Plane) →ₗ[ℝ] Plane where
  toFun p := p.2 0 - p.1
  map_add' p q := by change p.2 0 + q.2 0 - (p.1 + q.1) = _; abel
  map_smul' a p := by change a • p.2 0 - a • p.1 = _; simp only [smul_sub, RingHom.id_apply]

private def tailStep {n : ℕ} :
    (Plane × (Fin (n + 1) → Plane)) →ₗ[ℝ] (Plane × (Fin n → Plane)) where
  toFun p := (p.2 0, p.2 ∘ Fin.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem unnormalizedLog_succ (s t : ℝ) (y : Plane) {n : ℕ} (r : Fin (n + 1) → ℝ)
    (p : Plane × (Fin (n + 1) → Plane)) :
    unnormalizedLog s t y r p = logHeat (r 0 - s) (firstStep p) +
      unnormalizedLog (r 0) t y (r ∘ Fin.succ) (tailStep p) := by
  simp only [unnormalizedLog, logBridgeMeshDensity, firstStep, tailStep,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

private theorem logHeat_concave_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ) (hT : 0 < T) (L : E →ₗ[ℝ] Plane) (c : Plane) :
    ConcaveOn ℝ univ fun p => logHeat T (L p + c) := by
  have hn : ConvexOn ℝ univ (fun z : Plane => ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (convexOn_univ_norm.2
      (mem_univ x) (mem_univ y) ha hb hab) 2).trans
      ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  have hc : ConcaveOn ℝ univ (logHeat T) := by
    refine ((hn.smul (by positivity : 0 ≤ (2 * T)⁻¹)).neg.add_const (Real.log (2 * Real.pi * T)⁻¹)).congr ?_
    intro z _
    change -((2 * T)⁻¹ * ‖z‖ ^ 2) + Real.log (2 * Real.pi * T)⁻¹ =
      Real.log (2 * Real.pi * T)⁻¹ - ‖z‖ ^ 2 / (2 * T)
    ring
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  have he : L (a • p + b • q) + c = a • (L p + c) + b • (L q + c) := by
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  change a • logHeat T (L p + c) + b • logHeat T (L q + c) ≤ logHeat T (L (a • p + b • q) + c)
  rw [he]
  exact hc.2 (mem_univ _) (mem_univ _) ha hb hab

private theorem unnormalizedLog_concave {n : ℕ} (s t : ℝ) (y : Plane) (hst : s < t)
    (r : Fin n → ℝ) (hs : ∀ i, s < r i) (ht : ∀ i, r i < t) (hr : StrictMono r) :
    ConcaveOn ℝ univ (unnormalizedLog s t y r) := by
  induction n generalizing s with
  | zero =>
    have h := logHeat_concave_affine (t - s) (sub_pos.mpr hst)
      (-(LinearMap.fst ℝ Plane (Fin 0 → Plane))) y
    refine h.congr fun p _ => ?_
    simp only [unnormalizedLog, logBridgeMeshDensity, zero_add, LinearMap.neg_apply,
      LinearMap.fst_apply, sub_eq_add_neg, add_comm]
  | succ n ih =>
    have h₀ := logHeat_concave_affine (r 0 - s) (sub_pos.mpr (hs 0)) (firstStep (n := n)) 0
    have h₁ := ih (r 0) (ht 0) (r ∘ Fin.succ)
      (fun i => hr (Fin.succ_pos i)) (fun i => ht i.succ)
      (fun _ _ hij => hr (Fin.succ_lt_succ_iff.mpr hij))
    have h₂ : ConcaveOn ℝ univ (unnormalizedLog (r 0) t y (r ∘ Fin.succ) ∘ tailStep) := by
      simpa only [preimage_univ] using h₁.comp_linearMap tailStep
    exact (h₀.add h₂).congr fun p _ => by
      rw [unnormalizedLog_succ]
      simp only [Pi.add_apply, add_zero, firstStep, tailStep, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply]

/-- At fixed endpoints the log density of all mesh positions is concave. -/
public theorem logBridgeMeshDensity_concave {n : ℕ} (s t : ℝ) (x y : Plane) (hst : s < t)
    (r : Fin n → ℝ) (hs : ∀ i, s < r i) (ht : ∀ i, r i < t) (hr : StrictMono r) :
    ConcaveOn ℝ univ (logBridgeMeshDensity s t x y r) := by
  have h := unnormalizedLog_concave s t y hst r hs ht hr
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  have hc := h.2 (mem_univ (x, p)) (mem_univ (x, q)) ha hb hab
  have he : a • (x, p) + b • (x, q) = (x, a • p + b • q) := by
    apply Prod.ext
    · change a • x + b • x = x
      rw [← add_smul, hab, one_smul]
    · rfl
  rw [he] at hc
  change a * (logBridgeMeshDensity s t x y r p + logHeat (t - s) (y - x)) +
    b * (logBridgeMeshDensity s t x y r q + logHeat (t - s) (y - x)) ≤
      logBridgeMeshDensity s t x y r (a • p + b • q) + logHeat (t - s) (y - x) at hc
  simp only [smul_eq_mul]
  nlinarith only [hc, congrArg (· * logHeat (t - s) (y - x)) hab]

private theorem logHeat_translate_combo (T : ℝ) (x y u : Plane) (a b : ℝ) (hab : a + b = 1) :
    logHeat T (a • x + b • y + u) - logHeat T (a • x + b • y) =
      a * (logHeat T (x + u) - logHeat T x) +
        b * (logHeat T (y + u) - logHeat T y) := by
  simp only [logHeat, norm_add_sq_real, inner_add_left, real_inner_smul_left]
  ring_nf
  rw [show b = 1 - a by linarith only [hab]]
  ring

private theorem unnormalizedLog_translate_combo {n : ℕ} (s t : ℝ) (y : Plane) (r : Fin n → ℝ)
    (p q u : Plane × (Fin n → Plane)) (a b : ℝ) (hab : a + b = 1) :
    unnormalizedLog s t y r (a • p + b • q + u) - unnormalizedLog s t y r (a • p + b • q) =
      a * (unnormalizedLog s t y r (p + u) - unnormalizedLog s t y r p) +
        b * (unnormalizedLog s t y r (q + u) - unnormalizedLog s t y r q) := by
  induction n generalizing s with
  | zero =>
    simp only [unnormalizedLog, logBridgeMeshDensity, zero_add, Prod.fst_add]
    change logHeat (t - s) (y - (a • p.1 + b • q.1 + u.1)) -
      logHeat (t - s) (y - (a • p.1 + b • q.1)) =
      a * (logHeat (t - s) (y - (p.1 + u.1)) - logHeat (t - s) (y - p.1)) +
        b * (logHeat (t - s) (y - (q.1 + u.1)) - logHeat (t - s) (y - q.1))
    have hx : y - (a • p.1 + b • q.1) = a • (y - p.1) + b • (y - q.1) := by
      simp only [smul_sub]
      rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [sub_add_eq_sub_sub y _ u.1, sub_add_eq_sub_sub y p.1 u.1,
      sub_add_eq_sub_sub y q.1 u.1, hx]
    simpa only [← sub_eq_add_neg] using
      logHeat_translate_combo (t - s) (y - p.1) (y - q.1) (-u.1) a b hab
  | succ n ih =>
    simp only [unnormalizedLog_succ]
    have hf := logHeat_translate_combo (r 0 - s) (firstStep p) (firstStep q) (firstStep u) a b hab
    have ht := ih (r 0) (r ∘ Fin.succ) (tailStep p) (tailStep q) (tailStep u)
    simp only [map_add, map_smul]
    linarith only [hf, ht]

/-- The log ratio of two translated mesh densities is affine in the translation parameter. -/
public theorem logBridgeMeshDensity_translate_combo {n : ℕ} (s t : ℝ) (x y : Plane)
    (r : Fin n → ℝ) (p q u : Fin n → Plane) (a b : ℝ) (hab : a + b = 1) :
    logBridgeMeshDensity s t x y r (a • p + b • q + u) -
      logBridgeMeshDensity s t x y r (a • p + b • q) =
        a * (logBridgeMeshDensity s t x y r (p + u) - logBridgeMeshDensity s t x y r p) +
        b * (logBridgeMeshDensity s t x y r (q + u) - logBridgeMeshDensity s t x y r q) := by
  have hh := unnormalizedLog_translate_combo s t y r (x, p) (x, q) (0, u) a b hab
  have he : a • (x, p) + b • (x, q) = (x, a • p + b • q) := by
    apply Prod.ext
    · change a • x + b • x = x
      rw [← add_smul, hab, one_smul]
    · rfl
  rw [he] at hh
  simp only [unnormalizedLog, Prod.fst_add, Prod.snd_add, add_zero] at hh
  linarith only [hh]

private theorem mesh_density_factor {n : ℕ} {s t : ℝ} (x y : Plane) (r : Fin (n + 1) → ℝ)
    (hs : s < r 0) (ht : r 0 < t) (u : Plane) (a : Fin n → Plane) :
    ENNReal.ofReal (Real.exp (logBridgeMeshDensity s t x y r (Fin.cons u a))) =
      ENNReal.ofReal (heatKernel (r 0 - s) (u - x) * heatKernel (t - r 0) (y - u) /
        heatKernel (t - s) (y - x)) *
        ENNReal.ofReal (Real.exp (logBridgeMeshDensity (r 0) t u y (r ∘ Fin.succ) a)) := by
  simp only [logBridgeMeshDensity, Fin.cons_zero, Fin.cons_succ, Function.comp_def,
    Real.exp_add, Real.exp_sub, exp_logHeat _ (sub_pos.mpr hs),
    exp_logHeat _ (sub_pos.mpr ht), exp_logHeat _ (sub_pos.mpr (hs.trans ht))]
  apply ENNReal.ofReal_mul
  have hh (T : ℝ) (hT : 0 < T) (z : Plane) : 0 < heatKernel T z := by
    rw [heatKernel]
    positivity
  exact div_nonneg (mul_nonneg (hh _ (sub_pos.mpr hs) _).le (hh _ (sub_pos.mpr ht) _).le)
    (hh _ (sub_pos.mpr (hs.trans ht)) _).le

/-- Integration against the law of the positions is integration against the mesh density. -/
public theorem lintegral_bridge_mesh {n : ℕ} (s t : ℝ) (x y : Plane) (r : Fin n → ℝ)
    (hs : ∀ i, s < r i) (ht : ∀ i, r i < t) (hr : StrictMono r)
    (F : (Fin n → Plane) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun i => X (r i)) ∂bridge s t x y) =
      ∫⁻ a, ENNReal.ofReal (Real.exp (logBridgeMeshDensity s t x y r a)) * F a := by
  induction n generalizing s x with
  | zero =>
    have h (a : Fin 0 → Plane) : a = 0 := Subsingleton.elim _ _
    simp only [h, logBridgeMeshDensity, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      lintegral_const, measure_univ, mul_one]
    rw [volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    have hr₀ (i : Fin (n + 1)) : r 0 ≤ r i := hr.monotone (Fin.zero_le i)
    let L := fun X : Path => F (fun i => X (r i))
    have hL : Measurable L := hF.comp (Measurable.of_eval fun i => (continuous_eval_const (r i)).measurable)
    have hclamp (X : Path) : L (X.clamp (r 0) t) = L X := by
      apply congrArg F
      funext i
      change X (max (r 0) (min t (r i))) = X (r i)
      rw [min_eq_right (ht i).le, max_eq_right (hr₀ i)]
    have hsplit := Foundations.bridgeSplit s (r 0) t (hs 0) (ht 0) x y
      (fun _ => 1) L measurable_const hL
    simp only [hclamp, one_mul, lintegral_const, measure_univ, mul_one] at hsplit
    change (∫⁻ X, L X ∂bridge s t x y) = _
    rw [hsplit]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0
    have hcons : ∀ (u : Plane) (a : Fin n → Plane), e.symm (u, a) = Fin.cons u a := by
      intro u a
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e]
      · simp [e]
    let q := fun a => ENNReal.ofReal (Real.exp (logBridgeMeshDensity s t x y r a)) * F a
    have hq : Measurable q :=
      (ENNReal.measurable_ofReal.comp
        (((continuous_logBridgeMeshDensity s t y r).measurable.comp
          (measurable_const.prodMk measurable_id)).exp)).mul hF
    change _ = ∫⁻ a, q a
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding q]
    change _ = ∫⁻ a, (q ∘ e.symm) a ∂(volume.prod volume)
    rw [lintegral_prod _ (hq.comp e.symm.measurable).aemeasurable]
    apply lintegral_congr
    intro u
    have hL' : Measurable fun a : Fin n → Plane => F (Fin.cons u a) := by
      simp_rw [← hcons]
      exact hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have htail := ih (r 0) u (r ∘ Fin.succ) (fun i => hr (Fin.succ_pos i))
      (fun i => ht i.succ) (fun _ _ hij => hr (Fin.succ_lt_succ_iff.mpr hij)) _ hL'
    have hstart : (∫⁻ X, L X ∂bridge (r 0) t u y) =
        ∫⁻ X, F (Fin.cons u (fun i => X (r i.succ))) ∂bridge (r 0) t u y := by
      apply lintegral_congr_ae
      filter_upwards [KPZ.bridge_ae_left (r 0) t u y] with X hX
      apply congrArg F
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hX
      · simp only [Fin.cons_succ]
    simp only [Function.comp_apply] at htail
    rw [hstart, htail, ← lintegral_const_mul]
    · apply lintegral_congr
      intro a
      change _ = q (e.symm (u, a))
      rw [hcons]
      unfold q
      rw [mesh_density_factor x y r (hs 0) (ht 0), mul_assoc]
    · exact (ENNReal.measurable_ofReal.comp
        (((continuous_logBridgeMeshDensity (r 0) t y (r ∘ Fin.succ)).measurable.comp
          (measurable_const.prodMk measurable_id)).exp)).mul hL'

end

end KPZ.TailsHeight
