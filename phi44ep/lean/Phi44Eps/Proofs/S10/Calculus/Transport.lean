module

public import Phi44Eps.Statements.S9.Forms
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals over configurations modulo translations (paper, Lemma 10.6, lines 3585–3602)

`∫ G(a) da = ∫∫ G(a + x) dx da₂⋯da_ℓ` with `a₁ = 0`; so for a function of two configurations that does not change under common translations one may fix a point of the one or of the other
(`transport`). The weight `(1 + diam a)^400` of the norm, and the indicator that two configurations are close.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

/-! ### The pinned volume -/

private theorem sigmaFinite_pin {l : ℕ} (i : Fin l) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
  split <;> infer_instance

public theorem sigmaFinite_pinnedVolume (l : ℕ) : SigmaFinite (pinnedVolume l) := by
  have := fun i : Fin l => sigmaFinite_pin i
  unfold pinnedVolume
  infer_instance

private theorem piFinSuccAbove_symm_apply {k : ℕ} (p : Space × (Fin k → Space)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm p = Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2

private theorem measurable_cons {k : ℕ} : Measurable fun p : Space × (Fin k → Space) => (Fin.cons p.1 p.2 : Fin (k + 1) → Space) := by
  rw [← show ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm = _ from funext piFinSuccAbove_symm_apply]
  exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm.measurable

private theorem lintegral_volume_cons {k : ℕ} {F : (Fin (k + 1) → Space) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F a = ∫⁻ x : Space, ∫⁻ y : Fin k → Space, F (Fin.cons x y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Space) 0).symm
  rw [← h.lintegral_comp hF, Measure.volume_eq_prod]
  simp only [piFinSuccAbove_symm_apply]
  exact lintegral_prod _ (hF.comp measurable_cons).aemeasurable

private theorem lintegral_pinned_cons {k : ℕ} {F : (Fin (k + 1) → Space) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F a ∂pinnedVolume (k + 1) = ∫⁻ y : Fin k → Space, F (Fin.cons 0 y) := by
  have := fun i : Fin (k + 1) => sigmaFinite_pin i
  have h := (measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) => if i.val = 0 then Measure.dirac (0 : Space) else volume) 0).symm
  have hm : Measurable fun p : Space × (Fin k → Space) => F (Fin.cons p.1 p.2) := hF.comp measurable_cons
  have hμ : (Measure.pi fun j : Fin k => if ((0 : Fin (k + 1)).succAbove j).val = 0 then Measure.dirac (0 : Space) else volume) = volume := by
    simp only [Fin.succAbove_zero, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    rfl
  rw [pinnedVolume, ← h.lintegral_comp hF, hμ]
  simp only [piFinSuccAbove_symm_apply, Fin.val_zero, ite_true]
  rw [lintegral_prod _ hm.aemeasurable, lintegral_dirac' _ hm.lintegral_prod_right']

/-- The integral over all configurations is one over the configurations with the first point at the origin and over a translation. -/
public theorem lintegral_eq_pinned {m : ℕ} (hm : 1 ≤ m) {G : (Fin m → Space) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ a, G a = ∫⁻ a, (∫⁻ x : Space, G (fun i => a i + x)) ∂pinnedVolume m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : Measurable fun p : (Fin (k + 1) → Space) × Space => G fun i => p.1 i + p.2 := hG.comp (by fun_prop)
  rw [lintegral_pinned_cons h1.lintegral_prod_right', lintegral_volume_cons hG]
  have h2 : Measurable fun p : (Fin k → Space) × Space => G fun i => (Fin.cons 0 p.1 : Fin (k + 1) → Space) i + p.2 := by
    refine hG.comp (Measurable.of_eval fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := volume) (ν := volume) (f := fun (y : Fin k → Space) (x : Space) => G fun i => (Fin.cons 0 y : Fin (k + 1) → Space) i + x) h2.aemeasurable).symm
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_right_eq_self (fun y : Fin k → Space => G (Fin.cons x y)) fun _ => x]
  refine lintegral_congr fun y => ?_
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- For a function of two configurations that does not change under common translations one may fix the first point of the one or of the other. -/
public theorem transport {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {H : (Fin m → Space) → (Fin n → Space) → ℝ≥0∞}
    (hH : Measurable fun p : (Fin m → Space) × (Fin n → Space) => H p.1 p.2)
    (hinv : ∀ a b (c : Space), H (fun i => a i + c) (fun j => b j + c) = H a b) :
    ∫⁻ a, (∫⁻ b, H a b) ∂pinnedVolume m = ∫⁻ b, (∫⁻ a, H a b) ∂pinnedVolume n := by
  have := sigmaFinite_pinnedVolume m
  have := sigmaFinite_pinnedVolume n
  have e1 (a : Fin m → Space) : ∫⁻ b, H a b = ∫⁻ b, (∫⁻ x : Space, H a (fun i => b i + x)) ∂pinnedVolume n :=
    lintegral_eq_pinned hn (hH.comp measurable_prodMk_left)
  have e2 (b : Fin n → Space) : ∫⁻ a, H a b = ∫⁻ a, (∫⁻ x : Space, H (fun i => a i + x) b) ∂pinnedVolume m :=
    lintegral_eq_pinned hm (hH.comp measurable_prodMk_right)
  simp only [e1, e2]
  have h3 : Measurable fun p : ((Fin m → Space) × (Fin n → Space)) × Space => H p.1.1 fun i => p.1.2 i + p.2 :=
    hH.comp (g := fun p => H p.1 p.2) (f := fun p : ((Fin m → Space) × (Fin n → Space)) × Space => (p.1.1, fun i => p.1.2 i + p.2)) (by fun_prop)
  rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun b => lintegral_congr fun a => ?_
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  rw [← hinv a _ x]
  simp

/-! ### The weight -/

public theorem dist_le_configDiam {m : ℕ} (a : Fin m → Space) (i j : Fin m) : ‖a i - a j‖ ≤ configDiam a := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (Set.finite_range a).isBounded (Set.mem_range_self i) (Set.mem_range_self j)

public theorem configDiam_nonneg {m : ℕ} (a : Fin m → Space) : 0 ≤ configDiam a := Metric.diam_nonneg

public theorem configDiam_le {m : ℕ} {a : Fin m → Space} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖a i - a j‖ ≤ r) : configDiam a ≤ r := by
  refine Metric.diam_le_of_forall_dist_le hr ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm]
  exact h i j

public theorem configDiam_add {m : ℕ} (a : Fin m → Space) (c : Space) : configDiam (fun i => a i + c) = configDiam a := by
  refine le_antisymm (configDiam_le (configDiam_nonneg a) fun i j => ?_) (configDiam_le (configDiam_nonneg _) fun i j => ?_)
  · rw [add_sub_add_right_eq_sub]; exact dist_le_configDiam a i j
  · simpa only [add_sub_add_right_eq_sub] using dist_le_configDiam (fun i => a i + c) i j

/-- Two configurations whose points are at distance at most `r` have diameters that differ by at most `2r`. -/
public theorem configDiam_le_add {m : ℕ} {a b : Fin m → Space} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖b i - a i‖ ≤ r) : configDiam a ≤ configDiam b + 2 * r := by
  refine configDiam_le (by linarith only [hr, configDiam_nonneg b]) fun i j => ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub (a i) (b i) (a j)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (b i) (b j) (a j)
  rw [norm_sub_rev (a i) (b i)] at h1
  linarith only [h1, h2, h i, h j, dist_le_configDiam b i j]

public theorem continuous_configDiam {m : ℕ} : Continuous fun a : Fin m → Space => configDiam a := by
  refine (LipschitzWith.of_le_add_mul 2 fun a b => ?_).continuous
  have h := configDiam_le_add (a := a) (b := b) dist_nonneg fun i => by
    rw [← dist_eq_norm, dist_comm]; exact dist_le_pi_dist a b i
  simpa using h

/-- The weight `(1 + diam a)^400` of the norm. -/
@[irreducible] public def weight {m : ℕ} (a : Fin m → Space) : ℝ≥0∞ := ENNReal.ofReal ((1 + configDiam a) ^ 400)

public theorem weight_eq {m : ℕ} (a : Fin m → Space) : weight a = ENNReal.ofReal ((1 + configDiam a) ^ 400) := by rw [weight]

public theorem measurable_weight {m : ℕ} : Measurable (weight : (Fin m → Space) → ℝ≥0∞) := by
  simp only [funext weight_eq]
  exact ((continuous_const.add continuous_configDiam).pow 400).measurable.ennreal_ofReal

public theorem weight_add {m : ℕ} (a : Fin m → Space) (c : Space) : weight (fun i => a i + c) = weight a := by
  rw [weight_eq, configDiam_add, weight_eq]

public theorem one_le_weight {m : ℕ} (a : Fin m → Space) : 1 ≤ weight a := by
  rw [weight_eq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith only [configDiam_nonneg a]))

/-- `(1 + diam a)^400 ≤ C^400 X^400` if `1 + diam a ≤ C X`. -/
public theorem weight_le {m : ℕ} {a : Fin m → Space} {C X : ℝ} (hC : 0 ≤ C) (h : 1 + configDiam a ≤ C * X) :
    weight a ≤ ENNReal.ofReal (C ^ 400) * ENNReal.ofReal (X ^ 400) := by
  rw [weight_eq, ← ENNReal.ofReal_mul (pow_nonneg hC _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith only [configDiam_nonneg a]) h _)

/-! ### Close configurations -/

/-- The indicator of `|c_i - a_i| ≤ 2` for all `i`. -/
@[irreducible] public def near {m : ℕ} (c a : Fin m → Space) : ℝ≥0∞ := open Classical in if ∀ i, ‖c i - a i‖ ≤ 2 then 1 else 0

public theorem near_eq_one {m : ℕ} {c a : Fin m → Space} (h : ∀ i, ‖c i - a i‖ ≤ 2) : near c a = 1 := by
  unfold near
  exact ite_eq_left h

public theorem near_eq_zero {m : ℕ} {c a : Fin m → Space} (h : ¬∀ i, ‖c i - a i‖ ≤ 2) : near c a = 0 := by
  unfold near
  exact ite_eq_right h

public theorem measurable_near {m : ℕ} : Measurable fun p : (Fin m → Space) × (Fin m → Space) => near p.1 p.2 := by
  classical
  unfold near
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {p : (Fin m → Space) × (Fin m → Space) | ∀ i, ‖p.1 i - p.2 i‖ ≤ 2} = ⋂ i, {p | ‖p.1 i - p.2 i‖ ≤ 2} := by ext; simp
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).measurableSet

public theorem measurable_near_left {m : ℕ} (c : Fin m → Space) : Measurable (near c) :=
  Measurable.comp (g := fun p : (Fin m → Space) × (Fin m → Space) => near p.1 p.2) (f := fun a => (c, a)) measurable_near measurable_prodMk_left

public theorem near_add {m : ℕ} (c a : Fin m → Space) (x : Space) : near (fun i => c i + x) (fun i => a i + x) = near c a := by
  simp only [near, add_sub_add_right_eq_sub]

/-- The volume of the ball of radius two. -/
@[expose] public def ballVol : ℝ≥0∞ := volume (Metric.closedBall (0 : Space) 2)

public theorem ballVol_ne_top : ballVol ≠ ⊤ := measure_closedBall_lt_top.ne

/-- `∫ 1{|c_i - a_i| ≤ 2 for all i} da ≤ V^m`. -/
public theorem lintegral_near {m : ℕ} (c : Fin m → Space) : ∫⁻ a, near c a = ballVol ^ m := by
  classical
  have h : (fun a => near c a) = (Set.pi Set.univ fun i => Metric.closedBall (c i) 2).indicator 1 := by
    funext a
    simp only [near, Set.indicator_apply, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev (a _), Pi.one_apply]
  rw [h, lintegral_indicator_one (MeasurableSet.univ_pi fun i => measurableSet_closedBall), volume_pi_pi]
  have hv (x : Space) : volume (Metric.closedBall x 2) = ballVol := Measure.addHaar_closedBall_center volume x 2
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Integration of the weight over the configurations close to `c`. -/
public theorem lintegral_weight_near_le {m : ℕ} (c : Fin m → Space) {B : ℝ≥0∞} (h : ∀ a, (∀ i, ‖c i - a i‖ ≤ 2) → weight a ≤ B) :
    ∫⁻ a, weight a * near c a ≤ B * ballVol ^ m := by
  rw [← lintegral_near c, ← lintegral_const_mul _ (measurable_near_left c)]
  refine lintegral_mono fun a => ?_
  dsimp only
  by_cases ha : ∀ i, ‖c i - a i‖ ≤ 2
  · rw [near_eq_one ha, mul_one, mul_one]
    exact h a ha
  · simp only [near_eq_zero ha, mul_zero, le_refl]

end Phi44Eps.Proofs.KernelNorm
