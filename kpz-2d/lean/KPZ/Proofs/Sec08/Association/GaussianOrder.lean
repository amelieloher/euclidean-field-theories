module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Fin.InsertNth

/-! # Covariance for bounded functions with almost sure positive shift inequalities

For the finite Gaussian vectors of the proof of Lemma 8.10, one can use the
shift inequalities directly in the Harris induction. Fubini and equivalence
of the translated Gaussian laws turn a one-coordinate shift inequality into
an inequality for almost every ordered pair of samples in that coordinate.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ

private theorem ae_ordered_pair {A : Type} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    {u : A × ℝ → ℝ} (hu : Measurable u)
    (hshift : ∀ c : ℝ, 0 ≤ c → ∀ᵐ z ∂ν.prod (gaussianReal 0 1),
      u z ≤ u (z.1, z.2 + c)) :
    ∀ᵐ a ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ∀ᵐ y ∂gaussianReal 0 1, x ≤ y → u (a, x) ≤ u (a, y) := by
  let γ := gaussianReal 0 1
  let p : ℝ → A × ℝ → Prop := fun c z => 0 ≤ c → u z ≤ u (z.1, z.2 + c)
  have hc : ∀ᵐ c ∂γ, ∀ᵐ z ∂ν.prod γ, p c z := ae_of_all _ fun c => by
    by_cases h : 0 ≤ c
    · exact (hshift c h).mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ hc => (h hc).elim
  have hp : MeasurableSet {w : ℝ × (A × ℝ) | p w.1 w.2} := by
    apply MeasurableSet.imp
    · exact measurableSet_le measurable_const measurable_fst
    · exact measurableSet_le (hu.comp measurable_snd)
        (hu.comp (measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst)))
  have ht : ∀ᵐ a ∂ν, ∀ᵐ x ∂γ, ∀ᵐ c ∂γ, p c (a, x) :=
    ae_ae_of_ae_prod ((ae_ae_comm hp).mp hc)
  filter_upwards [ht] with a ha
  filter_upwards [ha] with x hx
  have habs : γ ≪ γ.map (fun c : ℝ => x + c) := by
    change gaussianReal 0 1 ≪ (gaussianReal 0 1).map (fun c : ℝ => x + c)
    rw [gaussianReal_map_const_add, zero_add]
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' x one_ne_zero)
  have hset : MeasurableSet {y : ℝ | x ≤ y → u (a, x) ≤ u (a, y)} :=
    (measurableSet_le measurable_const measurable_id).imp
      (measurableSet_le measurable_const (hu.comp measurable_prodMk_left))
  apply habs.ae_le
  apply (ae_map_iff (measurable_const.add measurable_id).aemeasurable hset).2
  filter_upwards [hx] with c hc
  intro h
  change x ≤ x + c at h
  exact hc (by linarith)

private theorem scalar_covariance {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {K : ℝ} (hfB : ∀ x, ‖f x‖ ≤ K) (hgB : ∀ x, ‖g x‖ ≤ K)
    (hf₀ : ∀ᵐ x ∂gaussianReal 0 1, ∀ᵐ y ∂gaussianReal 0 1, x ≤ y → f x ≤ f y)
    (hg₀ : ∀ᵐ x ∂gaussianReal 0 1, ∀ᵐ y ∂gaussianReal 0 1, x ≤ y → g x ≤ g y) :
    (∫ x, f x ∂gaussianReal 0 1) * (∫ x, g x ∂gaussianReal 0 1) ≤
      ∫ x, f x * g x ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  have hfs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 → f p.1 ≤ f p.2} :=
    (measurableSet_le measurable_fst measurable_snd).imp
      (measurableSet_le (hf.comp measurable_fst) (hf.comp measurable_snd))
  have hgs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 → g p.1 ≤ g p.2} :=
    (measurableSet_le measurable_fst measurable_snd).imp
      (measurableSet_le (hg.comp measurable_fst) (hg.comp measurable_snd))
  have hpoint : ∀ᵐ p ∂γ.prod γ, f p.1 * g p.2 + g p.1 * f p.2 ≤
      f p.1 * g p.1 + f p.2 * g p.2 := by
    apply (ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))).2
    filter_upwards [hf₀, hg₀, (ae_ae_comm hfs).mp hf₀, (ae_ae_comm hgs).mp hg₀]
      with x hfx hgx hfy hgy
    filter_upwards [hfx, hgx, hfy, hgy] with y hfxy hgxy hfyx hgyx
    rcases le_total x y with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hfxy h)) (sub_nonneg.mpr (hgxy h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hfyx h)) (sub_nonneg.mpr (hgyx h))]
  have iF : Integrable f γ := .of_bound hf.aestronglyMeasurable K (ae_of_all _ hfB)
  have iG : Integrable g γ := .of_bound hg.aestronglyMeasurable K (ae_of_all _ hgB)
  have iFG : Integrable (fun x => f x * g x) γ := iF.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgB)
  have h := integral_mono_ae ((iF.mul_prod iG).add (iG.mul_prod iF))
    ((iFG.comp_fst γ).add (iFG.comp_snd γ)) hpoint
  rw [integral_add' (iF.mul_prod iG) (iG.mul_prod iF),
    integral_add' (iFG.comp_fst γ) (iFG.comp_snd γ),
    integral_prod_mul, integral_prod_mul,
    integral_fun_fst (fun x => f x * g x), integral_fun_snd (fun x => f x * g x)] at h
  simp only [probReal_univ, one_smul] at h
  linarith only [h, mul_comm (∫ x, f x ∂γ) (∫ x, g x ∂γ)]

/-- Harris's inequality for bounded functions of a finite standard Gaussian vector
with almost sure monotonicity under each nonnegative translation. -/
public theorem gaussianProduct_covariance_nonnegative (n : ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {K : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ K) (hgB : ∀ x, ‖g x‖ ≤ K)
    (hf₀ : ∀ d : Fin n → ℝ, 0 ≤ d → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1),
      f x ≤ f (x + d))
    (hg₀ : ∀ d : Fin n → ℝ, 0 ≤ d → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1),
      g x ≤ g (x + d)) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) *
        (∫ x, g x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤
      ∫ x, f x * g x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  induction n with
  | zero =>
    have ef : f = fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
    have eg : g = fun _ => g 0 := funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [ef, eg]
    simp
  | succ n ih =>
    let γ := gaussianReal 0 1
    let ν := Measure.pi (fun _ : Fin n => γ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let k : (Fin n → ℝ) × ℝ → (Fin (n + 1) → ℝ) := e ∘ Prod.swap
    have hk : MeasurePreserving k (ν.prod γ) (Measure.pi (fun _ : Fin (n + 1) => γ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ) 0).symm.comp
        measurePreserving_swap
    have k_head (p : (Fin n → ℝ) × ℝ) : k p 0 = p.2 := by
      simp only [k, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Prod.fst_swap]
    have k_tail (p : (Fin n → ℝ) × ℝ) (i : Fin n) : k p ((0 : Fin (n + 1)).succAbove i) = p.1 i := by
      simp only [k, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove, Prod.snd_swap]
    have k_add (p q : (Fin n → ℝ) × ℝ) : k (p.1 + q.1, p.2 + q.2) = k p + k q := by
      funext i
      refine (Fin.forall_iff_succAbove (P := fun i =>
        k (p.1 + q.1, p.2 + q.2) i = (k p + k q) i) (0 : Fin (n + 1))).2 ⟨?_, ?_⟩ i
      · simp only [Pi.add_apply, k_head]
      · intro j
        simp only [Pi.add_apply, k_tail]
    have k_pos (p : (Fin n → ℝ) × ℝ) (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) : 0 ≤ k p := by
      intro i
      refine (Fin.forall_iff_succAbove (P := fun i => 0 ≤ k p i)
        (0 : Fin (n + 1))).2 ⟨?_, ?_⟩ i
      · simpa only [k_head] using h₂
      · intro j
        exact (k_tail p j).symm ▸ h₁ j
    let avg (u : (Fin (n + 1) → ℝ) → ℝ) (a : Fin n → ℝ) := ∫ x, u (k (a, x)) ∂γ
    have int_sec {u : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable u)
        {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M) (a : Fin n → ℝ) :
        Integrable (fun x => u (k (a, x))) γ :=
      .of_bound (hm.comp (hk.measurable.comp measurable_prodMk_left)).aestronglyMeasurable M
        (ae_of_all _ fun x => hb _)
    have avg_meas {u : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable u) : Measurable (avg u) :=
      (hm.comp hk.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have avg_bd {u : (Fin (n + 1) → ℝ) → ℝ} {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M)
        (a : Fin n → ℝ) : ‖avg u a‖ ≤ M := by
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := γ) (ae_of_all _ fun x => hb (k (a, x))))
    have pull {u : (Fin (n + 1) → ℝ) → ℝ}
        (h : ∀ d : Fin (n + 1) → ℝ, 0 ≤ d →
          ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => γ), u x ≤ u (x + d))
        (p : (Fin n → ℝ) × ℝ) (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
        ∀ᵐ z ∂ν.prod γ, u (k z) ≤ u (k (z.1 + p.1, z.2 + p.2)) :=
      (hk.quasiMeasurePreserving.tendsto_ae.eventually (h (k p) (k_pos p h₁ h₂))).mono fun z hz => by
        simpa only [k_add] using hz
    have avg_shift {u : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable u)
        (hb : ∀ x, ‖u x‖ ≤ K)
        (h : ∀ d : Fin (n + 1) → ℝ, 0 ≤ d →
          ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => γ), u x ≤ u (x + d))
        (d : Fin n → ℝ) (hd : 0 ≤ d) : ∀ᵐ a ∂ν, avg u a ≤ avg u (a + d) := by
      filter_upwards [Measure.ae_ae_of_ae_prod (pull h (d, 0) hd le_rfl)] with a ha
      exact integral_mono_ae (int_sec hm hb a) (int_sec hm hb (a + d))
        (ha.mono fun x hx => by rwa [add_zero] at hx)
    have scalarOrder {u : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable u)
        (h : ∀ d : Fin (n + 1) → ℝ, 0 ≤ d →
          ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => γ), u x ≤ u (x + d)) :
        ∀ᵐ a ∂ν, ∀ᵐ x ∂γ, ∀ᵐ y ∂γ, x ≤ y → u (k (a, x)) ≤ u (k (a, y)) :=
      ae_ordered_pair ν (u := u ∘ k) (hm.comp hk.measurable) fun c hc =>
        (pull h (0, c) le_rfl hc).mono fun z hz => by
          change u (k z) ≤ u (k (z.1, z.2 + c))
          rw [add_zero] at hz
          exact hz
    have avg_eq {u : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable u) {M : ℝ}
        (hb : ∀ z, ‖u z‖ ≤ M) :
        (∫ z, u z ∂Measure.pi (fun _ : Fin (n + 1) => γ)) = ∫ a, avg u a ∂ν := by
      change (∫ z, u z ∂Measure.pi (fun _ : Fin (n + 1) => γ)) =
        ∫ a, ∫ x, u (k (a, x)) ∂γ ∂ν
      rw [← hk.map_eq, integral_map hk.measurable.aemeasurable hm.aestronglyMeasurable,
        integral_prod]
      exact .of_bound (hm.comp hk.measurable).aestronglyMeasurable M (ae_of_all _ fun x => hb _)
    have hfGb (x : Fin (n + 1) → ℝ) : ‖f x * g x‖ ≤ K * K := by
      rw [norm_mul]
      exact mul_le_mul (hfB x) (hgB x) (norm_nonneg _) ((norm_nonneg _).trans (hfB x))
    calc
      _ = (∫ a, avg f a ∂ν) * (∫ a, avg g a ∂ν) := by rw [avg_eq hf hfB, avg_eq hg hgB]
      _ ≤ ∫ a, avg f a * avg g a ∂ν :=
        ih (avg_meas hf) (avg_meas hg) (avg_bd hfB) (avg_bd hgB)
          (avg_shift hf hfB hf₀) (avg_shift hg hgB hg₀)
      _ ≤ ∫ a, avg (fun z => f z * g z) a ∂ν := by
        have iF : Integrable (avg f) ν :=
          .of_bound (avg_meas hf).aestronglyMeasurable K (ae_of_all _ (avg_bd hfB))
        refine integral_mono_ae
          (iF.mul_bdd (avg_meas hg).aestronglyMeasurable (ae_of_all _ (avg_bd hgB)))
          (.of_bound (avg_meas (hf.mul hg)).aestronglyMeasurable (K * K)
            (ae_of_all _ (avg_bd hfGb))) ?_
        filter_upwards [scalarOrder hf hf₀, scalarOrder hg hg₀] with a hfa hga
        exact scalar_covariance (hf.comp (hk.measurable.comp measurable_prodMk_left))
          (hg.comp (hk.measurable.comp measurable_prodMk_left))
          (fun x => hfB _) (fun x => hgB _) hfa hga
      _ = _ := (avg_eq (hf.mul hg) hfGb).symm

end KPZ
