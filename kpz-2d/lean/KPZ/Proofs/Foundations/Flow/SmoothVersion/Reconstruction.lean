module

public import KPZ.Proofs.Foundations.Flow.SmoothVersion.Anchor
import KPZ.Proofs.Foundations.Flow.SmoothVersion.Moment
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Tensor product reconstruction from coordinate increments

An integration variable equal to zero selects evaluation at the anchor.
A nonzero integration variable selects the corresponding derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.SmoothVersion

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def word : {n : ℕ} → (Fin n → Fin N) → (Fin n → ℝ) → List (Fin N) → List (Fin N)
  | 0, _, _, α => α
  | _ + 1, d, u, α => word (Fin.tail d) (Fin.tail u) (if u 0 = 0 then α else d 0 :: α)

private theorem length_word {n : ℕ} (d : Fin n → Fin N) (u : Fin n → ℝ) (α : List (Fin N)) :
    (word d u α).length ≤ α.length + n := by
  induction n generalizing α with
  | zero => simp [word]
  | succ n ih =>
    rw [word]
    split
    · exact (ih (Fin.tail d) (Fin.tail u) α).trans (by omega)
    · have h := ih (Fin.tail d) (Fin.tail u) (d 0 :: α)
      simp only [List.length_cons] at h
      omega

private theorem measurable_word {n : ℕ} (d : Fin n → Fin N) (α : List (Fin N)) :
    @Measurable _ _ _ ⊤ (fun u : Fin n → ℝ => word d u α) := by
  induction n generalizing α with
  | zero => exact measurable_const
  | succ n ih =>
    classical
    have ht : Measurable (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    have hm : @Measurable _ _ _ ⊤ (fun u : Fin (n + 1) → ℝ =>
        if u 0 = 0 then word (Fin.tail d) (Fin.tail u) α
        else word (Fin.tail d) (Fin.tail u) (d 0 :: α)) :=
      ((ih (Fin.tail d) α).comp ht).ite
      (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_const (a := (0 : ℝ))))
      ((ih (Fin.tail d) (d 0 :: α)).comp ht)
    convert hm using 1
    funext u
    by_cases h : u 0 = 0 <;> simp [word, h]

private noncomputable def shift {n : ℕ} (d : Fin n → Fin N) (u : Fin n → ℝ) : Fin N → ℝ :=
  ∑ j, u j • Pi.single (d j) 1

private theorem continuous_shift {n : ℕ} (d : Fin n → Fin N) : Continuous (shift d) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

private noncomputable def weight {n : ℕ} (v u : Fin n → ℝ) : ℝ :=
  ∏ j, anchorWeight (v j) (u j)

private theorem measurable_weight {n : ℕ} : Measurable (Function.uncurry (@weight n)) :=
  by
    change Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ j : Fin n, anchorWeight (s.1 j) (s.2 j))
    refine Finset.measurable_prod _ fun j _ => ?_
    exact measurable_anchorWeight.comp (show Measurable
      (fun s : (Fin n → ℝ) × (Fin n → ℝ) => (s.1 j, s.2 j)) from
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))

private theorem abs_weight_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {v : Fin n → ℝ}
    (hv : ∀ j, |v j| ≤ R) (u : Fin n → ℝ) : |weight v u| ≤ Real.exp R ^ n := by
  rw [weight, Finset.abs_prod]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun j _ => abs_anchorWeight_le hR (hv j) (u j))

private theorem ae_continuousAt_weight {n : ℕ} (v : Fin n → ℝ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin n => anchorMeasure), ContinuousAt (fun y => weight y u) v := by
  have h : ∀ᵐ u ∂Measure.pi (fun _ : Fin n => anchorMeasure),
      ∀ j, ContinuousAt (fun x => anchorWeight x (u j)) (v j) :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (i := j) (μ := fun _ => anchorMeasure)).eventually
      (ae_continuousAt_anchorWeight (v j))
  filter_upwards [h] with u hu
  exact tendsto_finsetProd _ fun j _ => (hu j).comp (f := fun y : Fin n → ℝ => y j) (continuous_apply j).continuousAt

private noncomputable abbrev axesMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => anchorMeasure)

private noncomputable def sample {n : ℕ} (K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ)
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) (u : Fin n → ℝ) (ω : Ω) : ℝ :=
  K (word d u α) (x + shift d u) ω

private theorem measurable_sample {n : ℕ} {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ}
    (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) :
    Measurable (Function.uncurry (sample K d α x)) := by
  let : MeasurableSpace (List (Fin N)) := ⊤
  have : MeasurableSingletonClass (List (Fin N)) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun z : List (Fin N) × ((Fin N → ℝ) × Ω) => K z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_right fun α => hK α
  exact hm.comp (((measurable_word d α).comp measurable_fst).prodMk
    ((measurable_const.add ((continuous_shift d).measurable.comp measurable_fst)).prodMk
      measurable_snd))

private noncomputable def reconstruct {n : ℕ} (K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ)
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) (v : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∫ u, weight v u * sample K d α x u ω ∂axesMeasure n

private theorem measurable_reconstruct {n : ℕ}
    {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ}
    (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) :
    Measurable (Function.uncurry (reconstruct K d α x)) := by
  have h : Measurable (fun p : ((Fin n → ℝ) × Ω) × (Fin n → ℝ) =>
      weight p.1.1 p.2 * sample K d α x p.2 p.1.2) :=
    (measurable_weight.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((measurable_sample hK d α x).comp (measurable_snd.prodMk measurable_fst.snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := axesMeasure n)).measurable

private theorem integrable_weight_sample {n : ℕ}
    {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ}
    (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) (v : Fin n → ℝ)
    {ω : Ω} (hω : Integrable (fun u => sample K d α x u ω) (axesMeasure n)) :
    Integrable (fun u => weight v u * sample K d α x u ω) (axesMeasure n) := by
  have hmw : Measurable (weight v) :=
    measurable_weight.comp (measurable_const.prodMk measurable_id)
  have hms : Measurable (fun u => sample K d α x u ω) :=
    (measurable_sample hK d α x).comp (measurable_id.prodMk measurable_const)
  refine (hω.abs.const_mul (Real.exp ‖v‖ ^ n)).mono' (hmw.mul hms).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_weight_le (norm_nonneg v) (fun j => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j) u) (abs_nonneg _)

private theorem continuous_reconstruct {n : ℕ}
    {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ}
    (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ)
    {ω : Ω} (hω : Integrable (fun u => sample K d α x u ω) (axesMeasure n)) :
    Continuous (fun v => reconstruct K d α x v ω) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (‖v‖ + 1) ^ n * |sample K d α x u ω|)
  · exact Eventually.of_forall fun y => (integrable_weight_sample hK d α x y hω).1
  · have hn : ∀ᶠ y in 𝓝 v, ‖y‖ < ‖v‖ + 1 :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hn] with y hy
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_weight_le (by positivity) (fun j => le_trans
        (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y j) hy.le) u) (abs_nonneg _)
  · exact hω.abs.const_mul _
  · filter_upwards [ae_continuousAt_weight v] with u hu
    exact hu.mul continuousAt_const

private theorem reconstruct_ae_eq {D : ℕ}
    {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ} {p A : ℝ}
    (hp : 1 ≤ p) (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (hM : ∀ α : List (Fin N), α.length ≤ D → ∀ z,
      ∫⁻ ω, ENNReal.ofReal (|K α z ω| ^ p) ∂P ≤ ENNReal.ofReal (A ^ p))
    (hI : ∀ α : List (Fin N), α.length < D → ∀ (i : Fin N) (z : Fin N → ℝ) (h : ℝ), ∀ᵐ ω ∂P,
      K α (z + h • Pi.single i 1) ω - K α z ω =
        ∫ θ in (0 : ℝ)..h, K (i :: α) (z + θ • Pi.single i 1) ω)
    {n : ℕ} (d : Fin n → Fin N) (α : List (Fin N)) (x : Fin N → ℝ) (v : Fin n → ℝ)
    (hlen : α.length + n ≤ D) :
    ∀ᵐ ω ∂P, reconstruct K d α x v ω = K α (x + shift d v) ω := by
  induction n generalizing α x with
  | zero =>
    exact Eventually.of_forall fun ω => by
      simp only [reconstruct, axesMeasure, Measure.pi_of_empty (fun _ : Fin 0 => anchorMeasure), integral_dirac,
        weight, Finset.univ_eq_empty, Finset.prod_empty, one_mul, sample, word, shift,
        Finset.sum_empty]
  | succ n ih =>
    let β (t : ℝ) := if t = 0 then α else d 0 :: α
    let x' (t : ℝ) := x + t • Pi.single (d 0) 1
    let q := x + shift (Fin.tail d) (Fin.tail v)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he : MeasurePreserving e (anchorMeasure.prod (axesMeasure n)) (axesMeasure (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => anchorMeasure) 0).symm _
    have hshift (t : ℝ) (u : Fin n → ℝ) :
        x + shift d (e (t, u)) = x' t + shift (Fin.tail d) u := by
      rw [shift, Fin.sum_univ_succ, shift, ← add_assoc]
      rfl
    have hw (t : ℝ) (u : Fin n → ℝ) :
        weight v (e (t, u)) = anchorWeight (v 0) t * weight (Fin.tail v) u := by
      rw [weight, Fin.prod_univ_succ]
      rfl
    have hs (t : ℝ) (u : Fin n → ℝ) (ω : Ω) :
        sample K d α x (e (t, u)) ω = sample K (Fin.tail d) (β t) (x' t) u ω := by
      unfold sample
      rw [hshift, word]
      rfl
    have hpoint (t : ℝ) :
        ∀ᵐ ω ∂P, reconstruct K (Fin.tail d) (β t) (x' t) (Fin.tail v) ω =
          K (β t) (q + t • Pi.single (d 0) 1) ω := by
      have hb : (β t).length + n ≤ D := by
        dsimp only [β]
        split
        · omega
        · simp only [List.length_cons]; omega
      have heq : x' t + shift (Fin.tail d) (Fin.tail v) = q + t • Pi.single (d 0) 1 := by
        unfold x' q
        abel
      rw [← heq]
      exact ih _ _ _ _ hb
    have hms : Measurable (fun s : (Fin (n + 1) → ℝ) × Ω => sample K d α x s.1 s.2) :=
      measurable_sample hK d α x
    have hmi : Integrable (fun s : (Fin (n + 1) → ℝ) × Ω => sample K d α x s.1 s.2)
        ((axesMeasure (n + 1)).prod P) :=
      integrable_of_uniform_moment (B := A) hp hms fun u => by
        change (∫⁻ ω, ENNReal.ofReal (|K (word d u α) (x + shift d u) ω| ^ p) ∂P) ≤ _
        exact hM _ ((length_word d u α).trans hlen) _
    have hmain := hmi.prod_left_ae
    have hjoint :
        ∀ᵐ ω ∂P, ∀ᵐ t ∂anchorMeasure,
          reconstruct K (Fin.tail d) (β t) (x' t) (Fin.tail v) ω =
            K (β t) (q + t • Pi.single (d 0) 1) ω := by
      apply (Measure.ae_ae_comm ?_).mp (Eventually.of_forall hpoint)
      apply measurableSet_eq_fun
      · have hm : Measurable (fun s : (ℝ × Ω) × (Fin n → ℝ) =>
            weight (Fin.tail v) s.2 * sample K d α x (e (s.1.1, s.2)) s.1.2) := by
          have he' : Measurable (fun s : ((ℝ × Ω) × (Fin n → ℝ)) =>
              (e (s.1.1, s.2), s.1.2)) :=
            (e.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
              measurable_fst.snd
          exact (measurable_weight.comp (measurable_const.prodMk measurable_snd)).mul
            (hms.comp he')
        have h := (hm.stronglyMeasurable.integral_prod_right' (ν := axesMeasure n)).measurable
        simpa only [hs, reconstruct] using h
      · have harg : Measurable (fun s : ℝ × Ω => (q + s.1 • Pi.single (d 0) 1, s.2)) :=
          (measurable_const.add (measurable_fst.smul measurable_const)).prodMk measurable_snd
        have hm : Measurable (fun s : ℝ × Ω =>
            if s.1 = 0 then K α (q + s.1 • Pi.single (d 0) 1) s.2
            else K (d 0 :: α) (q + s.1 • Pi.single (d 0) 1) s.2) :=
          ((hK α).comp harg).ite
          (measurableSet_eq_fun measurable_fst (measurable_const (a := (0 : ℝ))))
          ((hK (d 0 :: α)).comp harg)
        convert hm using 1
        funext s
        by_cases h : s.1 = 0 <;> simp [β, h]
    filter_upwards [hmain, hjoint, hI α (by omega) (d 0) q (v 0)] with ω hω hEq hInc
    have hi := integrable_weight_sample hK d α x v hω
    have hic := (he.integrable_comp_emb e.measurableEmbedding).mpr hi
    have houter := hic.integral_prod_left
    have houter' : Integrable (fun t => anchorWeight (v 0) t *
        K (β t) (q + t • Pi.single (d 0) 1) ω) anchorMeasure := by
      apply houter.congr
      filter_upwards [hEq] with t ht
      simp only [Function.comp_apply, hw, hs, mul_assoc, integral_const_mul, ← ht, reconstruct]
    calc
      reconstruct K d α x v ω =
          ∫ t, anchorWeight (v 0) t * reconstruct K (Fin.tail d) (β t) (x' t) (Fin.tail v) ω
            ∂anchorMeasure := by
        unfold reconstruct
        rw [← he.integral_comp' (fun u => weight v u * sample K d α x u ω)]
        change (∫ s, ((fun u => weight v u * sample K d α x u ω) ∘ e) s
          ∂anchorMeasure.prod (axesMeasure n)) = _
        rw [integral_prod _ hic]
        simp only [Function.comp_apply, hw, hs, mul_assoc, integral_const_mul]
      _ = ∫ t, anchorWeight (v 0) t * K (β t) (q + t • Pi.single (d 0) 1) ω ∂anchorMeasure :=
        integral_congr_ae (hEq.mono fun t ht => congrArg (anchorWeight (v 0) t * ·) ht)
      _ = K α (x + shift d v) ω := by
        rw [integral_anchorWeight _ _ houter']
        simp only [β, ite_true, eq_self, zero_smul, add_zero]
        have h₀ : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
          rw [ae_iff]
          simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (0 : ℝ)
        have hrep : (∫ t in (0 : ℝ)..v 0, K (β t) (q + t • Pi.single (d 0) 1) ω) =
            ∫ t in (0 : ℝ)..v 0, K (d 0 :: α) (q + t • Pi.single (d 0) 1) ω :=
          intervalIntegral.integral_congr_ae (h₀.mono fun t ht _ => by simp only [β, ite_eq_right ht])
        rw [hrep, ← hInc]
        rw [show x + shift d v = q + v 0 • Pi.single (d 0) 1 by
          rw [shift, Fin.sum_univ_succ]; unfold q shift; abel]
        abel

private theorem shift_id (z : Fin N → ℝ) : shift id z = z := by
  classical
  ext j
  simp [shift, Finset.sum_apply, Pi.single_apply]

/-- Construct continuous modifications with a common constant in their local supremum bounds.
The envelope for each word is the integral of the absolute value of its anchored samples. -/
public theorem reconstruct_fields {m : ℕ} {p L : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    {K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ α, Measurable (Function.uncurry (K α)))
    (hM : ∀ α : List (Fin N), α.length ≤ m + N → ∀ z,
      ∫⁻ ω, ENNReal.ofReal (|K α z ω| ^ p) ∂P ≤ ENNReal.ofReal (A ^ p))
    (hI : ∀ α : List (Fin N), α.length < m + N → ∀ (i : Fin N) (z : Fin N → ℝ) (h : ℝ), ∀ᵐ ω ∂P,
      K α (z + h • Pi.single i 1) ω - K α z ω =
        ∫ θ in (0 : ℝ)..h, K (i :: α) (z + θ • Pi.single i 1) ω) :
    ∃ (G : List (Fin N) → (Fin N → ℝ) → Ω → ℝ) (H : List (Fin N) → Ω → ℝ),
      (∀ α, Measurable (Function.uncurry (G α))) ∧ (∀ α, Measurable (H α)) ∧
      (∀ α ω, 0 ≤ H α ω) ∧
      (∀ α : List (Fin N), α.length ≤ m → ∀ z, ∀ᵐ ω ∂P, G α z ω = K α z ω) ∧
      (∀ α : List (Fin N), α.length ≤ m → ∀ᵐ ω ∂P,
        Continuous (fun z => G α z ω) ∧ ∀ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L),
          |G α z ω| ≤ H α ω) ∧
      (∀ α : List (Fin N), α.length ≤ m →
        ∫⁻ ω, ENNReal.ofReal (H α ω ^ p) ∂P ≤
          ENNReal.ofReal ((Real.exp L ^ N * (Measure.pi (fun _ : Fin N => anchorMeasure)).real univ * A) ^ p)) := by
  let C := Real.exp L ^ N
  let F (α : List (Fin N)) := sample K id α 0
  let G (α : List (Fin N)) := reconstruct K id α 0
  let H (α : List (Fin N)) (ω : Ω) := C * ∫ u, |F α u ω| ∂axesMeasure N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF (α : List (Fin N)) : Measurable (Function.uncurry (F α)) :=
    measurable_sample hK id α 0
  have hFM (α : List (Fin N)) (ha : α.length ≤ m) (u : Fin N → ℝ) :
      ∫⁻ ω, ENNReal.ofReal (|F α u ω| ^ p) ∂P ≤ ENNReal.ofReal (A ^ p) :=
    hM _ ((length_word id u α).trans (Nat.add_le_add_right ha N)) _
  refine ⟨G, H, fun α => measurable_reconstruct hK id α 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    exact measurable_const.mul ((hF α).abs.stronglyMeasurable.integral_prod_left'
      (μ := axesMeasure N)).measurable
  · intro α ω
    exact mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _)
  · intro α ha z
    simpa only [G, shift_id, zero_add] using
      reconstruct_ae_eq hp hK hM hI id α 0 z (Nat.add_le_add_right ha N)
  · intro α ha
    have hi : Integrable (Function.uncurry (F α)) ((axesMeasure N).prod P) :=
      integrable_of_uniform_moment hp (hF α) (hFM α ha)
    filter_upwards [hi.prod_left_ae] with ω hω
    refine ⟨continuous_reconstruct hK id α 0 hω, ?_⟩
    intro z hz
    change |reconstruct K id α 0 z ω| ≤ C * ∫ u, |F α u ω| ∂axesMeasure N
    rw [reconstruct, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hω.abs.const_mul C) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_weight_le hL (fun j => by rw [abs_of_nonneg (hz.1 j)]; exact hz.2 j) u) (abs_nonneg _)
  · intro α ha
    have hU := integral_abs_moment (ν := axesMeasure N) hp hA (hF α) (hFM α ha)
    have hMeas : Measurable (fun ω => ∫ u, |F α u ω| ∂axesMeasure N) :=
      (hF α).abs.stronglyMeasurable.integral_prod_left' (μ := axesMeasure N) |>.measurable
    simp only [H, Real.mul_rpow hC (integral_nonneg fun _ => abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    rw [lintegral_const_mul _ (hMeas.pow_const p).ennreal_ofReal]
    refine (show _ ≤ ENNReal.ofReal (C ^ p) *
      ENNReal.ofReal (((axesMeasure N).real univ * A) ^ p) from by gcongr; exact hU).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC _), ← Real.mul_rpow hC
      (mul_nonneg MeasureTheory.measureReal_nonneg hA), ← mul_assoc]

end KPZ.Foundations.SmoothVersion
