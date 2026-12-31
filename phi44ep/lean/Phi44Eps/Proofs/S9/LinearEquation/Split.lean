module

public import Phi44Eps.Proofs.S9.LinearEquation.Contract
import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.Data.Fintype.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two forms joined at a point

Paper `paper/phi44eps.tex`, lines 3270–3274. The forcing joins the centres `b_I` and `b_{I^c}` at a further point `x`. If `A` and `G` are invariant functions of `|I|+1` and `|I^c|+1` centres and
`joined I A G b = ∫ A(b_I,x) G(b_{I^c},x) dx`, then `mass (joined I A G) ≤ mass A · mass G`, because `1 + diam b ≤ (1 + diam(b_I,x)) (1 + diam(b_{I^c},x))`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

variable {l : ℕ}

/-- The subfamily with the indices in `I`, in their order. -/
@[expose] def on {α : Type*} (I : Finset (Fin l)) (b : Fin l → α) : Fin I.card → α := fun j => b (I.orderEmbOfFin rfl j)

/-- `(b, x)` as one configuration. -/
@[expose] def join {n : ℕ} (b : Fin n → Space) (x : Space) : Fin (n + 1) → Space := Fin.snoc (α := fun _ => Space) b x

theorem join_last {n : ℕ} (b : Fin n → Space) (x : Space) : join b x (Fin.last n) = x := by rw [join, Fin.snoc_last]

theorem join_castSucc {n : ℕ} (b : Fin n → Space) (x : Space) (j : Fin n) : join b x j.castSucc = b j := by rw [join, Fin.snoc_castSucc]

theorem join_add {n : ℕ} (b : Fin n → Space) (x y : Space) : (fun i => join b x i + y) = join (fun i => b i + y) (x + y) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [join_last, join_last]
  · rw [join_castSucc, join_castSucc]

theorem measurable_join {n : ℕ} : Measurable fun p : (Fin n → Space) × Space => join p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [join_last] using measurable_snd
  · simp only [join_castSucc]
    fun_prop

private theorem measurable_on (I : Finset (Fin l)) : Measurable (on I : (Fin l → Space) → _) := measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-! ### Products and integrals -/

theorem prod_on {M : Type*} [CommMonoid M] (I : Finset (Fin l)) (f : Fin l → M) : ∏ i, f i = (∏ j, on I f j) * ∏ j, on Iᶜ f j := by
  rw [← Equiv.prod_comp (finSumEquivOfFinset (s := I) rfl rfl) f, Fintype.prod_sum_type]
  simp only [finSumEquivOfFinset_inl, finSumEquivOfFinset_inr, on]

theorem lintegral_on (I : Finset (Fin l)) {F : (Fin I.card → Space) × (Fin Iᶜ.card → Space) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ b : Fin l → Space, F (on I b, on Iᶜ b) = ∫⁻ x, ∫⁻ y, F (x, y) := by
  let e := finSumEquivOfFinset (s := I) rfl rfl
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin l => Space) e).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin I.card ⊕ Fin Iᶜ.card => Space)
  have h3 := (h2.comp h1).lintegral_comp hF
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable] at h3
  rw [← h3]
  refine lintegral_congr fun b => ?_
  congr 1

theorem lintegral_join {n : ℕ} {F : (Fin (n + 1) → Space) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ c, F c = ∫⁻ b : Fin n → Space, ∫⁻ x, F (join b x) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Space) (Fin.last n)).symm
  have h1 (p : Space × (Fin n → Space)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space) (Fin.last n)).symm p = join p.2 p.1 := Fin.insertNth_last' p.1 p.2
  have hm : Measurable fun p : Space × (Fin n → Space) => F (join p.2 p.1) := hF.comp (measurable_join.comp measurable_swap)
  rw [← h.lintegral_comp hF, Measure.volume_eq_prod]
  simp only [h1]
  rw [lintegral_prod_symm _ hm.aemeasurable]

private theorem measurable_tail_apply {m : ℕ} (i : Fin m) : Measurable fun c : Fin m → Space => tail 1 (c i) := (measurable_tail 1).comp (by fun_prop)

/-- The integral with the last point at the origin. -/
private theorem lintegral_join_zero {n : ℕ} {A : (Fin (n + 1) → Space) → ℝ≥0∞} (hA : Measurable A) (hi : Invariant A) : ∫⁻ b : Fin n → Space, A (join b 0) = ∫⁻ c, A c ∂pinnedVolume (n + 1) := by
  have h1 := lintegral_pin (Fin.last n) (measurable_tail 1) hA hi
  have hm : Measurable fun c : Fin (n + 1) → Space => tail 1 (c (Fin.last n)) * A c := (measurable_tail_apply _).mul hA
  have hm2 : Measurable fun p : (Fin n → Space) × Space => tail 1 (join p.1 p.2 (Fin.last n)) * A (join p.1 p.2) := hm.comp measurable_join
  rw [lintegral_join hm, lintegral_lintegral_swap hm2.aemeasurable] at h1
  have h2 (x : Space) : ∫⁻ b : Fin n → Space, tail 1 (join b x (Fin.last n)) * A (join b x) = tail 1 x * ∫⁻ b : Fin n → Space, A (join b 0) := by
    simp only [join_last]
    rw [lintegral_const_mul' _ _ (tail_ne_top 1 x), ← lintegral_add_right_eq_self (fun b : Fin n → Space => A (join b x)) fun _ => x]
    congr 1
    refine lintegral_congr fun b => ?_
    have h3 := join_add b 0 x
    rw [zero_add] at h3
    rw [← hi (join b 0) x, h3]
    rfl
  simp only [h2] at h1
  rw [lintegral_mul_const _ (measurable_tail 1), lintegral_tail one_pos] at h1
  have h4 : (0 : ℝ) < (1 ^ 3)⁻¹ * tailInt := by
    have := tailInt_pos
    positivity
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 h4).ne' ENNReal.ofReal_ne_top).1 h1

/-! ### The joined function -/

/-- `∫ A(b_I,x) G(b_{I^c},x) dx`. -/
@[expose] noncomputable def joined (I : Finset (Fin l)) (A : (Fin (I.card + 1) → Space) → ℝ≥0∞) (G : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞) (b : Fin l → Space) : ℝ≥0∞ := ∫⁻ x, A (join (on I b) x) * G (join (on Iᶜ b) x)

variable {I : Finset (Fin l)} {A : (Fin (I.card + 1) → Space) → ℝ≥0∞} {G : (Fin (Iᶜ.card + 1) → Space) → ℝ≥0∞}

private theorem measurable_integrand (hA : Measurable A) (hG : Measurable G) : Measurable fun p : (Fin l → Space) × Space => A (join (on I p.1) p.2) * G (join (on Iᶜ p.1) p.2) :=
  (hA.comp (measurable_join.comp (((measurable_on I).comp measurable_fst).prodMk measurable_snd))).mul (hG.comp (measurable_join.comp (((measurable_on Iᶜ).comp measurable_fst).prodMk measurable_snd)))

theorem measurable_joined (hA : Measurable A) (hG : Measurable G) : Measurable (joined I A G) := (measurable_integrand hA hG).lintegral_prod_right'

theorem joined_shift (hA : Invariant A) (hG : Invariant G) : Invariant (joined I A G) := by
  intro b y
  rw [joined, ← lintegral_add_right_eq_self _ y]
  refine lintegral_congr fun x => ?_
  have h (J : Finset (Fin l)) : join (on J fun i => b i + y) (x + y) = fun i => join (on J b) x i + y := (join_add (on J b) x y).symm
  rw [h, h, hA, hG]

private theorem lintegral_joined (hl : 1 ≤ l) (hA : Measurable A) (hG : Measurable G) (hiA : Invariant A) (hiG : Invariant G) :
    ∫⁻ b, joined I A G b ∂pinnedVolume l = (∫⁻ c, A c ∂pinnedVolume (I.card + 1)) * ∫⁻ c, G c ∂pinnedVolume (Iᶜ.card + 1) := by
  let Φ : (Fin (l + 1) → Space) → ℝ≥0∞ := fun c => A (join (on I fun i => c i.castSucc) (c (Fin.last l))) * G (join (on Iᶜ fun i => c i.castSucc) (c (Fin.last l)))
  have hpair : Measurable fun c : Fin (l + 1) → Space => (((fun i : Fin l => c i.castSucc), c (Fin.last l)) : (Fin l → Space) × Space) := by fun_prop
  have hΦ : Measurable Φ := (measurable_integrand hA hG).comp hpair
  have hj (b : Fin l → Space) (x : Space) : Φ (join b x) = A (join (on I b) x) * G (join (on Iᶜ b) x) := by
    simp only [Φ, join_last, join_castSucc]
  have hiΦ : Invariant Φ := fun c y => by
    have h (J : Finset (Fin l)) : join (on J fun i => c i.castSucc + y) (c (Fin.last l) + y) = fun i => join (on J fun i => c i.castSucc) (c (Fin.last l)) i + y := (join_add (on J fun i => c i.castSucc) _ y).symm
    simp only [Φ]
    rw [h, h, hiA, hiG]
  let j : Fin l := ⟨0, hl⟩
  have h1 := lintegral_pin j.castSucc (measurable_tail 1) hΦ hiΦ
  have h2 := lintegral_pin j (measurable_tail 1) (measurable_joined hA hG) (joined_shift hiA hiG)
  rw [lintegral_join (F := fun c => tail 1 (c j.castSucc) * Φ c) ((measurable_tail_apply _).mul hΦ)] at h1
  simp only [join_castSucc, hj] at h1
  have h3 (b : Fin l → Space) : ∫⁻ x, tail 1 (b j) * (A (join (on I b) x) * G (join (on Iᶜ b) x)) = tail 1 (b j) * joined I A G b := by rw [lintegral_const_mul' _ _ (tail_ne_top _ _), joined]
  replace h1 := (lintegral_congr h3).symm.trans h1
  rw [h2, lintegral_tail one_pos] at h1
  have h4 : (0 : ℝ) < (1 ^ 3)⁻¹ * tailInt := by
    have := tailInt_pos
    positivity
  rw [(ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 h4).ne' ENNReal.ofReal_ne_top).1 h1, ← lintegral_join_zero hΦ hiΦ]
  simp only [hj]
  have hmA : Measurable fun x : Fin I.card → Space => A (join x 0) := hA.comp (measurable_join.comp (measurable_id.prodMk measurable_const))
  have hmG : Measurable fun x : Fin Iᶜ.card → Space => G (join x 0) := hG.comp (measurable_join.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_on I (F := fun p => A (join p.1 0) * G (join p.2 0)) ((hmA.comp measurable_fst).mul (hmG.comp measurable_snd))]
  simp only [lintegral_const_mul _ hmG]
  rw [lintegral_mul_const _ hmA, lintegral_join_zero hA hiA, lintegral_join_zero hG hiG]

theorem dist_join_le {n : ℕ} (b : Fin n → Space) (x : Space) (j : Fin n) : ‖b j - x‖ ≤ configDiam (join b x) := by
  have h := dist_le_configDiam (join b x) j.castSucc (Fin.last n)
  rwa [join_castSucc, join_last] at h

/-- `diam b ≤ diam (b_I,x) + diam (b_{I^c},x)`. -/
private theorem configDiam_on_le (I : Finset (Fin l)) (b : Fin l → Space) (x : Space) : configDiam b ≤ configDiam (join (on I b) x) + configDiam (join (on Iᶜ b) x) := by
  have h0 (J : Finset (Fin l)) := configDiam_nonneg (join (on J b) x)
  have h1 (J : Finset (Fin l)) (i : Fin l) (hi : i ∈ J) : ‖b i - x‖ ≤ configDiam (join (on J b) x) := by
    obtain ⟨j, rfl⟩ : ∃ j, J.orderEmbOfFin rfl j = i := by
      have : i ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    exact dist_join_le (on J b) x j
  have h2 (J : Finset (Fin l)) (i i' : Fin l) (hi : i ∈ J) (hi' : i' ∈ J) : ‖b i - b i'‖ ≤ configDiam (join (on J b) x) := by
    obtain ⟨j, rfl⟩ : ∃ j, J.orderEmbOfFin rfl j = i := by
      have : i ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    obtain ⟨j', rfl⟩ : ∃ j, J.orderEmbOfFin rfl j = i' := by
      have : i' ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi'
      exact this
    have h := dist_le_configDiam (join (on J b) x) j.castSucc j'.castSucc
    rwa [join_castSucc, join_castSucc] at h
  refine configDiam_le (add_nonneg (h0 I) (h0 Iᶜ)) fun i i' => ?_
  have h3 : ‖b i - b i'‖ ≤ ‖b i - x‖ + ‖b i' - x‖ := (norm_sub_le_norm_sub_add_norm_sub _ x _).trans_eq (by rw [norm_sub_rev x])
  by_cases hi : i ∈ I <;> by_cases hi' : i' ∈ I
  · exact (h2 I i i' hi hi').trans (le_add_of_nonneg_right (h0 Iᶜ))
  · exact h3.trans (add_le_add (h1 I i hi) (h1 Iᶜ i' (mem_compl.2 hi')))
  · rw [add_comm (configDiam _)]
    exact h3.trans (add_le_add (h1 Iᶜ i (mem_compl.2 hi)) (h1 I i' hi'))
  · exact (h2 Iᶜ i i' (mem_compl.2 hi) (mem_compl.2 hi')).trans (le_add_of_nonneg_left (h0 I))

theorem mass_joined_le (hl : 1 ≤ l) (hA : Measurable A) (hG : Measurable G) (hiA : Invariant A) (hiG : Invariant G) : mass (joined I A G) ≤ mass A * mass G := by
  have h := lintegral_joined (I := I) hl (measurable_weight.mul hA) (measurable_weight.mul hG) (weight_invariant.mul hiA) (weight_invariant.mul hiG)
  rw [mass, mass, mass]
  refine le_trans (lintegral_mono fun b => ?_) h.le
  have hw : weight b ≠ ⊤ := by rw [weight_eq]; exact ENNReal.ofReal_ne_top
  rw [joined, joined, ← lintegral_const_mul' _ _ hw]
  refine lintegral_mono fun x => ?_
  have h1 : weight b ≤ weight (join (on I b) x) * weight (join (on Iᶜ b) x) := by
    have h2 := configDiam_on_le I b x
    have h3 := configDiam_nonneg (join (on I b) x)
    have h4 := configDiam_nonneg (join (on Iᶜ b) x)
    rw [weight_eq (join (on I b) x), weight_eq (join (on Iᶜ b) x)]
    exact weight_le (by linarith) (by nlinarith [mul_nonneg h3 h4])
  calc _ ≤ weight (join (on I b) x) * weight (join (on Iᶜ b) x) * (A (join (on I b) x) * G (join (on Iᶜ b) x)) := mul_le_mul_left h1 _
    _ = _ := by simp only [Pi.mul_apply]; ring

end Phi44Eps.Proofs.LinearEq
