module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Polynomial

/-!
# One word of a trace, for `TiltSeparatedTrace` (P2:L5402–5411)

The coefficient of the trace at one word is the moment of `‖X_a‖²` times the other factors.
In the variables `U = X / c` it is `c ^ m` times a moment of the form removed by the separated
trace estimate, and what remains are moments of degree below `m`.
-/

public section

open MeasureTheory MvPolynomial

namespace SigmaModel.TiltSeparatedTrace

variable {A : Type*} [DecidableEq A] {n k : ℕ}

/-- The exponents which the word `c` puts on the vector with label `b`. -/
@[expose] noncomputable def wordExponent (c : Fin k → A × Fin n) (b : A) : Fin n →₀ ℕ :=
  ∑ i ∈ Finset.univ.filter fun i => (c i).1 = b, Finsupp.single (c i).2 1

theorem monomialValue_wordExponent (c : Fin k → A × Fin n) (b : A) (v : Amb n) :
    Cal.monomialValue (wordExponent c b) v =
      ∏ i ∈ Finset.univ.filter (fun i => (c i).1 = b), v (c i).2 := by
  unfold Cal.monomialValue wordExponent
  simp only [Finsupp.finsetSum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (c i).2]
  · simp
  · intro h _ hh
    rw [Finsupp.single_eq_of_ne hh, pow_zero]
  · simp

theorem monomialDegree_wordExponent (c : Fin k → A × Fin n) (b : A) :
    Cal.monomialDegree (wordExponent c b) =
      (Finset.univ.filter fun i => (c i).1 = b).card := by
  unfold Cal.monomialDegree wordExponent
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (c i).2]
  · simp
  · intro h _ hh
    rw [Finsupp.single_eq_of_ne hh]
  · simp

theorem sum_monomialDegree_wordExponent [Fintype A] (c : Fin k → A × Fin n) :
    ∑ b, Cal.monomialDegree (wordExponent c b) = k := by
  simp only [monomialDegree_wordExponent]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- The other factors of a word, collected by their labels. -/
theorem prod_monomialValue_erase [Fintype A] (c : Fin k → A × Fin n) (a : A)
    (v : A → Amb n) :
    ∏ b ∈ Finset.univ.erase a, Cal.monomialValue (wordExponent c b) (v b) =
      ∏ i ∈ Finset.univ.filter (fun i => (c i).1 ≠ a), v (c i).1 (c i).2 := by
  have h : ∀ i ∈ Finset.univ.filter (fun i => (c i).1 ≠ a),
      (c i).1 ∈ Finset.univ.erase a := fun i hi =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩
  rw [← Finset.prod_fiberwise_of_maps_to h]
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [monomialValue_wordExponent, Finset.filter_filter]
  refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun i hi => ?_
  · exact ⟨fun hi => ⟨hi ▸ (Finset.mem_erase.mp hb).1, hi⟩, fun hi => hi.2⟩
  · rw [(Finset.mem_filter.mp hi).2.2]

/-- A monomial at the label `a` of lower degree, times the other factors of the word, is again a
word, and it is shorter than the original one plus two. -/
theorem exists_word (c : Fin k → A × Fin n) (a : A) (d : Fin n →₀ ℕ)
    (hd : Cal.monomialDegree d ≤ Cal.monomialDegree (wordExponent c a)) :
    ∃ l ≤ k, ∃ w : Fin l → A × Fin n, ∀ v : A → Amb n,
      Cal.monomialValue d (v a) *
          ∏ i ∈ Finset.univ.filter (fun i => (c i).1 ≠ a), v (c i).1 (c i).2 =
        ∏ j, v (w j).1 (w j).2 := by
  let ι := (Σ h : Fin n, Fin (d h)) ⊕ {i : Fin k // (c i).1 ≠ a}
  let w₀ : ι → A × Fin n := Sum.elim (fun p => (a, p.1)) fun i => c i.1
  refine ⟨Fintype.card ι, ?_, w₀ ∘ (Fintype.equivFin ι).symm, fun v => ?_⟩
  · have h1 : Fintype.card (Σ h : Fin n, Fin (d h)) = Cal.monomialDegree d := by
      simp [Cal.monomialDegree]
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i => (c i).1 = a)
    rw [Finset.card_univ, Fintype.card_fin, ← monomialDegree_wordExponent] at h2
    have h3 : Fintype.card {i : Fin k // (c i).1 ≠ a} =
        (Finset.univ.filter fun i => ¬(c i).1 = a).card := Fintype.card_subtype _
    rw [Fintype.card_sum, h1, h3]
    omega
  · simp only [Function.comp_apply]
    rw [(Fintype.equivFin ι).symm.prod_comp fun x => v (w₀ x).1 (w₀ x).2]
    rw [Fintype.prod_sum_type, Fintype.prod_sigma]
    congr 1
    · exact Finset.prod_congr rfl fun h _ => by simp [w₀]
    · exact Finset.prod_subtype _ (by simp) fun i => v (c i).1 (c i).2

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {P T : Measure Ω} [IsFiniteMeasure P]
  [IsFiniteMeasure T]

omit [DecidableEq A] in
/-- Products of coordinates of bounded measurable vectors are integrable. -/
theorem integrable_word (μ : Measure Ω) [IsFiniteMeasure μ] {U : Ω → A → Amb n}
    (hU : ∀ b h, Measurable fun z => U z b h) {K : ℝ} (hK : ∀ z b, ‖U z b‖ ≤ K)
    (w : Fin k → A × Fin n) :
    Integrable (fun z => ∏ j, U z (w j).1 (w j).2) μ := by
  have hmeas : Measurable fun z => ∏ j, U z (w j).1 (w j).2 :=
    Finset.measurable_prod Finset.univ fun j _ => hU (w j).1 (w j).2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ _j : Fin k, K)
    (ae_of_all _ fun z => ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
    (PiLp.norm_apply_le _ _).trans (hK _ _)

/-- The moment at one word of the trace is at most `c ^ m` times the sum of the error of the
trace estimate and the lower moment discrepancies. -/
theorem abs_gap_trace_word_le [Fintype A] {m : ℕ} (hm : 2 ≤ m)
    {U : Ω → A → Amb n} (hU : ∀ b h, Measurable fun z => U z b h) {K : ℝ}
    (hK : ∀ z b, ‖U z b‖ ≤ K)
    {f : Ω → EuclideanSpace ℝ (A × Fin n)} {s : ℝ} (hs : 1 ≤ s)
    (hf : ∀ z b h, f z (b, h) = s * U z b h) {G : ℝ}
    (hG : ∀ l < m, ∀ w : Fin l → A × Fin n, |gap P T fun z => ∏ j, f z (w j)| ≤ G)
    (a : A) (c : Fin (m - 2) → A × Fin n) (Q : MvPolynomial (Fin n) ℝ)
    (hQ : Q.totalDegree ≤ Cal.monomialDegree (wordExponent c a)) {Ct ε : ℝ}
    (hCt : rotorCoeffNorm Q ≤ Ct) (F : Ω → ℝ)
    (hF : F = fun z => (‖U z a‖ ^ 2 * Cal.monomialValue (wordExponent c a) (U z a) -
        eval (fun h => U z a h) Q) *
      ∏ b ∈ Finset.univ.erase a, Cal.monomialValue (wordExponent c b) (U z b))
    (hFP : Integrable F P ∧ |∫ z, F z ∂P| ≤ ε)
    (hFT : Integrable F T ∧ |∫ z, F z ∂T| ≤ ε) :
    |gap P T fun z => (∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)| ≤
      s ^ m * (2 * ε + Ct * G) := by
  set R : Ω → ℝ := fun z =>
    ∏ i ∈ Finset.univ.filter (fun i => (c i).1 ≠ a), U z (c i).1 (c i).2 with hR
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (by omega) Fin.elim0)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  -- the lower terms
  have hlow : ∀ d ∈ Q.support, Integrable (fun z => Cal.monomialValue d (U z a) * R z) P ∧
      Integrable (fun z => Cal.monomialValue d (U z a) * R z) T ∧
      |gap P T fun z => Cal.monomialValue d (U z a) * R z| ≤ G := by
    intro d hd
    have hdeg : Cal.monomialDegree d ≤ Cal.monomialDegree (wordExponent c a) := by
      refine le_trans ?_ ((le_totalDegree hd).trans hQ)
      rw [Cal.monomialDegree, Finsupp.sum_fintype _ _ fun _ => rfl]
    obtain ⟨l, hl, w, hw⟩ := exists_word c a d hdeg
    have he : (fun z => Cal.monomialValue d (U z a) * R z) =
        fun z => ∏ j, U z (w j).1 (w j).2 := funext fun z => hw (U z)
    rw [he]
    refine ⟨integrable_word P hU hK w, integrable_word T hU hK w, ?_⟩
    have h := hG l (by omega) w
    have hprod : (fun z => ∏ j, f z (w j)) =
        fun z => s ^ l * ∏ j, U z (w j).1 (w j).2 := by
      funext z
      rw [Finset.prod_congr rfl fun j _ => hf z (w j).1 (w j).2, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, gap_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hs)).trans h
  -- the moment in the variables `U`
  have hword : (fun z => (∑ h, f z (a, h) ^ 2) * ∏ i, f z (c i)) =
      fun z => s ^ m * (F z + ∑ d ∈ Q.support, Q.coeff d *
        (Cal.monomialValue d (U z a) * R z)) := by
    funext z
    have h1 : ∑ h, f z (a, h) ^ 2 = s ^ 2 * ‖U z a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by
        rw [hf, Real.norm_eq_abs, sq_abs, mul_pow]
    have h2 : ∏ i, f z (c i) = s ^ (m - 2) *
        (Cal.monomialValue (wordExponent c a) (U z a) * R z) := by
      have h : Cal.monomialValue (wordExponent c a) (U z a) =
          ∏ i ∈ Finset.univ.filter (fun i => (c i).1 = a), U z (c i).1 (c i).2 := by
        rw [monomialValue_wordExponent]
        exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl fun i _ => hf z (c i).1 (c i).2, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, h]
      simp only [hR]
      rw [Finset.prod_filter_mul_prod_filter_not]
    have h3 : eval (fun h => U z a h) Q =
        ∑ d ∈ Q.support, Q.coeff d * Cal.monomialValue d (U z a) := eval_eq' _ _
    have h4 : ∑ d ∈ Q.support, Q.coeff d * (Cal.monomialValue d (U z a) * R z) =
        eval (fun h => U z a h) Q * R z := by
      rw [h3, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by ring
    have h5 : s ^ m = s ^ 2 * s ^ (m - 2) := by rw [← pow_add]; congr 1; omega
    rw [h1, h2, h4, h5]
    simp only [hF, prod_monomialValue_erase c a (U z), hR]
    ring
  have hsumP : Integrable (fun z => ∑ d ∈ Q.support, Q.coeff d *
      (Cal.monomialValue d (U z a) * R z)) P :=
    integrable_finsetSum _ fun d hd => (hlow d hd).1.const_mul _
  have hsumT : Integrable (fun z => ∑ d ∈ Q.support, Q.coeff d *
      (Cal.monomialValue d (U z a) * R z)) T :=
    integrable_finsetSum _ fun d hd => (hlow d hd).2.1.const_mul _
  have hadd : gap P T (fun z => F z + ∑ d ∈ Q.support, Q.coeff d *
        (Cal.monomialValue d (U z a) * R z)) =
      gap P T F + ∑ d ∈ Q.support, Q.coeff d *
        gap P T fun z => Cal.monomialValue d (U z a) * R z := by
    rw [← gap_sum _ _ _ (fun d hd => (hlow d hd).1) fun d hd => (hlow d hd).2.1]
    unfold gap
    rw [integral_add hFT.1 hsumT, integral_add hFP.1 hsumP]
    ring
  rw [hword, gap_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _), hadd]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (pow_nonneg hs0 _)
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hFT.2 hFP.2)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Q.support, |Q.coeff d * gap P T fun z => Cal.monomialValue d (U z a) * R z|
        ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * G := Finset.sum_le_sum fun d hd => by
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hlow d hd).2.2 (abs_nonneg _)
      _ = rotorCoeffNorm Q * G := by rw [← Finset.sum_mul]; rfl
      _ ≤ Ct * G := mul_le_mul_of_nonneg_right hCt hG0

end Moment

end SigmaModel.TiltSeparatedTrace
