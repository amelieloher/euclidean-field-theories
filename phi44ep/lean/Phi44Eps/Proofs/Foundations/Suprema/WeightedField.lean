module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Phi44Eps.Proofs.Foundations.Suprema.Increments
import Phi44Eps.Proofs.Foundations.Suprema.Weights

/-!
# The weighted supremum of a field with sub-Gaussian increments

The target is `weightedFieldSupremum` (`paper/phi44eps.tex`, lines 6107–6117). The field on the torus is read as a periodic field `W` on `ℤ³`, centred at `x₀`. Let
`2ᴷ ≤ s < 2ᴷ⁺¹`. A site `y` is joined to the grid of spacing `2ᴷ` through the points `2ᵏ⌊y/2ᵏ⌋`, `k ≤ K`. The increment at the scale `2ᵏ = 2ᴷ⁻ʲ` is a function of
`m = ⌊y/2ᵏ⌋` and is sub-Gaussian with the constant `C A 4⁻ʲ`. One union bound over all `j` and all `m ∈ ℤ³`, with thresholds that contain the weight `log(e + |m|/2ʲ)`,
replaces the sum of the paper over the cubes of side `s`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

namespace Suprema

variable {Ω : Type}

/-- The increment at the scale `2ᴷ⁻ʲ`; for `j = 0` the field on the coarsest grid. -/
private def link (W : Site → Ω → ℝ) (K : ℕ) : ℕ → Site → Ω → ℝ
  | 0, m, ω => W (dyadicPoint K m) ω
  | j + 1, m, ω => W (dyadicPoint (K - (j + 1)) m) ω - W (dyadicPoint (K - (j + 1) + 1) fun i => m i / 2) ω

/-- The size `3 · 2⁻ʲ √(2A)` of the increment. -/
private noncomputable def linkSize (A : ℝ) (j : ℕ) : ℝ := 3 * √(2 * A) / 2 ^ j

private theorem link_subgaussian [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → Ω → ℝ} {A s : ℝ} (hA : 0 < A)
    (hs : 0 < s) {K : ℕ} (hK : 2 ^ K ≤ s) (h0 : ∀ x, HasSubgaussianMGF (W x) (2 * A).toNNReal P)
    (h1 : ∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) ((√(2 * A) / s).toNNReal ^ 2) P)
    {j : ℕ} (hj : j ≤ K) (m : Site) : HasSubgaussianMGF (link W K j m) (linkSize A j ^ 2).toNNReal P := by
  have hq : √(2 * A) ^ 2 = 2 * A := Real.sq_sqrt (by positivity)
  cases j with
  | zero =>
    refine subgaussian_mono (h0 _) (Real.toNNReal_le_toNNReal ?_)
    rw [linkSize, pow_zero, div_one, mul_pow, hq]
    linarith
  | succ j =>
    refine subgaussian_mono (dyadic_increment h1 (K - (j + 1)) m) ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg _)]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h2 : (2 : ℝ) ^ (K - (j + 1)) * 2 ^ (j + 1) ≤ s := by
      rw [← pow_add, Nat.sub_add_cancel hj]
      exact hK
    rw [linkSize, mul_div_assoc', div_le_div_iff₀ hs (by positivity)]
    nlinarith [Real.sqrt_nonneg (2 * A)]

/-- The threshold for the increment. -/
private noncomputable def threshold (A t : ℝ) (j : ℕ) (m : Site) : ℝ := linkSize A j * (√2 * (t * √(tailExponent j m)))

private theorem link_tail [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → Ω → ℝ} {A s : ℝ} (hA : 0 < A)
    (hs : 0 < s) {K : ℕ} (hK : 2 ^ K ≤ s) (h0 : ∀ x, HasSubgaussianMGF (W x) (2 * A).toNNReal P)
    (h1 : ∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) ((√(2 * A) / s).toNNReal ^ 2) P)
    {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ K) (m : Site) :
    P {ω | threshold A t j m ≤ |link W K j m ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * tailExponent j m))) := by
  have hl : 0 < linkSize A j := by unfold linkSize; positivity
  have hq : 0 ≤ tailExponent j m := zero_le_one.trans (one_le_tailExponent j m)
  refine (subgaussian_tail (link_subgaussian hA hs hK h0 h1 hj m) (u := threshold A t j m) (by unfold threshold; positivity)).trans_eq ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _), threshold, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt zero_le_two]
  congr 3
  field_simp

private theorem abs_ediv_le (y : ℤ) (k : ℕ) : ‖y / 2 ^ k‖ ≤ ‖y‖ / 2 ^ k + 1 := by
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have h1 := Int.mul_ediv_add_emod y (2 ^ k)
  have h2 := Int.emod_nonneg y hp.ne'
  have h3 := Int.emod_lt_of_pos y hp
  have hp' : (0 : ℝ) < 2 ^ k := by positivity
  have h1' : (2 : ℝ) ^ k * ((y / 2 ^ k : ℤ) : ℝ) + ((y % 2 ^ k : ℤ) : ℝ) = y := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ ((y % 2 ^ k : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((y % 2 ^ k : ℤ) : ℝ) ≤ 2 ^ k := by exact_mod_cast h3.le
  rw [Int.norm_eq_abs, Int.norm_eq_abs, div_add_one hp'.ne', le_div_iff₀ hp', ← abs_of_pos hp', ← abs_mul, abs_of_pos hp', abs_le]
  have h4 := abs_le.1 (le_refl |(y : ℝ)|)
  constructor <;> linarith

/-- The point `⌊y/2ᵏ⌋`. -/
private def rounded (y : Site) (k : ℕ) : Site := fun i => y i / 2 ^ k

private theorem norm_rounded_le (y : Site) (k : ℕ) : ‖rounded y k‖ ≤ ‖y‖ / 2 ^ k + 1 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (abs_ediv_le (y i) k).trans (by
    gcongr
    exact norm_le_pi_norm y i)

private theorem rounded_succ (y : Site) (k : ℕ) : (fun i => rounded y k i / 2) = rounded y (k + 1) := by
  funext i
  simp only [rounded]
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

/-- The partial sums of the thresholds. -/
private theorem abs_le_of_links {W : Site → Ω → ℝ} {A s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) {K : ℕ} (hK : s ≤ 2 * 2 ^ K) {ω : Ω}
    (h : ∀ j ≤ K, ∀ m, |link W K j m ω| ≤ threshold A t j m) (y : Site) (n : ℕ) (hn : n ≤ K) :
    |W (dyadicPoint (K - n) (rounded y (K - n))) ω| ≤
      3 * √(2 * A) * (√2 * (t * √(Real.log (Real.exp 1 + ‖y‖ / s)))) * (4 - (5 + n) / 2 ^ (n + 1)) := by
  set L := Real.log (Real.exp 1 + ‖y‖ / s) with hL
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_log (by positivity))
  set B := 3 * √(2 * A) * (√2 * (t * √L)) with hB
  have hB0 : 0 ≤ B := by positivity
  have key (j : ℕ) (hj : j ≤ K) : threshold A t j (rounded y (K - j)) ≤ B * ((3 + j) / 2 ^ (j + 1)) := by
    have h1 : tailExponent j (rounded y (K - j)) ≤ 2 * (1 + j) * L :=
      tailExponent_le hs (norm_nonneg y) (by rwa [Nat.sub_add_cancel hj]) (norm_rounded_le y _)
    have h2 : √(tailExponent j (rounded y (K - j))) ≤ (3 + j) / 2 * √L := by
      refine (Real.sqrt_le_sqrt h1).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      gcongr
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg ((j : ℝ) - 1)]
    calc
      _ ≤ linkSize A j * (√2 * (t * ((3 + j) / 2 * √L))) := by
        unfold threshold linkSize
        gcongr
      _ = _ := by
        rw [linkSize, hB, pow_succ]
        field_simp
  induction n with
  | zero =>
    have h1 := (h 0 (Nat.zero_le _) (rounded y (K - 0))).trans (key 0 (Nat.zero_le _))
    refine h1.trans_eq ?_
    norm_num
  | succ n ih =>
    have h1 := (h (n + 1) hn (rounded y (K - (n + 1)))).trans (key (n + 1) hn)
    have h2 := ih (by omega)
    rw [link, rounded_succ, show K - (n + 1) + 1 = K - n by omega] at h1
    have h3 := abs_sub_abs_le_abs_sub (W (dyadicPoint (K - (n + 1)) (rounded y (K - (n + 1)))) ω) (W (dyadicPoint (K - n) (rounded y (K - n))) ω)
    have h4 : B * (4 - (5 + n) / 2 ^ (n + 1)) + B * ((3 + ((n + 1 : ℕ) : ℝ)) / 2 ^ (n + 1 + 1)) =
        B * (4 - (5 + ((n + 1 : ℕ) : ℝ)) / 2 ^ (n + 1 + 1)) := by
      rw [← mul_add]
      congr 1
      push_cast
      rw [pow_succ _ (n + 1)]
      field_simp
      ring
    linarith only [h1, h2, h3, h4]

/-- The bound for a field on `ℤ³`. -/
private theorem site_field_tail : ∃ S : ℝ, 0 ≤ S ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Site → Ω → ℝ) (A s : ℝ), 0 < A → 1 ≤ s → (∀ x, HasSubgaussianMGF (W x) (2 * A).toNNReal P) →
    (∀ x i, HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) ((√(2 * A) / s).toNNReal ^ 2) P) →
    ∀ t : ℝ, 0 ≤ t → 24 ≤ t ^ 2 →
      P {ω | ∃ y : Site, 24 * t * √A * √(Real.log (Real.exp 1 + ‖y‖ / s)) < |W y ω|} ≤ ENNReal.ofReal (S * Real.exp (-(t ^ 2 / 2))) := by
  obtain ⟨S, hS, hsum⟩ := exists_tail_sum
  refine ⟨S, hS, ?_⟩
  intro Ω _ P _ W A s hA hs h0 h1 t ht ht2
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near hs one_lt_two
  have hs0 : 0 < s := by linarith
  have hsub : {ω | ∃ y : Site, 24 * t * √A * √(Real.log (Real.exp 1 + ‖y‖ / s)) < |W y ω|} ⊆
      ⋃ p : ℕ × Site, {ω | p.1 ≤ K ∧ threshold A t p.1 p.2 ≤ |link W K p.1 p.2 ω|} := by
    rintro ω ⟨y, hy⟩
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have h2 := abs_le_of_links hs0 ht (by rw [pow_succ] at hK2; linarith) (fun j hj m => (hcon (j, m) hj).le) y K le_rfl
    have e : dyadicPoint (K - K) (rounded y (K - K)) = y := by
      funext i
      simp [dyadicPoint, rounded]
    rw [e] at h2
    refine absurd hy (not_lt.2 (h2.trans ?_))
    have h3 : √(2 * A) * √2 = 2 * √A := by
      rw [Real.sqrt_mul zero_le_two, mul_right_comm, Real.mul_self_sqrt zero_le_two]
    calc
      _ ≤ 3 * √(2 * A) * (√2 * (t * √(Real.log (Real.exp 1 + ‖y‖ / s)))) * 4 := by
        gcongr
        exact sub_le_self _ (by positivity)
      _ = 12 * (√(2 * A) * √2) * (t * √(Real.log (Real.exp 1 + ‖y‖ / s))) := by ring
      _ = _ := by rw [h3]; ring
  obtain ⟨hs1, hs2⟩ := hsum t ht2
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ ∑' p : ℕ × Site, P {ω | p.1 ≤ K ∧ threshold A t p.1 p.2 ≤ |link W K p.1 p.2 ω|} := measure_iUnion_le _
    _ ≤ ∑' p : ℕ × Site, ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * tailExponent p.1 p.2))) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      by_cases hp : p.1 ≤ K
      · exact (measure_mono fun ω hω => hω.2).trans (link_tail hA hs0 hK1 h0 h1 ht hp p.2)
      · simp [hp]
    _ = ENNReal.ofReal (∑' p : ℕ × Site, 2 * Real.exp (-(t ^ 2 * tailExponent p.1 p.2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hs1).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hs2

private theorem torusProj_torusRep {N : ℕ} (x : TorusSite N) : torusProj N (torusRep x) = x := by
  funext i
  simp [torusProj, torusRep]

private theorem norm_le_siteNorm (y : Site) : ‖y‖ ≤ siteNorm y := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h := PiLp.norm_apply_le (siteToSpace y) i
  simpa [siteToSpace, siteNorm, Int.norm_eq_abs] using h

end Suprema

open Suprema in
/-- **The supremum of a field with sub-Gaussian increments.** -/
public theorem weightedFieldSupremum : WeightedFieldSupremum.Stmt := by
  obtain ⟨S, hS, h⟩ := site_field_tail
  refine ⟨max 120 S, 1 / 1152, lt_max_of_lt_left (by norm_num), by norm_num, ?_⟩
  intro N _ s A hs hA Ω _ P _ w hw h0 h1 x₀ t ht
  have ht120 : 120 ≤ t := (le_max_left _ _).trans ht
  have hs0 : 0 < s := by linarith
  let W : Site → Ω → ℝ := fun y ω => w ω (x₀ + torusProj N y)
  have h0' (x : Site) : HasSubgaussianMGF (W x) (2 * A).toNNReal P :=
    ⟨fun a => (h0 a _).1, fun a => (h0 a _).2.trans_eq (by
      rw [Real.coe_toNNReal _ (by positivity)]
      congr 1
      ring)⟩
  have h1' (x : Site) (i : Fin 3) : HasSubgaussianMGF (fun ω => W x ω - W (x + Pi.single i 1) ω) ((√(2 * A) / s).toNNReal ^ 2) P := by
    have e : x₀ + torusProj N (x + Pi.single i 1) = x₀ + torusProj N x + Pi.single i 1 := by
      rw [add_assoc]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl | hk
      · simp [torusProj]
      · simp [torusProj, hk]
    simp only [W, e]
    refine ⟨fun a => (h1 a _ i).1, fun a => (h1 a _ i).2.trans_eq ?_⟩
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have h2 := h Ω P W A s hA hs h0' h1' (t / 24) (by positivity) (by nlinarith)
  have hsub : {ω | t * √A < ⨆ z : TorusSite N, |w ω z| / √(Real.log (Real.exp 1 + torusNorm (z - x₀) / s))} ⊆
      {ω | ∃ y : Site, 24 * (t / 24) * √A * √(Real.log (Real.exp 1 + ‖y‖ / s)) < |W y ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hω
    refine ⟨torusRep (z - x₀), ?_⟩
    have hn : 0 ≤ torusNorm (z - x₀) := norm_nonneg _
    have hL : 1 ≤ Real.log (Real.exp 1 + torusNorm (z - x₀) / s) := one_le_log (by positivity)
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by linarith))] at hz
    simp only [W, torusProj_torusRep, add_sub_cancel]
    refine lt_of_le_of_lt ?_ hz
    rw [mul_div_cancel₀ t (by norm_num : (24 : ℝ) ≠ 0)]
    gcongr
    exact norm_le_siteNorm _
  calc
    _ ≤ (ENNReal.ofReal (S * Real.exp (-((t / 24) ^ 2 / 2)))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans h2)
    _ = S * Real.exp (-(1 / 1152) * t ^ 2) := by
      rw [ENNReal.toReal_ofReal (by positivity)]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

end Phi44Eps.Proofs
