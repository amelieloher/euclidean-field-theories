module

public import KPZ.Proofs.Sec05.Gauss.ProductMoments
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
Pointwise bounds for the disk product and its defect in terms of the
logarithmic envelope. All bounds hold also on a subset of the pairs.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace KPZ

private theorem gauss_prod_envelope {I : Type*} [DecidableEq I] (S : Finset I)
    (H : I → ℝ) {u Z : ℝ} (hu : 0 ≤ u) (hZ : 1 ≤ Z)
    (hH : ∀ i ∈ S, 1 ≤ H i) (hB : ∀ i ∈ S, H i ≤ Z)
    (hD : ∀ i ∈ S, H i - 1 ≤ u * Z) :
    1 ≤ (∏ i ∈ S, H i) ∧ (∏ i ∈ S, H i) ≤ Z ^ S.card ∧
      (∏ i ∈ S, H i) - 1 ≤ u * (S.card : ℝ) * Z ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h₀ := hH i (Finset.mem_insert_self _ _)
    have h₁ := hB i (Finset.mem_insert_self _ _)
    have h₂ := hD i (Finset.mem_insert_self _ _)
    obtain ⟨hl, hm, hd⟩ := ih
      (fun j hj => hH j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj))
      (fun j hj => hD j (Finset.mem_insert_of_mem hj))
    let P := ∏ j ∈ S, H j
    have hP : 0 ≤ P := zero_le_one.trans hl
    have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
    have hZp : 0 ≤ Z ^ S.card := pow_nonneg hZ₀ _
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    refine ⟨(by simpa only [one_mul] using mul_le_mul h₀ hl zero_le_one (zero_le_one.trans h₀)), ?_, ?_⟩
    · exact (mul_le_mul h₁ hm hP hZ₀).trans_eq (mul_comm _ _)
    · have hA := mul_le_mul h₂ hm hP (mul_nonneg hu hZ₀)
      have hB := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hZp hZ)
        (mul_nonneg hu (Nat.cast_nonneg S.card))
      change P - 1 ≤ _ at hd
      change H i * P - 1 ≤ _
      nlinarith only [hA, hB, hd]

/-- The factor envelope is measurable, at least one, and bounds the
product and the first-order defect. -/
public theorem gauss_product_envelope {n : ℕ} (l : ℝ≥0∞) {u : ℝ}
    (hu : 0 < u) (hu₁ : u ≤ 1) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h₀ : ∀ z, 0 ≤ gaussProfileCorrection χ z)
    (c : GaussPair n → Plane) (S : Finset (GaussPair n)) :
    let Z := gaussFactorEnvelope l u χ c S
    Measurable Z ∧ ∀ x : GaussianConfigSpace n,
      let P := ∏ e ∈ S, gaussPairFactor l χ c e x
      1 ≤ Z x ∧ 1 ≤ P ∧ P ≤ Z x ^ S.card ∧ P - 1 ≤ u * (S.card : ℝ) * Z x ^ S.card := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let Z := gaussFactorEnvelope l u χ c S
  let f (z : Plane) := gaussProfileCorrection χ z / u
  let R (e : GaussPair n) (x : GaussianConfigSpace n) :=
    periodize l f (gaussPairDisplacement e.1.1 e.1.2 x - c e)
  have hf : Measurable f := ((gauss_profileCorrection_smooth hχ).continuous.div_const u).measurable
  have hR (e : GaussPair n) : Measurable (R e) := Measurable.tsum (fun β : lattice l =>
    hf.comp ((gaussPairDisplacement e.1.1 e.1.2).continuous.measurable.sub_const
      (c e) |>.sub_const (β : Plane)))
  have hR₀ (e : GaussPair n) (x : GaussianConfigSpace n) : 0 ≤ R e x :=
    tsum_nonneg fun _ => div_nonneg (h₀ _) hu.le
  refine ⟨measurable_const.add (Finset.measurable_sum S (fun e _ => hR e)), fun x => ?_⟩
  have hZ : 1 ≤ Z x := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hR₀ e x)
  have hZr (e : GaussPair n) (he : e ∈ S) : R e x ≤ ∑ j ∈ S, R j x :=
    Finset.single_le_sum (fun j _ => hR₀ j x) he
  let H (e : GaussPair n) := gaussPairFactor l χ c e x
  have hEq (e : GaussPair n) : H e = 1 + u * R e x := by
    change 1 + periodize l (gaussProfileCorrection χ) _ = 1 + u * periodize l f _
    congr 1
    unfold periodize
    simp only [f, tsum_div_const]
    field_simp [hu.ne']
  have hA (e : GaussPair n) (_ : e ∈ S) : 1 ≤ H e := by
    rw [hEq]
    exact le_add_of_nonneg_right (mul_nonneg hu.le (hR₀ _ _))
  have hB (e : GaussPair n) (he : e ∈ S) : H e ≤ Z x := by
    rw [hEq]
    exact add_le_add_right ((mul_le_of_le_one_left (hR₀ e x) hu₁).trans (hZr e he)) _
  have hD (e : GaussPair n) (he : e ∈ S) : H e - 1 ≤ u * Z x := by
    rw [hEq, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left ((hZr e he).trans (le_add_of_nonneg_left zero_le_one)) hu.le
  exact ⟨hZ, gauss_prod_envelope S H hu.le hZ hA hB hD⟩

end KPZ
