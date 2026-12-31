module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S1011.Chains.Envelope

/-! Summing the connected-block products with one growth envelope left over
(paper lines 3519 and 3523). -/

open Finset MeasureTheory Real

namespace Phi44.Proofs

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [MeasurableSpace Ω]

/-- A block product with at most four factors has a coarse star envelope.
The localization factors may depend on the differentiated coarse site. -/
public theorem chains_partition_product_envelope {m : ℕ}
    (part : Finpartition (univ : Finset (Fin m))) (hpart₀ : part.parts.Nonempty) (hpart₄ : part.parts.card ≤ 4)
    {μ : (X → ℝ) → Measure Ω} (G : Y → Fin m → Ω → ℝ)
    {C M L : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i)
    (q : part.parts → X → ℝ) (hq : ∀ P u, 0 ≤ q P u) (hqM : ∀ P, ∑ u, q P u ≤ M)
    (w : part.parts → Y → ℝ) (hw : ∀ P y, 0 ≤ w P y)
    (hwL : ∑ y, ∏ P, w P y ≤ L)
    (hBlock : ∀ (P : part.parts) (y : Y) (p : X → ℝ),
      |jointCumulant (μ p) (fun i : P.val => G y i)| ≤
        C * (∏ i ∈ P.val, s i) * w P y * ∑ u, q P u * exp |p u|) :
    ∃ g : Y → X → ℝ, (∀ y u, 0 ≤ g y u) ∧
      (∑ y, ∑ u, g y u) ≤ C ^ 4 * (4 * M ^ 4) * L ∧
      ∀ y p, |∏ P ∈ part.parts, jointCumulant (μ p) (fun i : P => G y i)| ≤
        (∏ i, s i) * ∑ u, g y u * exp (4 * |p u|) := by
  classical
  have : Nonempty (part.parts : Type) := hpart₀.to_subtype
  have hcard : Fintype.card (part.parts : Type) ≤ 4 := by simpa only [Fintype.card_coe] using hpart₄
  obtain ⟨a, ha, hmass, hprod⟩ := chains_coarse_product hcard q hq
  let g (y : Y) (u : X) := C ^ 4 * (∏ P : part.parts, w P y) * a u
  have hw₀ (y) : 0 ≤ ∏ P : part.parts, w P y := prod_nonneg fun P _ => hw P y
  have hsum : ∑ u, a u ≤ 4 * M ^ 4 := by
    rw [hmass]
    have hc : (Fintype.card (part.parts : Type) : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hh : (∏ P : part.parts, ∑ u, q P u) ≤ M ^ 4 := by
      calc
        _ ≤ ∏ _P : part.parts, M := prod_le_prod₀
          (fun P _ => sum_nonneg fun u _ => hq P u) (fun P _ => hqM P)
        _ = M ^ Fintype.card (part.parts : Type) := by rw [prod_const, card_univ]
        _ ≤ _ := pow_le_pow_right₀ hM hcard
    exact mul_le_mul hc hh (prod_nonneg fun P _ => sum_nonneg fun u _ => hq P u) (by norm_num)
  refine ⟨g, fun y u => mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (hw₀ y)) (ha u),
    ?_, ?_⟩
  · have hh : ∑ y, ∑ u, g y u = C ^ 4 * (∑ y, ∏ P : part.parts, w P y) * ∑ u, a u := by
      simp only [g, ← mul_sum, ← sum_mul, mul_assoc]
    rw [hh]
    have h₀ : 0 ≤ ∑ y, ∏ P : part.parts, w P y := sum_nonneg fun y _ => hw₀ y
    have hb := mul_le_mul hwL hsum (sum_nonneg fun u _ => ha u) hL
    calc
      _ = C ^ 4 * ((∑ y, ∏ P : part.parts, w P y) * ∑ u, a u) := by ring
      _ ≤ C ^ 4 * (L * (4 * M ^ 4)) := mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans hC) _)
      _ = _ := by ring
  · intro y p
    have hsprod : (∏ P : part.parts, ∏ i ∈ P.val, s i) = ∏ i, s i := by
      change ∏ P ∈ part.parts.attach, ∏ i ∈ P.val, s i = _
      rw [prod_attach _ (fun P : Finset (Fin m) => ∏ i ∈ P, s i)]
      change (∏ P ∈ part.parts, ∏ i ∈ id P, s i) = _
      rw [← prod_biUnion (fun P hP Q hQ hne => part.disjoint hP hQ hne), part.biUnion_parts]
    have hCprod : (∏ _P : part.parts, C) ≤ C ^ 4 := by
      rw [prod_const, card_univ]
      exact pow_le_pow_right₀ hC hcard
    have hnon : 0 ≤ ∏ i, s i := prod_nonneg fun i _ => hs i
    rw [abs_prod, ← prod_attach]
    calc
      _ ≤ ∏ P : part.parts, C * (∏ i ∈ P.val, s i) * w P y * ∑ u, q P u * exp |p u| :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => hBlock P y p)
      _ = ((∏ _P : part.parts, C) * ∏ i, s i) * (∏ P : part.parts, w P y) *
          ∏ P : part.parts, ∑ u, q P u * exp |p u| := by
        simp only [prod_mul_distrib, hsprod]
      _ ≤ (C ^ 4 * ∏ i, s i) * (∏ P : part.parts, w P y) *
          ∑ u, a u * exp (4 * |p u|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCprod hnon) (hw₀ y))
          (hprod p) (prod_nonneg fun P _ => sum_nonneg fun u _ => mul_nonneg (hq P u) (exp_nonneg _))
          (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hnon) (hw₀ y))
      _ = _ := by
        simp only [g, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring

end Phi44.Proofs
