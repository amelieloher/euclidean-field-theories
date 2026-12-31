module

public import SigmaModel.Proofs.Tilt.Fail.Count
public import SigmaModel.Proofs.Tilt.Fail.Coupling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# TiltFail: paired prescribed failures (l.tilt.fail, P2:L5540–5580)

A label prescribed to fail in one of the two runs is allocated to a run. The
allocation is a set of positions in a fixed enumeration of each prescription, so
its exponents do not depend on the anchor. For one allocation, a coupling gives
the event at most the geometric mean of its two marginal probabilities, and
Cauchy–Schwarz over the anchors reduces to `TiltFailureCount` for the first run
and the reference bound for the second.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace TiltFail

/-- The number of allocations is absorbed by half of the exponent (P2:L5579). -/
private theorem absorb_allocations (M : ℕ) (hM : 1 ≤ M) (G : ℝ) (hG : 8 * (M : ℝ) ≤ G) :
    (2 : ℝ) ^ M * Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G)) ≤ Real.exp (-G / 4) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hroot : Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G)) ≤ 2 * Real.exp (-G / 2) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.exp_nat_mul]
    have h4 : Real.exp 1 - 1 ≤ (2 : ℝ) ^ 2 := by
      have := Real.exp_one_lt_d9
      linarith
    have he : ((2 : ℕ) : ℝ) * (-G / 2) = -G := by
      push_cast
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have hcount : (2 : ℝ) ^ M * 2 ≤ Real.exp (G / 4) := by
    calc (2 : ℝ) ^ M * 2 ≤ 2 ^ M * 2 ^ M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_self_pow₀ one_le_two (by lia)
      _ = 2 ^ (2 * M) := by rw [two_mul, pow_add]
      _ ≤ Real.exp 1 ^ (2 * M) := pow_le_pow_left₀ zero_le_two h2 _
      _ = Real.exp ((2 * M : ℕ) : ℝ) := Real.exp_one_pow _
      _ ≤ Real.exp (G / 4) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          linarith
  calc (2 : ℝ) ^ M * Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G))
      ≤ 2 ^ M * (2 * Real.exp (-G / 2)) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = (2 ^ M * 2) * Real.exp (-G / 2) := by ring
    _ ≤ Real.exp (G / 4) * Real.exp (-G / 2) :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ = Real.exp (-G / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Cauchy–Schwarz over the anchors for one allocation (P2:L5574–5578). -/
private theorem average_sqrt_le {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    (f g : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (C G₁ G₂ ε : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hG₂ : 0 ≤ G₂)
    (hfav : (∑ x, f x) / Fintype.card A ≤ C * Real.exp (-G₁) + ε)
    (hgx : ∀ x, g x ≤ Real.exp (-G₂)) :
    (∑ x, Real.sqrt (f x) * Real.sqrt (g x)) / Fintype.card A ≤
      Real.sqrt (C * Real.exp (-(G₁ + G₂))) + Real.sqrt ε := by
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hgav : (∑ x, g x) / Fintype.card A ≤ Real.exp (-G₂) := by
    rw [div_le_iff₀ hA']
    refine (Finset.sum_le_sum fun x _ => hgx x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsumf : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf x
  have hcs : (∑ x, Real.sqrt (f x) * Real.sqrt (g x)) / Fintype.card A ≤
      Real.sqrt ((∑ x, f x) / Fintype.card A) *
        Real.sqrt ((∑ x, g x) / Fintype.card A) := by
    rw [Real.sqrt_div hsumf, Real.sqrt_div (Finset.sum_nonneg fun x _ => hg x),
      div_mul_div_comm, Real.mul_self_sqrt hA'.le]
    exact div_le_div_of_nonneg_right (Real.sum_sqrt_mul_sqrt_le _ hf hg) hA'.le
  refine hcs.trans ?_
  have hle : Real.exp (-G₂) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact hG₂
  have hprod : (C * Real.exp (-G₁) + ε) * Real.exp (-G₂) ≤
      C * Real.exp (-(G₁ + G₂)) + ε := by
    rw [add_mul, mul_assoc, ← Real.exp_add, ← neg_add]
    exact add_le_add le_rfl (mul_le_of_le_one_right hε hle)
  refine (mul_le_mul (Real.sqrt_le_sqrt hfav) (Real.sqrt_le_sqrt hgav)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul (add_nonneg (mul_nonneg hC (Real.exp_pos _).le) hε)]
  refine (Real.sqrt_le_sqrt hprod).trans ?_
  have hx : 0 ≤ C * Real.exp (-(G₁ + G₂)) := mul_nonneg hC (Real.exp_pos _).le
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq,
    Real.sq_sqrt hx, Real.sq_sqrt hε]
  have := mul_nonneg (mul_nonneg zero_le_two
    (Real.sqrt_nonneg (C * Real.exp (-(G₁ + G₂))))) (Real.sqrt_nonneg ε)
  linarith

/-- The paired bound for nonempty prescriptions once the exponent dominates the
number of prescribed labels (P2:L5574–5579). -/
private theorem paired_le {Ω I A : Type} [MeasurableSpace Ω] [Fintype I] [Fintype A]
    [DecidableEq A] {J : I → Type} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    (P T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (F : ∀ l, Ω → Finset (J l)) (b : I → ℝ) (c : ℝ) (hc : 0 < c) (hb : ∀ l, 0 < b l)
    (hA : 0 < Fintype.card A) (hKL : klDiv T P ≠ ∞)
    (hF : ∀ l (S : Finset (J l)), MeasurableSet {z | S ⊆ F l z})
    (href : ∀ S : ∀ l, Finset (J l),
      P {z | ∀ l, S l ⊆ F l z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, b l * (S l).card)))
    (prescr : A → ∀ l, Finset (J l)) (N : I → ℕ) (d : ℕ)
    (hN : ∀ x l, (prescr x l).card = N l)
    (hdeg : ∀ x, (Finset.univ.filter fun y : A =>
      x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d)
    (π : A → Measure (Ω × Ω)) (hπ : ∀ x, Bg.IsCoupling T P (π x))
    (hM : 1 ≤ ∑ l, N l) (hG : 8 * ((∑ l, N l : ℕ) : ℝ) ≤ c * ∑ l, b l * N l) :
    (∑ x, (π x).real {z | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2}) / Fintype.card A ≤
      Real.exp (-(c / 4) * ∑ l, b l * N l) +
        2 ^ (∑ l, N l) *
          Real.sqrt ((1 + (d : ℝ)) * (klDiv T P).toReal / Fintype.card A) := by
  classical
  have hprob : ∀ x, IsProbabilityMeasure (π x) := fun x => (hπ x).isProbabilityMeasure
  set ε : ℝ := (1 + (d : ℝ)) * (klDiv T P).toReal / Fintype.card A with hε
  have hε0 : 0 ≤ ε := by positivity
  set G : ℝ := c * ∑ l, b l * N l with hGdef
  -- Enumerations of the prescriptions and the two parts of an allocation.
  let e : ∀ (x : A) (l : I), Fin (N l) ↪ J l := fun x l =>
    (Finset.equivFinOfCardEq (hN x l)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : ∀ x l, Finset.univ.map (e x l) = prescr x l := by
    intro x l
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by simp [hN])
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    exact ((Finset.equivFinOfCardEq (hN x l)).symm i).2
  let α := ∀ l, Finset (Fin (N l))
  let S : α → A → ∀ l, Finset (J l) := fun a x l => (a l).map (e x l)
  let R : α → A → ∀ l, Finset (J l) := fun a x l => prescr x l \ S a x l
  have hSsub : ∀ a x l, S a x l ⊆ prescr x l := fun a x l =>
    he x l ▸ Finset.map_subset_map.2 (Finset.subset_univ _)
  have hmeas : ∀ Q : ∀ l, Finset (J l), MeasurableSet {z | ∀ l, Q l ⊆ F l z} := by
    intro Q
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => hF l _
  -- The event is covered by the allocations.
  have hcover : ∀ x, (π x).real {z | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2} ≤
      ∑ a : α, Real.sqrt (T.real {z | ∀ l, S a x l ⊆ F l z}) *
        Real.sqrt (P.real {z | ∀ l, R a x l ⊆ F l z}) := by
    intro x
    have := hprob x
    have hsub : {z : Ω × Ω | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2} ⊆
        ⋃ a ∈ (Finset.univ : Finset α),
          {z | z.1 ∈ {w | ∀ l, S a x l ⊆ F l w} ∧ z.2 ∈ {w | ∀ l, R a x l ⊆ F l w}} := by
      intro z hz
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun l => Finset.univ.filter fun i => e x l i ∈ F l z.1, fun l j hj => ?_,
        fun l j hj => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        exact (Finset.mem_filter.1 hi).2
      · obtain ⟨hj, hjS⟩ := Finset.mem_sdiff.1 hj
        refine (Finset.mem_union.1 (hz l hj)).resolve_left fun h₁ => hjS ?_
        rw [← he x l] at hj
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    exact Finset.sum_le_sum fun a _ => (hπ x).real_rectangle_le_sqrt (hmeas _) (hmeas _)
  -- One allocation, averaged over the anchors.
  have halloc : ∀ a : α,
      (∑ x, Real.sqrt (T.real {z | ∀ l, S a x l ⊆ F l z}) *
        Real.sqrt (P.real {z | ∀ l, R a x l ⊆ F l z})) / Fintype.card A ≤
      Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G)) + Real.sqrt ε := by
    intro a
    have hScard : ∀ x l, (S a x l).card = (a l).card := fun x l => Finset.card_map _
    have hRcard : ∀ x l, (R a x l).card = N l - (a l).card := fun x l => by
      rw [Finset.card_sdiff_of_subset (hSsub a x l), hN, hScard]
    have hle : ∀ l, (a l).card ≤ N l := fun l => by
      simpa using Finset.card_le_univ (a l)
    set G₁ : ℝ := c * ∑ l, b l * (a l).card with hG₁
    set G₂ : ℝ := c * ∑ l, b l * ((N l - (a l).card : ℕ) : ℝ) with hG₂
    have hsplit : G = G₁ + G₂ := by
      rw [hGdef, hG₁, hG₂, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_sub (hle l)]
      ring
    have hG₂0 : 0 ≤ G₂ :=
      mul_nonneg hc.le (Finset.sum_nonneg fun l _ => mul_nonneg (hb l).le (Nat.cast_nonneg _))
    have hfirst : (∑ x, T.real {z | ∀ l, S a x l ⊆ F l z}) / Fintype.card A ≤
        (Real.exp 1 - 1) * Real.exp (-G₁) + ε := by
      have h := TiltFailureCount.proof Ω I A J P T F b c hc hb hA hKL hF href (S a)
        (fun l => (a l).card) d (hScard) (fun x => by
          refine le_trans (Finset.card_le_card fun y hy => ?_) (hdeg x)
          obtain ⟨-, hxy, l, j, hj⟩ := Finset.mem_filter.1 hy
          obtain ⟨hjx, hjy⟩ := Finset.mem_inter.1 hj
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy, l, j,
            Finset.mem_inter.2 ⟨hSsub a x l hjx, hSsub a y l hjy⟩⟩)
      rwa [neg_mul] at h
    have hsecond : ∀ x, P.real {z | ∀ l, R a x l ⊆ F l z} ≤ Real.exp (-G₂) := by
      intro x
      refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((href _).trans_eq ?_)
      simp only [hRcard, hG₂, neg_mul]
    rw [hsplit]
    exact average_sqrt_le hA _ _ (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
      _ G₁ G₂ ε (by have := Real.add_one_le_exp (1 : ℝ); linarith) hε0 hG₂0 hfirst hsecond
  have hcard : Fintype.card α = 2 ^ (∑ l, N l) := by
    simp only [α, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  calc (∑ x, (π x).real {z | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2}) / Fintype.card A
      ≤ (∑ x, ∑ a : α, Real.sqrt (T.real {z | ∀ l, S a x l ⊆ F l z}) *
          Real.sqrt (P.real {z | ∀ l, R a x l ⊆ F l z})) / Fintype.card A :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hcover x) (Nat.cast_nonneg _)
    _ = ∑ a : α, (∑ x, Real.sqrt (T.real {z | ∀ l, S a x l ⊆ F l z}) *
          Real.sqrt (P.real {z | ∀ l, R a x l ⊆ F l z})) / Fintype.card A := by
        rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _a : α, (Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G)) + Real.sqrt ε) :=
        Finset.sum_le_sum fun a _ => halloc a
    _ = 2 ^ (∑ l, N l) * Real.sqrt ((Real.exp 1 - 1) * Real.exp (-G)) +
          2 ^ (∑ l, N l) * Real.sqrt ε := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_add, Nat.cast_pow,
          Nat.cast_ofNat]
    _ ≤ Real.exp (-(c / 4) * ∑ l, b l * N l) + 2 ^ (∑ l, N l) * Real.sqrt ε := by
        refine add_le_add ((absorb_allocations _ hM G hG).trans_eq ?_) le_rfl
        congr 1
        rw [hGdef]
        ring

end TiltFail

theorem TiltFail.proof : TiltFail.Stmt := by
  intro c hc
  refine ⟨max 1 (8 / c), le_max_left _ _, ?_⟩
  intro Ω I A _ _ _ _ J _ _ P T _ _ F b hb hA hKL hF href prescr N d hN hdeg π hπ
  have hb0 : ∀ l, 0 < b l := fun l => zero_lt_one.trans_le ((le_max_left _ _).trans (hb l))
  rcases Nat.eq_zero_or_pos (∑ l, N l) with hM | hM
  · have hN0 : ∀ l, N l = 0 := fun l => Finset.sum_eq_zero_iff.1 hM l (Finset.mem_univ _)
    have hempty : ∀ x l, prescr x l = ∅ := fun x l =>
      Finset.card_eq_zero.1 ((hN x l).trans (hN0 l))
    have hone : ∀ x, (π x).real {z | ∀ l, prescr x l ⊆ F l z.1 ∪ F l z.2} = 1 := by
      intro x
      have := (hπ x).isProbabilityMeasure
      simp [hempty]
    have hA' : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hA']
    simp only [hN0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · have hcH : 8 ≤ c * max 1 (8 / c) := by
      have h := mul_le_mul_of_nonneg_left (le_max_right 1 (8 / c)) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h
    have hG : 8 * ((∑ l, N l : ℕ) : ℝ) ≤ c * ∑ l, b l * N l := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hcH.trans (mul_le_mul_of_nonneg_left (hb l) hc.le)) (Nat.cast_nonneg _)
    exact TiltFail.paired_le P T F b c hc hb0 hA hKL hF href prescr N d hN hdeg π hπ hM hG

end SigmaModel
