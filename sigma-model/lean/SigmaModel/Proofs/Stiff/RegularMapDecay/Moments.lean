module

public import SigmaModel.Proofs.Drift.MapFolding.GaussianActionFamily
public import SigmaModel.Proofs.Drift.MapFolding.MaskedCovariance
public import SigmaModel.Proofs.Drift.MapFolding.SlotPair

/-!
# Decay of the derivatives of Gaussian moments of one or two action monomials

For `RegularMapDecay` (P2:L2735–2736). The covariance keeps only pairings which join its two
factors. A rate `s` is fixed: the predictions decay at rate `s` and the Gaussian covariance at
rate `12 s`, both in the distance of the cells of the slots.
-/

public section

namespace SigmaModel.RegularMapDecay

open Finset MeasureTheory
open SigmaModel.DriftMapFold SigmaModel.Bg SigmaModel.Bg.WickPairings

/-- The constant in the bound of the mean, from the sizes of covariance and prediction. -/
@[expose] noncomputable def meanBudget (KC KP : ℝ) : ℝ :=
  2 ^ 6 * ((2 : ℝ) ^ (2 ^ 6 : ℕ) * KC ^ 6) * (6 ^ 6 * KP ^ 6)

/-- The constant in the bound of the covariance. -/
@[expose] noncomputable def covBudget (KC KP : ℝ) : ℝ :=
  2 ^ 6 * 2 ^ 6 * ((2 : ℝ) ^ (2 ^ 12 : ℕ) * KC ^ 12) * (6 ^ 6 * KP ^ 6)

theorem meanBudget_pos {KC KP : ℝ} (h₁ : 0 < KC) (h₂ : 0 < KP) : 0 < meanBudget KC KP := by
  unfold meanBudget
  exact mul_pos (mul_pos (pow_pos two_pos _) (mul_pos (pow_pos two_pos _) (pow_pos h₁ _)))
    (mul_pos (pow_pos (by norm_num) _) (pow_pos h₂ _))

theorem covBudget_pos {KC KP : ℝ} (h₁ : 0 < KC) (h₂ : 0 < KP) : 0 < covBudget KC KP := by
  unfold covBudget
  exact mul_pos (mul_pos (mul_pos (pow_pos two_pos _) (pow_pos two_pos _))
    (mul_pos (pow_pos two_pos _) (pow_pos h₁ _)))
    (mul_pos (pow_pos (by norm_num) _) (pow_pos h₂ _))

/-- A prediction kernel and a Gaussian covariance which decay in the distance of cells. -/
structure Field (d : ℕ) (X Y : Type) [Fintype X] [DecidableEq X] where
  /-- Distance of cells. -/
  δ : Y → Y → ℝ
  /-- The cell of a fine site. -/
  cell : X → Y
  /-- Prediction kernel. -/
  P : X → Y → ℝ
  /-- Covariance of the noise. -/
  S : Matrix (X × Fin d) (X × Fin d) ℝ
  /-- The common rate. -/
  s : ℝ
  /-- Size of the prediction. -/
  KP : ℝ
  /-- Size of the covariance. -/
  KC : ℝ
  δ_nonneg : ∀ x y, 0 ≤ δ x y
  δ_self : ∀ x, δ x x = 0
  δ_comm : ∀ x y, δ x y = δ y x
  δ_triangle : ∀ x y z, δ x z ≤ δ x y + δ y z
  s_nonneg : 0 ≤ s
  one_le_KP : 1 ≤ KP
  one_le_KC : 1 ≤ KC
  posSemidef : S.PosSemidef
  P_bound : ∀ x y, |P x y| ≤ KP * Real.exp (-s * δ (cell x) y)
  S_bound : ∀ p q, |S p q| ≤ KC * Real.exp (-(12 * s) * δ (cell p.1) (cell q.1))

namespace Field

variable {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] (F : Field d X Y)

/-- The cell of a slot. -/
@[expose] def label : X ⊕ Y → Y := Sum.elim F.cell id

/-- Total distance of the slots of a monomial from a centre. -/
@[expose] noncomputable def spread (A : ActionMonomial d X Y) (c : Y) : ℝ :=
  ∑ i, F.δ (F.label (A.site i).1) c

theorem spread_nonneg (A : ActionMonomial d X Y) (c : Y) : 0 ≤ F.spread A c :=
  sum_nonneg fun _ _ => F.δ_nonneg _ _

theorem delta_le_spread (A : ActionMonomial d X Y) (c : Y) (i : Fin A.degree) :
    F.δ (F.label (A.site i).1) c ≤ F.spread A c :=
  single_le_sum (f := fun i => F.δ (F.label (A.site i).1) c)
    (fun _ _ => F.δ_nonneg _ _) (mem_univ i)

theorem slot_bound [Fintype Y] [DecidableEq Y] (A : ActionMonomial d X Y) (i : Fin A.degree)
    (y : Y) (w : Amb d) (hw : ‖w‖ ≤ 1) :
    |A.meanSlot F.P i (Pi.single y w)| ≤
      F.KP * Real.exp (-F.s * F.δ (F.label (A.site i).1) y) := by
  have hwk : |w (A.site i).2| ≤ 1 := (PiLp.norm_apply_le w _).trans hw
  have hKP : 0 ≤ F.KP := zero_le_one.trans F.one_le_KP
  rw [ActionMonomial.meanSlot_single, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hwk).trans ?_
  cases h : (A.site i).1 with
  | inl x => exact F.P_bound x y
  | inr z =>
    simp only [Sum.elim_inr, label, id_eq]
    by_cases hz : z = y
    · rw [ite_eq_left hz, hz, F.δ_self, mul_zero, Real.exp_zero, mul_one, abs_one]
      exact F.one_le_KP
    · rw [ite_eq_right hz, abs_zero]
      exact mul_nonneg hKP (Real.exp_pos _).le

end Field

/-- A crude count of the partitions of a finite set. -/
private theorem card_finpartition_le {J : Type*} [DecidableEq J] (U : Finset J) (n : ℕ)
    (h : U.card ≤ n) :
    Fintype.card (Finpartition U) ≤ 2 ^ (2 ^ n) := by
  classical
  have hinj : Function.Injective (fun π : Finpartition U =>
      (⟨π.parts, mem_powerset.mpr fun b hb => mem_powerset.mpr (π.le hb)⟩ :
        U.powerset.powerset)) := by
    intro a b hab
    exact Finpartition.ext (congrArg Subtype.val hab)
  refine (Fintype.card_le_of_injective _ hinj).trans ?_
  rw [Fintype.card_coe, card_powerset, card_powerset]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

/-- The derivative of a product of as many linear forms as there are directions. -/
private theorem abs_jet_prod_le {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] [DecidableEq J] (L : J → E →L[ℝ] ℝ) {m : ℕ} (hm : m ≤ 6)
    (hc : Fintype.card J = m) (w : Fin m → E) (b : J → Fin m → ℝ)
    (hb : ∀ j i, |L j (w i)| ≤ b j i) (M : ℝ) (hM : 0 ≤ M)
    (hprod : ∀ e : Fin m ↪ J, ∏ i, b (e i) i ≤ M) :
    |iteratedFDeriv ℝ m (fun v => ∏ j, L j v) 0 w| ≤ 6 ^ 6 * M := by
  rw [monomial_jet_outer_product L m hc.symm]
  have hcard : Fintype.card (Fin m ↪ J) ≤ 6 ^ 6 := by
    refine (Fintype.card_le_of_injective (fun e : Fin m ↪ J => (e : Fin m → J))
      fun _ _ h => DFunLike.coe_injective h).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, hc]
    exact (Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right (by norm_num) hm)
  have hterm (e : Fin m ↪ J) : |∏ i, L (e i) (w i)| ≤ M := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hb _ _).trans (hprod e)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun e _ => hterm e).trans ?_)
  rw [card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

namespace Field

variable {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] (F : Field d X Y)

private theorem abs_sumWeights_le (A : ActionMonomial d X Y) (hA : A.degree ≤ 6)
    (fallback : X × Fin d) (U : Finset (Fin A.degree)) :
    |sumWeights (blockWeight F.S (A.noiseCoord fallback)) U| ≤
      (2 : ℝ) ^ (2 ^ 6 : ℕ) * F.KC ^ 6 := by
  classical
  have hKC := F.one_le_KC
  have hU : U.card ≤ 6 := (card_le_univ U).trans (by simpa using hA)
  have hblock (b : Finset (Fin A.degree)) :
      |blockWeight F.S (A.noiseCoord fallback) b| ≤ F.KC := by
    unfold blockWeight
    split_ifs
    · refine (F.S_bound _ _).trans (mul_le_of_le_one_right (zero_le_one.trans hKC) ?_)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg (mul_nonneg (by norm_num) F.s_nonneg) (F.δ_nonneg _ _)
    · simpa using hKC
  have hterm (π : Finpartition U) :
      |∏ b ∈ π.parts, blockWeight F.S (A.noiseCoord fallback) b| ≤ F.KC ^ 6 := by
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b _ => hblock b).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ hKC (π.card_parts_le_card.trans hU)
  unfold sumWeights
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun π _ => hterm π).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hKC) _)
  have h := (card_filter_le (univ : Finset (Finpartition U)) IsPairing).trans
    (card_finpartition_le U 6 hU)
  exact_mod_cast h

/-- The derivative of the mean of one monomial. -/
theorem mean_bound [Fintype Y] [DecidableEq Y] (A : ActionMonomial d X Y) (hA : A.degree ≤ 6)
    (fallback : X × Fin d) (c : Y) {m : ℕ} (hm : m ≤ 6) (I : Fin m → Y) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    |driftDerivative (fun v => ∫ z, A.eval (ActionMonomial.gaussianField F.P z v) v
        ∂gaussianCoords 0 F.S) I w| ≤
      meanBudget F.KC F.KP * (|A.coefficient| * Real.exp (F.s * F.spread A c)) *
        ∏ i, Real.exp (-F.s * F.δ c (I i)) := by
  classical
  have hKP := F.one_le_KP
  have hKP0 : 0 ≤ F.KP := zero_le_one.trans hKP
  set E := Real.exp (F.s * F.spread A c) with hE
  set D := ∏ i, Real.exp (-F.s * F.δ c (I i)) with hD
  set W := (2 : ℝ) ^ (2 ^ 6 : ℕ) * F.KC ^ 6 with hW
  have hW0 : 0 ≤ W := mul_nonneg (pow_nonneg two_pos.le _)
    (pow_nonneg (zero_le_one.trans F.one_le_KC) _)
  have hD0 : 0 ≤ D := prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hjet (U : Finset (Fin A.degree)) (hU : (univ \ U).card = m) :
      |driftDerivative (meanSlotProduct univ U (A.meanSlot F.P)) I w| ≤
        6 ^ 6 * (F.KP ^ 6 * E * D) := by
    have he : meanSlotProduct univ U (A.meanSlot F.P) =
        fun v => ∏ j : ↥(univ \ U), A.meanSlot F.P j.val v := by
      funext v
      rw [meanSlotProduct, prod_subtype _ (fun _ => Iff.rfl)]
    unfold driftDerivative
    rw [he]
    refine abs_jet_prod_le (fun j : ↥(univ \ U) => A.meanSlot F.P j.val) hm
      (by rw [Fintype.card_coe]; exact hU) _ (fun j i =>
        F.KP * Real.exp (-F.s * F.δ (F.label (A.site j.val).1) (I i)))
      (fun j i => F.slot_bound A j.val (I i) (w i) (hw i)) _
      (mul_nonneg (mul_nonneg (pow_nonneg hKP0 _) (Real.exp_pos _).le) hD0) fun e => ?_
    have hsum : ∑ i, F.δ (F.label (A.site (e i).val).1) c ≤ F.spread A c := by
      let f : Fin m ↪ Fin A.degree := e.trans (Function.Embedding.subtype _)
      have h := sum_le_univ_sum_of_nonneg (s := univ.map f)
        (f := fun k => F.δ (F.label (A.site k).1) c) (fun _ => F.δ_nonneg _ _)
      rw [sum_map] at h
      exact h
    have hstep (i : Fin m) :
        Real.exp (-F.s * F.δ (F.label (A.site (e i).val).1) (I i)) ≤
          Real.exp (F.s * F.δ (F.label (A.site (e i).val).1) c) *
            Real.exp (-F.s * F.δ c (I i)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := F.δ_triangle c (F.label (A.site (e i).val).1) (I i)
      rw [F.δ_comm c (F.label (A.site (e i).val).1)] at h
      nlinarith [F.s_nonneg]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]
    refine mul_le_mul (pow_le_pow_right₀ hKP hm) ?_
      (prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg hKP0 _)
    refine (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => hstep i).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum F.s_nonneg)) hD0
  rw [ActionMonomial.derivative_gaussian_mean A F.P fallback F.S F.posSemidef I w, abs_mul]
  set T := A.noiseSlots.powerset.filter (fun U => (univ \ U).card = m) with hT
  have hcard : (T.card : ℝ) ≤ 2 ^ 6 := by
    have h : T.card ≤ 2 ^ 6 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right two_pos ((card_le_univ _).trans (by simpa using hA))
    exact_mod_cast h
  have hsum : |∑ U ∈ T, sumWeights (blockWeight F.S (A.noiseCoord fallback)) U *
      driftDerivative (meanSlotProduct univ U (A.meanSlot F.P)) I w| ≤
      2 ^ 6 * (W * (6 ^ 6 * (F.KP ^ 6 * E * D))) := by
    have hbound : 0 ≤ W * (6 ^ 6 * (F.KP ^ 6 * E * D)) :=
      mul_nonneg hW0 (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (pow_nonneg hKP0 _) (Real.exp_pos _).le) hD0))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul T _
      (W * (6 ^ 6 * (F.KP ^ 6 * E * D))) fun U hU => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (F.abs_sumWeights_le A hA fallback U) (hjet U (mem_filter.mp hU).2)
        (abs_nonneg _) hW0
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hbound
  refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq ?_
  unfold meanBudget
  rw [← hW]
  ring

/-- Every slot of a noise set reads the covariance at its own cell. -/
private theorem cell_noiseCoord (A : ActionMonomial d X Y) (fallback : X × Fin d)
    (i : Fin A.degree) (hi : i ∈ A.noiseSlots) :
    F.cell (A.noiseCoord fallback i).1 = F.label (A.site i).1 := by
  unfold ActionMonomial.noiseSlots at hi
  rw [mem_filter] at hi
  unfold ActionMonomial.noiseCoord
  cases h : (A.site i).1 with
  | inl x => rfl
  | inr y => simp [h] at hi

/-- An order of the slots of two monomials whose equality test is that of the sum type. -/
@[reducible] private def slotOrder (A B : ActionMonomial d X Y) :
    LinearOrder (ActionMonomial.PairSlots A B) :=
  let o : LinearOrder (ActionMonomial.PairSlots A B) :=
    LinearOrder.lift' (finSumFinEquiv : Fin A.degree ⊕ Fin B.degree ≃ _) finSumFinEquiv.injective
  { o with
    toDecidableEq := instDecidableEqSum
    compare_eq_compareOfLessAndEq := fun a b => by
      rw [o.compare_eq_compareOfLessAndEq]
      unfold compareOfLessAndEq
      congr 2 }

/-- A connected pairing contains a block joining the two monomials, which gives the decay
between their centres. -/
private theorem abs_pairing_le (A B : ActionMonomial d X Y) (hA : A.degree ≤ 6)
    (hB : B.degree ≤ 6) (fallback : X × Fin d) (cA cB : Y)
    (U V : Finset (ActionMonomial.PairSlots A B)) (hU : U ⊆ ActionMonomial.noiseLeft A B)
    (hV : V ⊆ ActionMonomial.noiseRight A B) (π : Finpartition (U ∪ V)) (hπ : IsPairing π)
    (hc : ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V) :
    let _ := slotOrder A B
    |pairingWeight F.S (ActionMonomial.noisePair A B fallback) π| ≤
      F.KC ^ 12 * Real.exp (12 * F.s * (F.spread A cA + F.spread B cB)) *
        Real.exp (-(12 * F.s) * F.δ cA cB) := by
  intro _
  let := slotOrder A B
  set a := ActionMonomial.noisePair A B fallback with ha
  have hKC := F.one_le_KC
  have hKC0 : 0 ≤ F.KC := zero_le_one.trans hKC
  have hs12 : 0 ≤ 12 * F.s := mul_nonneg (by norm_num) F.s_nonneg
  set R := Real.exp (12 * F.s * (F.spread A cA + F.spread B cB)) *
    Real.exp (-(12 * F.s) * F.δ cA cB) with hR
  set w : Finset (ActionMonomial.PairSlots A B) → ℝ := fun b =>
    if h : b.Nonempty then F.S (a (b.min' h)) (a (b.max' h)) else 1 with hw
  have hblock (b : Finset (ActionMonomial.PairSlots A B)) : |w b| ≤ F.KC := by
    simp only [hw]
    split_ifs
    · refine (F.S_bound _ _).trans (mul_le_of_le_one_right hKC0 ?_)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg hs12 (F.δ_nonneg _ _)
    · simpa using hKC
  -- the cross block
  push Not at hc
  obtain ⟨b₀, hb₀, hbU, hbV⟩ := hc
  obtain ⟨i, hib, hiU⟩ := not_subset.mp hbU
  obtain ⟨j, hjb, hjV⟩ := not_subset.mp hbV
  have hiV : i ∈ V := (mem_union.mp (π.le hb₀ hib)).resolve_left hiU
  have hjU : j ∈ U := (mem_union.mp (π.le hb₀ hjb)).resolve_right hjV
  have hij : j ≠ i := fun h => hiU (h ▸ hjU)
  have hb₀eq : b₀ = {j, i} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simpa [insert_subset_iff] using ⟨hjb, hib⟩
    · rw [hπ b₀ hb₀, card_pair hij]
  obtain ⟨j', hj', hjeq⟩ := mem_map.mp (hU hjU)
  obtain ⟨i', hi', hieq⟩ := mem_map.mp (hV hiV)
  have hcj : F.cell (a j).1 = F.label (A.site j').1 := by
    rw [← hjeq]
    exact F.cell_noiseCoord A fallback j' hj'
  have hci : F.cell (a i).1 = F.label (B.site i').1 := by
    rw [← hieq]
    exact F.cell_noiseCoord B fallback i' hi'
  have hdist : F.δ cA cB ≤ F.spread A cA + F.spread B cB +
      F.δ (F.cell (a j).1) (F.cell (a i).1) := by
    have h₁ := F.δ_triangle cA (F.cell (a j).1) cB
    have h₂ := F.δ_triangle (F.cell (a j).1) (F.cell (a i).1) cB
    have h₃ := F.delta_le_spread A cA j'
    have h₄ := F.delta_le_spread B cB i'
    rw [F.δ_comm cA (F.cell (a j).1)] at h₁
    rw [← hcj] at h₃
    rw [← hci] at h₄
    linarith
  have hexp : Real.exp (-(12 * F.s) * F.δ (F.cell (a j).1) (F.cell (a i).1)) ≤ R := by
    rw [hR, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hdist hs12]
  have hcross : |w b₀| ≤ F.KC * R := by
    have hne : b₀.Nonempty := ⟨i, hib⟩
    have hmin : b₀.min' hne = j ∨ b₀.min' hne = i := by
      simpa [hb₀eq] using b₀.min'_mem hne
    have hmax : b₀.max' hne = j ∨ b₀.max' hne = i := by
      simpa [hb₀eq] using b₀.max'_mem hne
    have hlt : b₀.min' hne ≠ b₀.max' hne := by
      intro h
      have h' := min'_lt_max'_of_card b₀ (show 1 < b₀.card by rw [hπ b₀ hb₀]; norm_num)
      rw [h] at h'
      exact @lt_irrefl _ (slotOrder A B).toPreorder _ h'
    have hsym : F.δ (F.cell (a (b₀.min' hne)).1) (F.cell (a (b₀.max' hne)).1) =
        F.δ (F.cell (a j).1) (F.cell (a i).1) := by
      rcases hmin with h₁ | h₁ <;> rcases hmax with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hlt
      · rw [h₁, h₂]
      · rw [h₁, h₂, F.δ_comm]
      · exact absurd (h₁.trans h₂.symm) hlt
    simp only [hw, dite_eq_left hne]
    refine (F.S_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ hKC0)
    rw [hsym]
    exact hexp
  have hcard : (U ∪ V).card ≤ 12 := by
    have h₁ : U.card ≤ 6 := by
      refine (card_le_card hU).trans ?_
      unfold ActionMonomial.noiseLeft
      rw [card_map]
      exact (card_le_univ _).trans (by simpa using hA)
    have h₂ : V.card ≤ 6 := by
      refine (card_le_card hV).trans ?_
      unfold ActionMonomial.noiseRight
      rw [card_map]
      exact (card_le_univ _).trans (by simpa using hB)
    exact (card_union_le _ _).trans (by omega)
  have hR0 : 0 ≤ R := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  change |∏ b ∈ π.parts, w b| ≤ _
  rw [abs_prod, ← mul_prod_erase _ _ hb₀]
  have hrest : ∏ b ∈ π.parts.erase b₀, |w b| ≤ F.KC ^ 11 := by
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b _ => hblock b).trans ?_
    rw [prod_const]
    refine pow_le_pow_right₀ hKC ?_
    have h₁ := π.card_parts_le_card
    have h₂ := card_erase_of_mem hb₀
    omega
  refine (mul_le_mul hcross hrest (prod_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg hKC0 hR0)).trans_eq ?_
  rw [hR]
  ring

/-- The derivative of the product of the mean slots of two monomials. -/
private theorem abs_pair_jet_le [Fintype Y] [DecidableEq Y] (A B : ActionMonomial d X Y)
    (cA cB : Y) {m : ℕ} (hm : m ≤ 6) (I : Fin m → Y) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) (T : Finset (ActionMonomial.PairSlots A B)) (hT : T.card = m) :
    |iteratedFDeriv ℝ m (fun v => ∏ j ∈ T, ActionMonomial.meanPair A B F.P j v) 0
        (fun i => Pi.single (I i) (w i))| ≤
      6 ^ 6 * (F.KP ^ 6 * Real.exp (F.s * (F.spread A cA + F.spread B cB)) *
        Real.exp (6 * F.s * F.δ cA cB) * ∏ i, Real.exp (-F.s * F.δ cA (I i))) := by
  classical
  have hKP := F.one_le_KP
  have hKP0 : 0 ≤ F.KP := zero_le_one.trans hKP
  set D := ∏ i, Real.exp (-F.s * F.δ cA (I i)) with hD
  have hD0 : 0 ≤ D := prod_nonneg fun _ _ => (Real.exp_pos _).le
  set site : ActionMonomial.PairSlots A B → Y := Sum.elim (fun j => F.label (A.site j).1)
    (fun j => F.label (B.site j).1) with hsite
  set h : ActionMonomial.PairSlots A B → ℝ := Sum.elim
    (fun j => F.δ (F.label (A.site j).1) cA) (fun j => F.δ (F.label (B.site j).1) cB) with hh
  have h0 (k) : 0 ≤ h k := by cases k <;> exact F.δ_nonneg _ _
  have htotal : ∑ k, h k = F.spread A cA + F.spread B cB := Fintype.sum_sum_type _
  have hslot (k : ActionMonomial.PairSlots A B) (i : Fin m) :
      |ActionMonomial.meanPair A B F.P k (Pi.single (I i) (w i))| ≤
        F.KP * Real.exp (-F.s * F.δ (site k) (I i)) := by
    cases k with
    | inl j => exact F.slot_bound A j (I i) (w i) (hw i)
    | inr j => exact F.slot_bound B j (I i) (w i) (hw i)
  have hfar (k : ActionMonomial.PairSlots A B) (i : Fin m) :
      -F.s * F.δ (site k) (I i) ≤
        F.s * h k + F.s * F.δ cA cB + -F.s * F.δ cA (I i) := by
    have key : F.δ cA (I i) ≤ h k + F.δ cA cB + F.δ (site k) (I i) := by
      cases k with
      | inl j =>
        have h₁ := F.δ_triangle cA (F.label (A.site j).1) (I i)
        rw [F.δ_comm cA (F.label (A.site j).1)] at h₁
        have h₂ := F.δ_nonneg cA cB
        simp only [hh, hsite, Sum.elim_inl]
        linarith
      | inr j =>
        have h₁ := F.δ_triangle cA cB (I i)
        have h₂ := F.δ_triangle cB (F.label (B.site j).1) (I i)
        rw [F.δ_comm cB (F.label (B.site j).1)] at h₂
        simp only [hh, hsite, Sum.elim_inr]
        linarith
    nlinarith [mul_le_mul_of_nonneg_left key F.s_nonneg]
  have he : (fun v => ∏ j ∈ T, ActionMonomial.meanPair A B F.P j v) =
      fun v => ∏ j : ↥T, ActionMonomial.meanPair A B F.P j.val v := by
    funext v
    rw [prod_subtype _ (fun _ => Iff.rfl)]
  rw [he]
  refine abs_jet_prod_le (fun j : ↥T => ActionMonomial.meanPair A B F.P j.val) hm
    (by rw [Fintype.card_coe]; exact hT) _
    (fun j i => F.KP * Real.exp (-F.s * F.δ (site j.val) (I i)))
    (fun j i => hslot j.val i) _
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hKP0 _) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hD0) fun e => ?_
  have hsum : ∑ i, h (e i).val ≤ F.spread A cA + F.spread B cB := by
    let f : Fin m ↪ ActionMonomial.PairSlots A B := e.trans (Function.Embedding.subtype _)
    have h' := sum_le_univ_sum_of_nonneg (s := univ.map f) (f := h) h0
    rw [sum_map, htotal] at h'
    exact h'
  have hexp : ∑ i, -F.s * F.δ (site (e i).val) (I i) ≤
      F.s * (F.spread A cA + F.spread B cB) + 6 * F.s * F.δ cA cB +
        ∑ i, -F.s * F.δ cA (I i) := by
    refine (sum_le_sum fun i _ => hfar (e i).val i).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left hsum F.s_nonneg
    have h₂ : (m : ℝ) * (F.s * F.δ cA cB) ≤ 6 * (F.s * F.δ cA cB) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
        (mul_nonneg F.s_nonneg (F.δ_nonneg _ _))
    linarith
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc, mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hKP hm) ?_
    (prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg hKP0 _)
  rw [hD, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    ← add_assoc]
  exact hexp

/-- The derivative of the covariance of two monomials. -/
theorem covariance_bound [Fintype Y] [DecidableEq Y] (A B : ActionMonomial d X Y)
    (hA : A.degree ≤ 6) (hB : B.degree ≤ 6) (fallback : X × Fin d) (cA cB : Y) {m : ℕ}
    (hm : m ≤ 6) (I : Fin m → Y) (w : Fin m → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    |driftDerivative (A.gaussianPairCovariance B F.P F.S) I w| ≤
      covBudget F.KC F.KP * (|A.coefficient| * Real.exp (13 * F.s * F.spread A cA)) *
        (|B.coefficient| * Real.exp (13 * F.s * F.spread B cB)) *
        Real.exp (-(6 * F.s) * F.δ cA cB) * ∏ i, Real.exp (-F.s * F.δ cA (I i)) := by
  classical
  let := slotOrder A B
  have hKP0 : 0 ≤ F.KP := zero_le_one.trans F.one_le_KP
  have hKC0 : 0 ≤ F.KC := zero_le_one.trans F.one_le_KC
  set D := ∏ i, Real.exp (-F.s * F.δ cA (I i)) with hD
  have hD0 : 0 ≤ D := prod_nonneg fun _ _ => (Real.exp_pos _).le
  set M := ActionMonomial.maskedPairCovariance A B F.P F.S fallback with hM
  have heq : A.gaussianPairCovariance B F.P F.S =
      fun v => (A.coefficient * B.coefficient) • M v :=
    funext fun v => ActionMonomial.gaussianPairCovariance_eq_masked A B F.P F.S fallback v
  have hsmooth : ContDiffAt ℝ m M 0 := by
    have h := ActionMonomial.gaussianPairCovariance_smooth ⟨A.degree, A.site, 1⟩
      ⟨B.degree, B.site, 1⟩ F.P F.S F.posSemidef fallback m
    have he : ActionMonomial.gaussianPairCovariance ⟨A.degree, A.site, 1⟩
        ⟨B.degree, B.site, 1⟩ F.P F.S = M := by
      funext v
      rw [ActionMonomial.gaussianPairCovariance_eq_masked _ _ F.P F.S fallback v]
      change (1 * 1 : ℝ) * M v = M v
      rw [one_mul, one_mul]
    rw [he] at h
    exact h.contDiffAt
  set R := F.KC ^ 12 * Real.exp (12 * F.s * (F.spread A cA + F.spread B cB)) *
    Real.exp (-(12 * F.s) * F.δ cA cB) with hR
  set J := 6 ^ 6 * (F.KP ^ 6 * Real.exp (F.s * (F.spread A cA + F.spread B cB)) *
    Real.exp (6 * F.s * F.δ cA cB) * D) with hJ
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (pow_nonneg hKC0 _) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hJ0 : 0 ≤ J := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
    (mul_nonneg (pow_nonneg hKP0 _) (Real.exp_pos _).le) (Real.exp_pos _).le) hD0)
  set N := (2 : ℝ) ^ (2 ^ 12 : ℕ) with hN
  have hN0 : 0 ≤ N := pow_nonneg two_pos.le _
  clear_value N
  have hmasked : |iteratedFDeriv ℝ m M 0 (fun i => Pi.single (I i) (w i))| ≤
      2 ^ 6 * (2 ^ 6 * (N * R * J)) := by
    have hformula := differentiated_masked_covariance F.S F.posSemidef
      (ActionMonomial.slotsLeft A B) (ActionMonomial.slotsRight A B)
      (ActionMonomial.noiseLeft A B) (ActionMonomial.noiseRight A B)
      (ActionMonomial.noiseLeft_subset A B) (ActionMonomial.noiseRight_subset A B)
      (ActionMonomial.pairSlots_disjoint A B) (ActionMonomial.noisePair A B fallback)
      (ActionMonomial.meanPair A B F.P) m (fun i => Pi.single (I i) (w i))
    change iteratedFDeriv ℝ m M 0 (fun i => Pi.single (I i) (w i)) = _ at hformula
    rw [hformula]
    have h₁ : (ActionMonomial.noiseLeft A B).card ≤ 6 := by
      unfold ActionMonomial.noiseLeft
      rw [card_map]
      exact (card_le_univ _).trans (by simpa using hA)
    have h₂ : (ActionMonomial.noiseRight A B).card ≤ 6 := by
      unfold ActionMonomial.noiseRight
      rw [card_map]
      exact (card_le_univ _).trans (by simpa using hB)
    have hpow (t : Finset (ActionMonomial.PairSlots A B)) (ht : t.card ≤ 6) :
        (t.powerset.card : ℝ) ≤ 2 ^ 6 := by
      rw [card_powerset]
      exact_mod_cast Nat.pow_le_pow_right two_pos ht
    have hNRJ : 0 ≤ N * R * J := mul_nonneg (mul_nonneg hN0 hR0) hJ0
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (2 ^ 6 * (N * R * J)) fun U hU => ?_).trans ?_)
    swap
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hpow _ h₁) (mul_nonneg (by positivity) hNRJ)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (N * R * J) fun V hV => ?_).trans ?_)
    swap
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hpow _ h₂)) hNRJ
      exact_mod_cast card_filter_le _ _
    rw [mem_powerset] at hU
    obtain ⟨hV, hcard⟩ := mem_filter.mp hV
    rw [mem_powerset] at hV
    rw [abs_mul]
    refine mul_le_mul ?_ (F.abs_pair_jet_le A B cA cB hm I w hw _ hcard) (abs_nonneg _)
      (mul_nonneg hN0 hR0)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ R fun π hπ => ?_).trans ?_)
    · simp only [mem_filter, mem_univ, true_and] at hπ
      exact F.abs_pairing_le A B hA hB fallback cA cB U V hU hV π hπ.1 hπ.2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hR0
      have hUV : (U ∪ V).card ≤ 12 :=
        (card_union_le _ _).trans (by
          have a := card_le_card hU
          have b := card_le_card hV
          omega)
      refine le_trans (Nat.cast_le.mpr
        ((card_le_univ _).trans (card_finpartition_le _ 12 hUV))) ?_
      rw [hN, Nat.cast_pow, Nat.cast_ofNat]
  have hderiv : driftDerivative (A.gaussianPairCovariance B F.P F.S) I w =
      (A.coefficient * B.coefficient) *
        iteratedFDeriv ℝ m M 0 (fun i => Pi.single (I i) (w i)) := by
    unfold driftDerivative
    rw [heq, iteratedFDeriv_const_smul_apply' (a := A.coefficient * B.coefficient) hsmooth,
      smul_apply, smul_eq_mul]
  rw [hderiv, abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left hmasked
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  have hexp : Real.exp (12 * F.s * (F.spread A cA + F.spread B cB)) *
      Real.exp (-(12 * F.s) * F.δ cA cB) *
      (Real.exp (F.s * (F.spread A cA + F.spread B cB)) * Real.exp (6 * F.s * F.δ cA cB)) =
      Real.exp (13 * F.s * F.spread A cA) * Real.exp (13 * F.s * F.spread B cB) *
        Real.exp (-(6 * F.s) * F.δ cA cB) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  unfold covBudget
  rw [← hN, hR, hJ]
  linear_combination (|A.coefficient| * |B.coefficient| * 2 ^ 6 * 2 ^ 6 * N * F.KC ^ 12 *
    6 ^ 6 * F.KP ^ 6 * D) * hexp

end Field

end SigmaModel.RegularMapDecay
