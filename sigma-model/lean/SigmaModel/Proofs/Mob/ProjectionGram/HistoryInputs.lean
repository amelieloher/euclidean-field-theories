module

public import SigmaModel.Proofs.Mob.ProjectionGram.LocalInputs
public import SigmaModel.Proofs.Loc.History.Translation

/-! Moment input on a common rectangular history, L5282–L5321. -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {n L J : ℕ} [NeZero L]
variable {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
variable {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}

local notation "Ω" => TorusChain.LocHistory (rectChain t w) J n
local notation "ν" => TorusChain.locHistoryLaw (n := n) (rectChain t w) g b β J

/-- All observed and microscopic tests in the same history law. -/
structure HistoryControls (q : ℝ≥0) (C : ℝ) : Prop where
  mean : ∀ k ≤ J, ∀ a : Site (t 0) (w 0),
    eLpNorm (fun Q : Ω => mobMean (mobAmplitude n β (B k)) (square a (L^k)) (Q 0) -
      meanDir (Q 0) (square a (L^k))) (q : ℝ≥0∞) ν ≤ ENNReal.ofReal (C / B k)
  observed : ∀ k (hk : k ≤ J), ∀ a : Site (t k) (w k),
    eLpNorm (fun Q : Ω =>
      meanDir (Q 0) (square (((L^k*a.1.val : ℕ) : ZMod (t 0)),
        ((L^k*a.2.val : ℕ) : ZMod (w 0))) (L^k)) -
      (Q ⟨k, Nat.lt_succ_of_le hk⟩ a : Amb n)) (q : ℝ≥0∞) ν ≤
        ENNReal.ofReal (C / Real.sqrt (B k))
  chord : ∀ l h (hk : l+h ≤ J), (h : ℝ) ≤ 2 * B (l+h) ^ (2/3 : ℝ) →
    ∀ x : (rectChain t w).Grp l, eLpNorm (fun Q : Ω =>
      (Q ⟨l, by omega⟩ x : Amb n) -
      Q ⟨l+h, Nat.lt_succ_of_le hk⟩ ((rectChain t w).liftAncestor g l h x))
      (q : ℝ≥0∞) ν ≤ ENNReal.ofReal (C * Real.sqrt (h / B (l+h)))
  tensor : ∀ l h (hk : l+h ≤ J), (h : ℝ) ≤ 2 * B (l+h) ^ (2/3 : ℝ) →
    ∀ y : (rectChain t w).Grp (l+h), eLpNorm (fun Q : Ω =>
      let S := Finset.univ.filter (fun x => (rectChain t w).liftAncestor g l h x = y)
      let e : Amb n := Q ⟨l+h, Nat.lt_succ_of_le hk⟩ y
      let P := mobProjection e
      let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        vecMulVec (Q ⟨l, by omega⟩ x : Amb n) (Q ⟨l, by omega⟩ x : Amb n)
      P * M * P - ((1 - (B (l+h) / B l) ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P)
      (q : ℝ≥0∞) ν ≤ ENNReal.ofReal (C * (1+Real.log (B (l+h)))^2 / B (l+h))

private theorem lower_lp {Ω' F : Type} [MeasurableSpace Ω'] [NormedAddCommGroup F]
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {q r : ℝ≥0} (hqr : r ≤ q)
    {f : Ω' → F} (hf : StronglyMeasurable f) {C D : ℝ}
    (h : eLpNorm f (q : ℝ≥0∞) μ ≤ ENNReal.ofReal C) (hCD : C ≤ D) :
    SpinLpLe μ r f D :=
  ⟨hf, (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hqr)).trans
    (h.trans (ENNReal.ofReal_le_ofReal hCD))⟩

section Raw

variable {φ : ℝ → ℝ} {q : ℝ≥0} {C : ℝ}
variable (HC : HistoryControls (n := n) (L := L) (t := t) (w := w)
  (g := g) (b := b) (B := B) (β := β) (J := J) (4*q) C)

include HC in
omit [NeZero L] in
theorem raw_history_data {l h : ℕ} (hL : 0 < L) (_hn : 3 ≤ n) (hk : l+h ≤ J)
    (hg : g = fun _ => ordinaryGrid φ L) (hX : (rectChain t w).IsCompatible g J)
    [IsProbabilityMeasure (ν : Measure Ω)]
    (hC : 0 ≤ C) (hb : 1 ≤ B (l+h)) (hbl : B (l+h) ≤ B l) (hβ : 0 < β)
    (htl : L^h ≤ t l) (hwl : L^h ≤ w l)
    (ht : L^(l+h) ≤ t 0) (hw : L^(l+h) ≤ w 0)
    (hshort : (h : ℝ) ≤ 2 * B (l+h) ^ (2/3 : ℝ))
    (hα : 1/2 ≤ B (l+h) / B l)
    (hα' : 1 - B (l+h) / B l ≤ C * mobEpsilon (B (l+h)))
    (hlog : (1 + Real.log (B (l+h)))^2 / B (l+h) ≤ 4 * mobEpsilon (B (l+h))^2) :
    let d := L^h
    let e (Q : Ω) := cellDir (L := L) (l+h) 0 (Q 0)
    let v (i : MobOffset d) (Q : Ω) := cellDir (L := L) l (childCorner (L := L) l 0 i) (Q 0)
    let u (Q : Ω) := Q ⟨l+h, Nat.lt_succ_of_le hk⟩ 0
    let z (i : MobOffset d) (Q : Ω) := Q ⟨l, by omega⟩
      ((i.1.val : ZMod (t l)), (i.2.val : ZMod (w l)))
    let A (Q : Ω) := mobMean (mobAmplitude n β (B (l+h))) (square 0 (L^(l+h))) (Q 0)
    let Y (i : MobOffset d) (Q : Ω) :=
      mobMean (mobAmplitude n β (B l)) (square (childCorner (L := L) l 0 i) (L^l)) (Q 0)
    RawAngleData (μ := ν) n q (B (l+h) / B l) (mobEpsilon (B (l+h))) (4*C)
      e v u z A Y := by
  intro d e v u z A Y
  have hb' : 0 < B (l+h) := by linarith
  have hbl' : 0 < B l := hb'.trans_le hbl
  have heps := epsilon_pos hb'
  have hq1 : q ≤ 4*q := le_mul_of_one_le_left zero_le (by norm_num)
  have hq2 : 2*q ≤ 4*q := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hq4 : 2*(2*q) ≤ 4*q := le_of_eq (by ring)
  have heps' : mobEpsilon (B (l+h)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have hle : L^l ≤ L^(l+h) := by
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hside : L^(l+h) = L^l*d := by rw [pow_add]
  have hm (S : Finset (Site (t 0) (w 0))) (a : ℝ) :
      Measurable (fun Q : Ω => mobMean a S (Q 0)) := by
    unfold mobMean
    have hm0 : Measurable (fun Q : Ω => Q (0 : Fin (J+1))) := measurable_pi_apply _
    have hs : Measurable (fun Q : Ω => ∑ i ∈ S, (Q 0 i : Amb n)) :=
      Finset.measurable_sum _ fun i _ => continuous_subtype_val.measurable.comp
        ((measurable_pi_apply i).comp hm0)
    exact (measurable_const (a := (a * S.card)⁻¹)).smul hs
  have heM : Measurable e := (measurable_cellDir _ _).comp (measurable_pi_apply _)
  have hvM (i : MobOffset d) : Measurable (v i) :=
    (measurable_cellDir _ _).comp (measurable_pi_apply _)
  have huM : Measurable u := (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hzM (i : MobOffset d) : Measurable (z i) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have huV : Measurable (fun Q => (u Q : Amb n)) := continuous_subtype_val.measurable.comp huM
  have hzV (i : MobOffset d) : Measurable (fun Q => (z i Q : Amb n)) :=
    continuous_subtype_val.measurable.comp (hzM i)
  have hαle : B (l+h)/B l ≤ 1 := (div_le_one hbl').mpr hbl
  refine ⟨hα, hαle, hα'.trans (by gcongr; linarith), heps, heps', by positivity,
    fun Q => cellDir_cases _ _ _, fun _ Q => cellDir_cases _ _ _, heM, hvM, huM, hzM,
    hm _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    have hA : 0 < mobAmplitude n β (B (l+h)) := Real.rpow_pos_of_pos (div_pos hb' hβ) _
    have hY : 0 < mobAmplitude n β (B l) := Real.rpow_pos_of_pos (div_pos hbl' hβ) _
    have hnested := MobMeanNested.proof n (t 0) (w 0) (L^l) d (pow_pos hL _)
      (pow_pos hL _) (Or.inr (hside ▸ ht)) (Or.inr (hside ▸ hw))
      0 _ _ hY hA (Q 0)
    have hratio : mobAmplitude n β (B (l+h)) / mobAmplitude n β (B l) =
        (B (l+h)/B l)^spinNu n 1 := by
      unfold mobAmplitude spinAmplitude
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    unfold mobAverage at hnested
    rw [← hside, hratio] at hnested
    simp only [A, Y, childCorner, d, Nat.cast_mul, Nat.cast_pow, zero_add,
      Fintype.card_prod, Fintype.card_fin]
    simp only [d, pow_two, Nat.cast_mul, Nat.cast_pow] at hnested
    convert hnested using 1
    · simp only [zero_add]
      rfl
    · rfl
  · have htensor := HC.tensor l h hk hshort 0
    have hfib (Q : Ω) := fibre_zero_average hL (hg ▸ hX) hk htl hwl
      (fun a => vecMulVec (Q ⟨l, by omega⟩ a : Amb n) (Q ⟨l, by omega⟩ a : Amb n))
    have hf' : Measurable (fun Q : Ω =>
        mobProjection (u Q : Amb n) *
          ((Fintype.card (MobOffset d) : ℝ)⁻¹ • ∑ i, vecMulVec (z i Q : Amb n) (z i Q : Amb n)) *
          mobProjection (u Q : Amb n) -
        ((1 - (B (l+h)/B l)^((n:ℝ)/((n:ℝ)-2)))/n) • mobProjection (u Q : Amb n)) := by
      have hP := measurable_projection.comp huV
      have hsum : Measurable (fun Q : Ω =>
          ∑ i : MobOffset d, vecMulVec (z i Q : Amb n) (z i Q : Amb n)) := by
        apply Finset.measurable_sum
        intro i _
        exact (by fun_prop : Continuous (fun x : Amb n =>
          vecMulVec (x : Fin n → ℝ) x)).measurable.comp
          (hzV i)
      exact ((hP.mul ((measurable_const (a := (Fintype.card (MobOffset d) : ℝ)⁻¹)).smul
        hsum)).mul hP).sub
        ((measurable_const (a := ((1 - (B (l+h)/B l)^((n:ℝ)/((n:ℝ)-2)))/n))).smul hP)
    refine lower_lp (μ := ν) hq1 hf'.stronglyMeasurable
      (C := C*(1+Real.log (B (l+h)))^2/B (l+h)) ?_ ?_
    · convert htensor using 1
      congr 1
      funext Q
      dsimp only [u, z]
      rw [hg, hfib]
    · rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hlog hC]
  · have hmean := HC.mean (l+h) hk 0
    refine lower_lp (μ := ν) hq1 ((hm _ _).sub heM).stronglyMeasurable (C := C/B (l+h)) ?_ ?_
    · convert hmean using 1
      congr 1
      funext Q
      dsimp only [A, e, Pi.sub_apply]
      exact congrArg (fun U => A Q - U) (cellDir_eq (L := L) ht hw 0 (Q 0))
    · rw [epsilon_cube hb']
      rw [div_eq_mul_inv]
      gcongr
      linarith
  · intro i
    have hmean := HC.mean l (by omega) (childCorner (L := L) l 0 i)
    refine lower_lp (μ := ν) hq1 ((hm _ _).sub (hvM i)).stronglyMeasurable (C := C/B l) ?_ ?_
    · convert hmean using 1
      congr 1
      funext Q
      dsimp only [Y, v, Pi.sub_apply]
      exact congrArg (fun U => Y i Q - U)
        (cellDir_eq (L := L) (hle.trans ht) (hle.trans hw) _ (Q 0))
    · rw [epsilon_cube hb']
      calc
        _ ≤ C / B (l+h) := div_le_div_of_nonneg_left hC hb' hbl
        _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; linarith
  · have hh := HC.observed (l+h) hk 0
    refine lower_lp (μ := ν) hq2 (heM.sub huV).stronglyMeasurable (C := C/Real.sqrt (B (l+h))) ?_ ?_
    · convert hh using 1
      congr 1
      funext Q
      dsimp only [e, u, Pi.sub_apply]
      have hd := cellDir_eq (L := L) ht hw 0 (Q 0)
      have hc : (((L ^ (l+h) * (0 : Site (t (l+h)) (w (l+h))).1.val : ℕ) : ZMod (t 0)),
          ((L ^ (l+h) * (0 : Site (t (l+h)) (w (l+h))).2.val : ℕ) : ZMod (w 0))) =
          (0 : Site (t 0) (w 0)) := by simp
      exact congrArg (fun U => U - (u Q : Amb n))
        (hd.trans (congrArg (fun a => meanDir (Q 0) (square a (L^(l+h)))) hc.symm))
    · rw [mul_assoc, epsilon_noise hb', div_eq_mul_inv]
      gcongr
      linarith
  · intro i
    let j : Site (t l) (w l) := ((i.1.val : ZMod (t l)), (i.2.val : ZMod (w l)))
    have hh := HC.observed l (by omega) j
    refine lower_lp (μ := ν) hq2 ((hvM i).sub (hzV i)).stronglyMeasurable
      (C := C/Real.sqrt (B l)) ?_ ?_
    · convert hh using 1
      congr 1
      funext Q
      dsimp only [v, z, Pi.sub_apply]
      have hd := cellDir_eq (L := L) (hle.trans ht) (hle.trans hw)
        (childCorner (L := L) l (0 : Site (t 0) (w 0)) i) (Q 0)
      have hc : childCorner (L := L) l (0 : Site (t 0) (w 0)) i =
          (((L^l*j.1.val : ℕ) : ZMod (t 0)), ((L^l*j.2.val : ℕ) : ZMod (w 0))) := by
        simp [j, childCorner, ZMod.val_natCast_of_lt (i.1.isLt.trans_le htl),
          ZMod.val_natCast_of_lt (i.2.isLt.trans_le hwl)]
      exact congrArg (fun U => U - (z i Q : Amb n))
        (hd.trans (congrArg (fun a => meanDir (Q 0) (square a (L^l))) hc))
    · rw [mul_assoc, epsilon_noise hb']
      calc
        _ ≤ C / Real.sqrt (B (l+h)) :=
          div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hb') (Real.sqrt_le_sqrt hbl)
        _ ≤ _ := by rw [div_eq_mul_inv]; gcongr; linarith
  · intro i
    have hh := HC.chord l h hk hshort ((i.1.val : ZMod (t l)), (i.2.val : ZMod (w l)))
    rw [hg] at hh
    rw [offset_ancestor hL (hg ▸ hX) hk, ← hg] at hh
    refine lower_lp (μ := ν) hq2 ((hzV i).sub huV).stronglyMeasurable
      (C := C*Real.sqrt (h/B (l+h))) ?_ ?_
    · exact hh
    · have hratio : (h:ℝ) / B (l+h) ≤ 2*mobEpsilon (B (l+h)) := by
        apply (div_le_iff₀ hb').mpr
        nlinarith [epsilon_mul hb']
      have hsqrt := Real.sqrt_le_sqrt hratio
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hsqrt
      have htwo : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ C * (Real.sqrt 2 * Real.sqrt (mobEpsilon (B (l+h)))) :=
          mul_le_mul_of_nonneg_left hsqrt hC
        _ ≤ C * (2 * Real.sqrt (mobEpsilon (B (l+h)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (by positivity)) hC
        _ ≤ _ := by nlinarith [mul_nonneg hC (Real.sqrt_nonneg (mobEpsilon (B (l+h))))]
  · intro i
    have hh := HC.chord l h hk hshort ((i.1.val : ZMod (t l)), (i.2.val : ZMod (w l)))
    rw [hg] at hh
    rw [offset_ancestor hL (hg ▸ hX) hk, ← hg] at hh
    refine lower_lp (μ := ν) hq4 ((hzV i).sub huV).stronglyMeasurable
      (C := C*Real.sqrt (h/B (l+h))) ?_ ?_
    · exact hh
    · have hratio : (h:ℝ) / B (l+h) ≤ 2*mobEpsilon (B (l+h)) := by
        apply (div_le_iff₀ hb').mpr
        nlinarith [epsilon_mul hb']
      have hsqrt := Real.sqrt_le_sqrt hratio
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hsqrt
      have htwo : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ C * (Real.sqrt 2 * Real.sqrt (mobEpsilon (B (l+h)))) :=
          mul_le_mul_of_nonneg_left hsqrt hC
        _ ≤ C * (2 * Real.sqrt (mobEpsilon (B (l+h)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (by positivity)) hC
        _ ≤ _ := by nlinarith [mul_nonneg hC (Real.sqrt_nonneg (mobEpsilon (B (l+h))))]

end Raw

end

end SigmaModel.MobProjectionGramAux






