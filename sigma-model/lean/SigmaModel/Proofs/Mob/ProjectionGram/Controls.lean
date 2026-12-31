module

public import SigmaModel.Proofs.Mob.ProjectionGram.Setup
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! Combine the four uniform tests in a common history, L5318–L5328. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

theorem history_controls {n L j : ℕ} [NeZero L] {t w : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {A β Pper U Cm Co Cc Ct : ℝ} {Ag b B : ℕ → ℝ} {q : ℝ≥0}
    (hn : 3 ≤ n) (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (had : (rectChain t w).IsAdmitted K.grid s A j)
    (hreg : ∀ i < j, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hBlarge : ∀ k ≤ j, 1 ≤ B k)
    (hwin : ∀ k ≤ j, MobRectWindow L s.N k (t 0) (w 0) (B k) Pper)
    (hU : Cm ≤ U ∧ Co ≤ U ∧ Cc ≤ U ∧ Ct ≤ U)
    (hm : ∀ k ≤ j, ∀ a : Site (t 0) (w 0),
      eLpNorm (fun Q : Config (Site (t 0) (w 0)) n =>
        mobMean (mobAmplitude n β (B k)) (square a (L^k)) Q -
          meanDir Q (square a (L^k))) (ENNReal.ofReal (4*(q:ℝ)))
        (torusLaw β (t 0) (w 0) n) ≤ ENNReal.ofReal (Cm / B k))
    (ho : ∀ k ≤ j, ∀ (T W : ℕ) [NeZero T] [NeZero W],
      MobRectWindow L s.N k (towerSide L T k 0) (towerSide L W k 0) (B k) Pper →
      let X := rectChain (towerSide L T k) (towerSide L W k)
      ∀ a : X.Grp k,
        let corner := (((L^k*a.1.val : ℕ) : ZMod (towerSide L T k 0)),
          ((L^k*a.2.val : ℕ) : ZMod (towerSide L W k 0)))
        eLpNorm (fun Q : X.LocHistory k n =>
          meanDir (Q 0) (square corner (L^k)) - (Q (Fin.last k) a : Amb n))
          (ENNReal.ofReal (4*(q:ℝ))) (X.locHistoryLaw K.grid b β k) ≤
            ENNReal.ofReal (Co / Real.sqrt (B k)))
    (hc : ∀ l h (hk : l+h ≤ j), (h : ℝ) ≤ 2 * B (l+h) ^ (2/3 : ℝ) →
      ∀ x : (rectChain t w).Grp l, eLpNorm
        (fun Q : (rectChain t w).LocHistory j n =>
          (Q ⟨l, by omega⟩ x : Amb n) -
          Q ⟨l+h, Nat.lt_succ_of_le hk⟩ ((rectChain t w).liftAncestor K.grid l h x))
        (ENNReal.ofReal (4*(q:ℝ))) ((rectChain t w).locHistoryLaw K.grid b β j) ≤
          ENNReal.ofReal (Cc * Real.sqrt (h / B (l+h))))
    (ht : ∀ l h (hk : l+h ≤ j), (h : ℝ) ≤ 2 * B (l+h) ^ (2/3 : ℝ) →
      ∀ y : (rectChain t w).Grp (l+h), eLpNorm
        (fun Q : (rectChain t w).LocHistory j n =>
          let S := Finset.univ.filter (fun x => (rectChain t w).liftAncestor K.grid l h x = y)
          let e : Amb n := Q ⟨l+h, Nat.lt_succ_of_le hk⟩ y
          let P := mobProjection e
          let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
            Matrix.vecMulVec (Q ⟨l, by omega⟩ x : Amb n) (Q ⟨l, by omega⟩ x : Amb n)
          P * M * P - ((1 - (B (l+h) / B l) ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P)
        (ENNReal.ofReal (4*(q:ℝ))) ((rectChain t w).locHistoryLaw K.grid b β j) ≤
          ENNReal.ofReal (Ct * (1+Real.log (B (l+h)))^2 / B (l+h))) :
    HistoryControls (n := n) (L := L) (t := t) (w := w) (g := K.grid)
      (b := b) (B := B) (β := β) (J := j) (4*q) U := by
  let X := rectChain t w
  let ν := X.locHistoryLaw (n := n) K.grid b β j
  have heP : ENNReal.ofReal (4*(q:ℝ)) = ((4*q : ℝ≥0):ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul]
    norm_num
  constructor
  · intro k hk a
    have hm' := hm k hk a
    let f (Q : Config (Site (t 0) (w 0)) n) :=
      mobMean (mobAmplitude n β (B k)) (square a (L^k)) Q - meanDir Q (square a (L^k))
    have hf : Measurable f := by
      unfold f mobMean
      have hs : Measurable (fun Q : Config (Site (t 0) (w 0)) n =>
          ∑ i ∈ square a (L^k), (Q i : Amb n)) :=
        Finset.measurable_sum _ fun i _ => continuous_subtype_val.measurable.comp
          (measurable_pi_apply i)
      exact ((measurable_const (a := (mobAmplitude n β (B k) *
        (square a (L^k)).card)⁻¹)).smul hs).sub (measurable_meanDir _)
    have hnorm := Tools.history_level_eLpNorm (β := β) hn had.compatible hreg
      (0 : Fin (j+1)) ((4*q : ℝ≥0):ℝ≥0∞) f hf.aestronglyMeasurable
    change eLpNorm (fun Q : X.LocHistory j n => f (Q 0)) _ ν = eLpNorm f _
      ((rectChain t w).locMarginal K.grid b β 0) at hnorm
    rw [LocReflectionProof.rectangular_marginal_zero t w K.grid b β (by omega : 0 < n)]
      at hnorm
    change eLpNorm (fun Q : X.LocHistory j n => f (Q 0)) _ ν ≤ _
    rw [hnorm, ← heP]
    exact hm'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      hU.1 (by linarith [hBlarge k hk])))
  · intro k hk y
    have had' : X.IsAdmitted (fun _ => ordinaryGrid φ L) s A j := by
      rwa [← hgrid]
    obtain ⟨hsides, _⟩ := CostAngleTensor.tower_prefix had' hk
    have hwin' : MobRectWindow L s.N k (towerSide L (t k) k 0)
        (towerSide L (w k) k 0) (B k) Pper := by
      rw [(hsides 0 (Nat.zero_le _)).1, (hsides 0 (Nat.zero_le _)).2]
      exact hwin k hk
    have ho' := ho k hk (t k) (w k) hwin'
    have hbound := observed_transport hn hk had.compatible hreg hsides
      ((4*q:ℝ≥0):ℝ≥0∞) (ENNReal.ofReal (Co / Real.sqrt (B k)))
      (fun a => by
        have hh := ho' a
        rw [heP] at hh
        exact hh) y
    exact hbound.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      hU.2.1 (Real.sqrt_nonneg _)))
  · intro l h hk hshort x
    have hc' := hc l h hk hshort x
    rw [heP] at hc'
    exact hc'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hU.2.2.1 (Real.sqrt_nonneg _)))
  · intro l h hk hshort y
    have ht' := ht l h hk hshort y
    rw [heP] at ht'
    exact ht'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU.2.2.2 (sq_nonneg _))
      (by linarith [hBlarge (l+h) hk])))

end SigmaModel.MobProjectionGramAux
