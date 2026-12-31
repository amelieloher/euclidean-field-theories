module

public import SigmaModel.Proofs.Cal.TraceMass.Read
public import SigmaModel.Proofs.Cal.TraceMass.Mass
public import SigmaModel.Proofs.Hist.SelectedMarks.Proof

/-!
# `CalTraceMass.proof`, P2:L4626–4631

The probability of one record of t failed attempts. The marks of the record have density at most
`C ^ t` (`HistorySelectedMarks`), the supported data are split over the at most `2 ^ (t C)` sets
of omitted cutoffs, and each part is at most `exp (-b c₀ t) C ^ t` (`CalTraceMass.data_le`).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryPrefixEndpoints
open scoped ENNReal

namespace SigmaModel

/-- The entropy of the omitted cutoffs and the two factors `C ^ t` are absorbed by half of the
energy drop. -/
private theorem CalTraceMass.absorb {C c₀ b : ℝ} {K t : ℕ} (hC : 0 < C) (hc₀ : 0 < c₀)
    (hb : 2 * (2 * Real.log C + K * Real.log 2) / c₀ ≤ b) :
    C ^ t * (2 ^ (t * K) * (Real.exp (-(b * c₀ * t)) * C ^ t)) ≤
      Real.exp (-(c₀ / 2) * b * t) := by
  have h1 : C ^ t = Real.exp (t * Real.log C) := by
    rw [Real.exp_nat_mul, Real.exp_log hC]
  have h2 : (2 : ℝ) ^ (t * K) = Real.exp ((t * K : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_iff₀ hc₀] at hb
  have h3 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) t)
  push_cast
  linarith

theorem CalTraceMass.proof : CalTraceMass.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  refine ⟨c₀ / 2, max 1 (2 * (2 * Real.log C + ⌊C⌋₊ * Real.log 2) / c₀), by positivity,
    le_max_left _ _, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hr hs hom F t _ q
  have : NeZero n := ⟨by omega⟩
  by_cases hq : Function.Injective q
  swap
  · have : Cal.traceEvent d F q = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => hq (CalTraceMass.injective_of_mem hz)
    simp [this]
  have : ∀ k, Nonempty (d.rules k).Mark := nonempty_mark hr
  have := isProbability_markLaw hr q
  obtain ⟨-, hread, hlaw⟩ := HistorySelectedMarks.proof n hn C P c₀ cPath hC hc₀ hcPath
    R hR X Y J d hr hs t F q hq
  obtain ⟨U, hU, hrun, hmass⟩ := hom
  have hmap := law_le hr F q hread hlaw (Cal.traceEvent d F q)
    (fun z hz => (CalTraceMass.read_of_mem hr hz).1) (good d q) (measurableSet_good hr q)
    (readMarks q) rfl (fun z hz => (CalTraceMass.read_of_mem hr hz).2)
  have hΛ : Measurable (readMarks (d := d) (n := n) q) :=
    (measurable_fst.comp hread).prodMk ((measurable_decode q).comp (measurable_snd.comp hread))
  have hevent : d.runLaw F (Cal.traceEvent d F q) ≤
      ENNReal.ofReal (C ^ t) * (d.input.prod (markLaw d q)) (good d q) := by
    have h := hmap Set.univ
    rwa [Measure.map_apply hΛ MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ] at h
  let m : ℝ := Real.exp (-(d.b * c₀ * t)) * C ^ t
  have hsplit : good d q ⊆ ⋃ D ∈ (affected d q).powerset,
      good d q ∩ {p | omissions d q t p = D} := fun p hp =>
    Set.mem_iUnion₂.mpr ⟨_, Finset.mem_powerset.mpr (omissions_subset q t p), hp, rfl⟩
  have hgood : (d.input.prod (markLaw d q)) (good d q) ≤
      ENNReal.ofReal (2 ^ (t * ⌊C⌋₊) * m) := by
    have hpart : ∀ D ∈ (affected d q).powerset,
        (d.input.prod (markLaw d q)) (good d q ∩ {p | omissions d q t p = D}) ≤
          ENNReal.ofReal m := by
      intro D _
      refine (CalTraceMass.data_le hr q U hU hrun D _
        ((measurableSet_good hr q).inter (measurableSet_omissions hr q t D))
        fun p hp => hp).trans ?_
      exact mul_le_of_le_one_right' (hmass D)
    refine (measure_mono hsplit).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ hpart).trans ?_
    have hm : 0 ≤ m := mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg (zero_le_one.trans hC) _)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (card_affected hr q)) hm)
  have hC0 : 0 < C := one_pos.trans_le hC
  refine hevent.trans ((mul_le_mul_right hgood _).trans ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg hC0.le _)]
  exact ENNReal.ofReal_le_ofReal
    (CalTraceMass.absorb hC0 hc₀ ((le_max_right _ _).trans hb))

end SigmaModel
