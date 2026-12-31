module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Lift.Twisted.FutureIntegral
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Cost.LiftOne.Algebra

/-! Conditional integration on histories for PointAdjointTelescope (L7543–L7557). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace SigmaModel.PointTelescope

noncomputable section

structure HistoryData (X : TorusChain) (n J : ℕ) where
  g : ℕ → StepGrid
  b : ℕ → ℝ
  β : ℝ
  C : ℕ → ℝ
  hn : 3 ≤ n
  compat : X.IsCompatible g J
  regular : ∀ k < J, (g k).IsRegular C ∧ 0 < b k

variable {X : TorusChain} {n J : ℕ} (S : HistoryData X n J)

abbrev HistoryData.μ := X.locHistoryLaw (n := n) S.g S.b S.β J

instance : IsProbabilityMeasure S.μ :=
  (LocHistoryMarginals.proof n S.hn S.g S.C S.b S.β J X S.compat S.regular).1

private theorem update_measurable (j : Fin (J+1)) :
    Measurable (fun z : X.LocHistory J n × Config (X.Grp j) n =>
      Function.update z.1 j z.2) := by
  classical
  apply Measurable.of_eval
  intro k
  by_cases h : k = j
  · subst k
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (fun z : X.LocHistory J n × Config (X.Grp j) n => z.2))
  · simpa only [Function.update_of_ne h, Function.comp_def] using
      ((measurable_pi_apply k).comp measurable_fst :
        Measurable (fun z : X.LocHistory J n × Config (X.Grp j) n => z.1 k))

private theorem future_update_nonterminal (i : Fin J) (F : X.LocHistory J n → ℝ)
    (hF : X.IsLocFuture i.val F) (hI : Integrable F S.μ) :
    (∫ q, F q ∂S.μ) =
      ∫ q, (∫ v, F (Function.update q i.castSucc v) ∂X.locBelow S.g S.b S.β i
        (q i.succ)) ∂S.μ := by
  classical
  let k := i.castSucc
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif
    (lt_of_lt_of_le (by decide : 0 < 3) S.hn)
  let s := Classical.choice (nonempty_of_isProbabilityMeasure (sphUnif n))
  let clear (q : X.LocHistory J n) : X.LocHistory J n :=
    fun j => if k < j then q j else fun _ => s
  have hc : X.IsLocFuture (i.val+1) clear := by
    constructor
    · apply Measurable.of_eval
      intro j
      by_cases h : k < j
      · simpa only [clear, ite_eq_left h] using (measurable_pi_apply j :
          Measurable (fun q : X.LocHistory J n => q j))
      · simp only [clear, ite_eq_right h]
        exact measurable_const
    · intro q p e
      funext j
      by_cases h : k < j
      · simp only [clear, ite_eq_left h]
        exact e j (by exact h)
      · simp [clear, h]
  have he (q : X.LocHistory J n) (v : Config (X.Grp k) n) :
      F (Function.update (clear q) k v) = F (Function.update q k v) := by
    apply hF.2
    intro j hj
    by_cases e : j = k
    · subst j
      simp
    · have h : k < j := lt_of_le_of_ne hj (Ne.symm e)
      simp [Function.update_of_ne e, clear, h]
  let H (q : X.LocHistory J n) (v : Config (X.Grp i) n)
      (_ : Config (X.Grp (i.val+1)) n) := F (Function.update q i.castSucc v)
  have hH : Measurable (fun z : X.LocHistory J n ×
      (Config (X.Grp i) n × Config (X.Grp (i.val+1)) n) => H z.1 z.2.1 z.2.2) :=
    hF.1.comp ((update_measurable i.castSucc).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have e (q : X.LocHistory J n) : H (clear q) (q i.castSucc) (q i.succ) = F q := by
    change F (Function.update (clear q) k (q k)) = F q
    rw [he, Function.update_eq_self]
  have heq := LiftTwisted.future_integral S.hn X S.g S.C S.b S.β S.compat S.regular i
    clear hc H hH (hI.congr (ae_of_all _ fun q => (e q).symm))
  simp_rw [e] at heq
  rw [heq]
  apply integral_congr_ae
  filter_upwards [] with q
  exact integral_congr_ae (ae_of_all _ fun v => he q v)

private theorem future_update_terminal (F : X.LocHistory J n → ℝ)
    (hF : X.IsLocFuture J F) :
    (∫ q, F q ∂S.μ) =
      ∫ q, (∫ v, F (Function.update q (Fin.last J) v)
        ∂X.locMarginal S.g S.b S.β J) ∂S.μ := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif
    (lt_of_lt_of_le (by decide : 0 < 3) S.hn)
  let s := Classical.choice (nonempty_of_isProbabilityMeasure (sphUnif n))
  let T := fun v : Config (X.Grp J) n => F (Function.update (fun _ _ => s) (Fin.last J) v)
  have hT : Measurable T := hF.1.comp ((update_measurable (Fin.last J)).comp
    (measurable_const.prodMk measurable_id))
  have e (q : X.LocHistory J n) (v : Config (X.Grp J) n) :
      F (Function.update q (Fin.last J) v) = T v := by
    apply hF.2
    intro j hj
    have hj' : j = Fin.last J := Fin.ext (by
      change J ≤ j.val at hj
      have := j.isLt
      simp only [Fin.val_last]
      omega)
    subst j
    simp
  have e' (q : X.LocHistory J n) : F q = T (q (Fin.last J)) := by
    rw [← e, Function.update_eq_self]
  calc
    _ = ∫ q, T (q (Fin.last J)) ∂S.μ :=
      integral_congr_ae (ae_of_all _ e')
    _ = ∫ v, T v ∂X.locMarginal S.g S.b S.β J := by
      have hm := Tools.history_level_measurePreserving (n := n) (β := S.β)
        S.hn S.compat S.regular (Fin.last J)
      have em : S.μ.map (fun q : X.LocHistory J n => q (Fin.last J)) =
          X.locMarginal S.g S.b S.β J := hm.map_eq
      rw [← em]
      exact (integral_map hm.measurable.aemeasurable hT.aestronglyMeasurable).symm
    _ = _ := by simp_rw [e]; simp

/-- Disintegrate a future-measurable scalar against the input law,
including at the terminal level. -/
theorem future_update_integral (k : Fin (J+1)) (F : X.LocHistory J n → ℝ)
    (hF : X.IsLocFuture k.val F) (hI : Integrable F S.μ) :
    (∫ q, F q ∂S.μ) =
      ∫ q, (∫ v, F (Function.update q k v) ∂pointInputLaw X S.g S.b S.β k q) ∂S.μ := by
  by_cases hk : k.val < J
  · let i : Fin J := ⟨k, hk⟩
    have hi : i.castSucc = k := Fin.ext rfl
    have h := future_update_nonterminal S i F hF hI
    rw [h]
    simp only [pointInputLaw, dite_eq_left hk]
    rfl
  · have e : k = Fin.last J := Fin.eq_last_of_not_lt hk
    subst k
    simpa only [pointInputLaw, Fin.val_last, lt_irrefl, dite_false] using
      future_update_terminal S F hF

/-- A bounded continuous multiplier preserves integrability on a compact domain. -/
theorem integrable_mul_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Continuous g) :
    Integrable (fun q => f q * g q) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.mul_bdd hg.measurable.aestronglyMeasurable (ae_of_all _ fun q => hC q trivial)

theorem future_mul {k : ℕ} {F G : X.LocHistory J n → ℝ}
    (hF : X.IsLocFuture k F) (hG : X.IsLocFuture k G) :
    X.IsLocFuture k (fun q => F q * G q) :=
  ⟨hF.1.mul hG.1, fun q p e => by
    change F q * G q = F p * G p
    rw [hF.2 e, hG.2 e]⟩

theorem future_read (i : Fin (J+1)) {k : ℕ} (hk : k ≤ i.val)
    {F : Config (X.Grp i) n → ℝ} (hF : Measurable F) :
    X.IsLocFuture k (fun q : X.LocHistory J n => F (q i)) :=
  ⟨hF.comp (measurable_pi_apply i), fun _ _ e => congrArg F (e i hk)⟩

theorem future_mono {k l : ℕ} {E : Type*} [MeasurableSpace E]
    {F : X.LocHistory J n → E} (hF : X.IsLocFuture l F) (h : k ≤ l) :
    X.IsLocFuture k F :=
  ⟨hF.1, fun _ _ e => hF.2 fun j hj => e j (h.trans hj)⟩

/-- A test at the first level can be propagated through a conditional expectation
while retaining any integrable multiplier measurable in the future. -/
theorem reverse_average_mul (i : Fin J) (W : X.LocHistory J n → ℝ)
    (hW : X.IsLocFuture (i.val+1) W) (hiW : Integrable W S.μ)
    (F : Config (X.Grp i) n → ℝ) (hF : Continuous F)
    (G : Config (X.Grp (i.val+1)) n → ℝ)
    (hG : ∀ v, G v = ∫ q, F q ∂X.locBelow S.g S.b S.β i v) :
    (∫ q, W q * F (q i.castSucc) ∂S.μ) =
      ∫ q, W q * G (q i.succ) ∂S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let H (w : ℝ) (q : Config (X.Grp i) n) (_ : Config (X.Grp (i.val+1)) n) := w * F q
  have hH : Measurable (fun z : ℝ × (Config (X.Grp i) n ×
      Config (X.Grp (i.val+1)) n) => H z.1 z.2.1 z.2.2) :=
    measurable_fst.mul (hF.measurable.comp (measurable_fst.comp measurable_snd))
  have hi := integrable_mul_continuous hiW (hF.comp (continuous_apply i.castSucc))
  rw [LiftTwisted.future_integral S.hn X S.g S.C S.b S.β S.compat S.regular i W hW H hH hi]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [H, integral_const_mul, hG]

/-- Pair a forward average against a bounded continuous microscopic test. -/
theorem hat_pair (W : X.LocHistory J n → ℝ) (hW : Measurable W)
    (hiW : Integrable W S.μ) (F : Config (X.Grp 0) n → ℝ) (hF : Continuous F) :
    (∫ q, X.liftHat S.g S.b W q * F q ∂X.locMarginal S.g S.b S.β 0) =
      ∫ q, W q * F (q 0) ∂S.μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨κ, hκ, eκ, hm⟩ := Tools.liftFutureLaw_kernel (J := J) (n := n)
    X S.g S.b S.C (by have := S.hn; omega) S.β S.regular
  let : IsMarkovKernel κ := hκ
  let ν := X.locMarginal (n := n) S.g S.b S.β 0
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n S.hn S.g S.C S.b S.β J X S.compat S.regular).2 0 |>.2.2.1
  let e (p : Config (X.Grp 0) n ×
      (∀ j : Fin J, Config (X.Grp (j.val+1)) n)) : X.LocHistory J n := Fin.cases p.1 p.2
  have he : Measurable e := by
    apply Measurable.of_eval
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hmap : (ν ⊗ₘ κ).map e = S.μ := hm
  let Q (q : X.LocHistory J n) := W q * F (q 0)
  have hQ : Measurable Q := hW.mul (hF.measurable.comp (measurable_pi_apply 0))
  have hQi : Integrable Q S.μ :=
    integrable_mul_continuous hiW (hF.comp (continuous_apply 0))
  have hQi' : Integrable (Q ∘ e) (ν ⊗ₘ κ) := by
    rw [← hmap] at hQi
    exact (integrable_map_measure hQ.aestronglyMeasurable he.aemeasurable).mp hQi
  calc
    _ = ∫ q, (∫ v, (Q ∘ e) (q,v) ∂κ q) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with q
      change X.liftHat S.g S.b W q * F q =
        ∫ v, W (Fin.cases q v) * F q ∂κ q
      rw [eκ, integral_mul_const]
      rfl
    _ = ∫ p, (Q ∘ e) p ∂ν ⊗ₘ κ := (Measure.integral_compProd hQi').symm
    _ = _ := by
      change (∫ p, Q (e p) ∂ν ⊗ₘ κ) = ∫ q, Q q ∂S.μ
      rw [← integral_map he.aemeasurable hQ.aestronglyMeasurable, hmap]

end
end SigmaModel.PointTelescope
