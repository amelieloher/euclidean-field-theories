module

public import SigmaModel.Proofs.Lift.ResampleCoupled.PairBounds

/-! Restrict the initial resampled pair to level l, retaining the first-chord estimate
(L3823–L3829). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)] {H : HistorySetup n J X g b β A}

theorem initial_prefix (P : PairData H J le_rfl) (l : ℕ) (hl : l ≤ J)
    (S : Finset (X.Grp (0+l))) (hS : S.card ≤ 18) (d : ℝ)
    (hagree : ∀ᵐ v ∂P.law, ∀ x : X.Grp (0+l), x ∉ S →
      v.1 ⟨l,Nat.lt_succ_of_le hl⟩ (cast (congrArg X.Grp (Nat.zero_add l)) x) =
      v.2 ⟨l,Nat.lt_succ_of_le hl⟩ (cast (congrArg X.Grp (Nat.zero_add l)) x))
    (hΔ : Integrable (fun v => (maxChord (v.1 ⟨l,Nat.lt_succ_of_le hl⟩,
      v.2 ⟨l,Nat.lt_succ_of_le hl⟩) : ℝ)) P.law)
    (hmean : (∫ v, (maxChord (v.1 ⟨l,Nat.lt_succ_of_le hl⟩,
      v.2 ⟨l,Nat.lt_succ_of_le hl⟩) : ℝ) ∂P.law) ≤ d) :
    ∃ T : Finset (X.Grp l), T.card ≤ 18 ∧ (P.restrict l hl).supported T ∧
      (P.restrict l hl).expectedChord ≤ ENNReal.ofReal d := by
  classical
  let f : X.Grp (0+l) ≃ X.Grp l := Equiv.cast (congrArg X.Grp (Nat.zero_add l))
  let T := S.map f.toEmbedding
  have hT : T.card ≤ 18 := by simpa [T] using hS
  refine ⟨T,hT,?_,?_⟩
  · let F (v : X.LocHistory J n × X.LocHistory J n) :=
      (restrictHistory X hl v.1, restrictHistory X hl v.2)
    have hm : Measurable F := ((measurable_prefix X hl).comp measurable_fst).prodMk
      ((measurable_prefix X hl).comp measurable_snd)
    have hmeas : MeasurableSet {v : X.LocHistory l n × X.LocHistory l n |
        ∀ x ∉ T, (lastPair X l v).1 x = (lastPair X l v).2 x} := by
      rw [show {v : X.LocHistory l n × X.LocHistory l n |
        ∀ x ∉ T, (lastPair X l v).1 x = (lastPair X l v).2 x} =
        ⋂ x : X.Grp l, {v | x ∉ T → (lastPair X l v).1 x = (lastPair X l v).2 x}
        from by ext v; simp]
      refine MeasurableSet.iInter fun x => ?_
      by_cases hx : x ∈ T
      · simp [hx]
      · simp only [hx, not_false_eq_true, true_implies]
        exact measurableSet_eq_fun
          ((measurable_pi_apply x).comp (measurable_lastPair X _).fst)
          ((measurable_pi_apply x).comp (measurable_lastPair X _).snd)
    rw [PairData.supported, PairData.restrict_apply]
    change ∀ᵐ v ∂P.law.map F, _
    apply (ae_map_iff hm.aemeasurable hmeas).mpr
    filter_upwards [hagree] with v hv x hx
    have hxs : f.symm x ∉ S := by
      intro hxs
      apply hx
      exact Finset.mem_map.mpr ⟨f.symm x,hxs,f.apply_symm_apply x⟩
    have he := hv (f.symm x) hxs
    change v.1 ⟨l,Nat.lt_succ_of_le hl⟩ (f (f.symm x)) =
      v.2 ⟨l,Nat.lt_succ_of_le hl⟩ (f (f.symm x)) at he
    rw [f.apply_symm_apply] at he
    exact he
  · rw [PairData.expectedChord, PairData.restrict_apply]
    have hm : Measurable (fun v : X.LocHistory J n × X.LocHistory J n =>
        (restrictHistory X hl v.1, restrictHistory X hl v.2)) :=
      ((measurable_prefix X hl).comp measurable_fst).prodMk
        ((measurable_prefix X hl).comp measurable_snd)
    rw [lintegral_map PairData.chord_measurable hm]
    change (∫⁻ v, ENNReal.ofReal (maxChord (v.1 ⟨l,Nat.lt_succ_of_le hl⟩,
      v.2 ⟨l,Nat.lt_succ_of_le hl⟩) : ℝ) ∂P.law) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hΔ (Filter.Eventually.of_forall
      fun _ => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmean

end SigmaModel.ResampleCoupled
