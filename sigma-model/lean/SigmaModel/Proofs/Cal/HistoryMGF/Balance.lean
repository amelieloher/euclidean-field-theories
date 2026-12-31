module

public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.InverseEnergy.Difference

/-! # The history covariance as an insertion integral (CalHistoryMGF, P2:L4758–4761) -/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace SigmaModel.CalHistoryMGF

open Hist Compact HistoryInverseEnergy

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {v : State X Y n}

theorem balanceContext (hd : HistBalance.Regular d) (hE : MeasurableSet E)
    (hprob : IsProbabilityMeasure (d.π E v)) (hrate : ∀ γ g, d.rate E v γ g ≤ 1) :
    Context d E v := by
  refine ⟨HistBalance.isFiniteMeasure_historyReference hd, hprob,
    HistBalance.ae_active hd hE, ⟨HistBalance.measurable_rate hd hE v, 1, ?_⟩,
    fun γ g h _ => HistBalance.rate_cocycle γ g h, ?_⟩
  · rintro ⟨γ, g⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (HistoryInverseEnergy.rate_nonneg γ g)]
    exact hrate γ g
  · intro f hf
    refine (lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_).trans
      (HistBalance.lintegral_balance hd hE v hf)
    unfold HistBalance.slotEval
    cases γ j <;> rfl

theorem covariance_eq_insertion
    (H : Context d E v) (hd : HistBalance.Regular d) (hE : MeasurableSet E)
    {F Q : d.Collection → ℝ} (hQ : BoundedMeasurable Q)
    {G : d.Collection → ℂ} (hG : d.inverseEquation E v (fun γ => (F γ : ℂ)) G) :
    (∫ γ, Q γ * (F γ - ∫ η, F η ∂d.π E v) ∂d.π E v) =
      ∫ γ, ∫ g, d.rate E v γ g *
        pairing (edgeDiff (fun η => (Q η : ℂ)) γ g) (edgeDiff G γ g)
          ∂wordMeasure d ∂d.π E v := by
  classical
  have := H.probability
  let q : d.Collection → ℂ := fun γ => Q γ
  let p (z : d.Collection × d.Word) := pairing (edgeDiff q z.1 z.2) (edgeDiff G z.1 z.2)
  have hq : BoundedMeasurable q := hQ.ofReal
  obtain ⟨K, hK, hGK⟩ := hG.2.1
  have hg : BoundedMeasurable G := ⟨hG.1, K, hGK⟩
  have hp : BoundedMeasurable p := (bounded_edgeDiff hq).pairing (bounded_edgeDiff hg)
  have hpair := (HistBalance.generator_balance (r := v) hd hE hG.1 hq.measurable
    ⟨K, hK, hGK⟩ (by
      obtain ⟨L, hL⟩ := hq.bound
      exact ⟨max L 0, le_max_right _ _, fun γ => (hL γ).trans (le_max_left _ _)⟩)).2.2.2
  have hl : (∫ γ, conj (q γ) * (-d.generator E v G γ) ∂d.π E v) =
      ((∫ γ, Q γ * (F γ - ∫ η, F η ∂d.π E v) ∂d.π E v : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (H.active.mono fun γ hγ => ?_)
    have hmean : (∫ η, (F η : ℂ) ∂d.π E v) = ((∫ η, F η ∂d.π E v : ℝ) : ℂ) :=
      integral_complex_ofReal
    dsimp only
    rw [hG.2.2.2.1 γ hγ, hmean]
    simp [q]
  let S (γ : d.Collection) := ∑ j ∈ members γ,
    conj (q γ - q (Collection.erase γ j)) * (G γ - G (Collection.erase γ j))
  let z (w : d.Collection × d.Word) := conj (edgeDiff q w.1 w.2) * edgeDiff G w.1 w.2
  have hz : BoundedMeasurable z := by
    have hq' := bounded_edgeDiff hq
    have hconj : BoundedMeasurable (fun w : d.Collection × d.Word => conj (edgeDiff q w.1 w.2)) :=
      ⟨Complex.continuous_conj.measurable.comp hq'.measurable,
        by simpa only [Complex.norm_conj] using hq'.bound⟩
    exact hconj.mul (bounded_edgeDiff hg)
  have hS : S =ᵐ[d.π E v] deletionSum z := by
    refine H.active.mono fun γ hγ => ?_
    rw [deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j hj
    cases he : γ j with
    | inl u => simp [members, he] at hj
    | inr g =>
      simp only [z, edgeDiff, HistBalance.insert_erase_of_valid hγ.2.1 he]
  have hreal (γ : d.Collection) : (deletionSum z γ).re = deletionSum p γ := by
    rw [deletionSum_eq_members, Complex.re_sum, deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j _
    cases γ j <;> rfl
  rw [hl, integral_congr_ae hS] at hpair
  have h := congrArg Complex.re hpair
  change ((∫ γ, Q γ * (F γ - ∫ η, F η ∂d.π E v) ∂d.π E v : ℝ) : ℂ).re =
    (∫ γ, deletionSum z γ ∂d.π E v).re at h
  have hre : (∫ γ, (deletionSum z γ).re ∂d.π E v) =
      (∫ γ, deletionSum z γ ∂d.π E v).re :=
    integral_re ((bounded_deletionSum hz).integrable _)
  rw [Complex.ofReal_re, ← hre] at h
  simp_rw [hreal] at h
  exact h.trans (palm_integral H hp)

end SigmaModel.CalHistoryMGF
