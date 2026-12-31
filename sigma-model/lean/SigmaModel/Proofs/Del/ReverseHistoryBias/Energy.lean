module

public import SigmaModel.Proofs.Del.ReverseHistoryBias.Covariance
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.InverseEnergy.Measure
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# The history covariance of a test with decaying deletion differences
(for `DelReverseHistoryBias`), P2:L3812–3823. If the reciprocally weighted squared deletion
differences of `h` decay in the distance of the history from `o`, the moment bound of the history
law gives a bound for the covariance of `h` with any bounded `F` by the deletion form of `F`,
with a factor which decays in the strength.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory Compact Hist
open scoped ENNReal

theorem histCov_le_of_decay : ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ r ∈ d.chart, ∀ h F : d.Collection → ℂ, Measurable h → Measurable F →
      boundedTest h → boundedTest F → ∀ (o : Site R R) (u : ℝ), 0 ≤ u → u ≤ α / 16 →
    ∀ K : ℝ, 0 ≤ K →
      (∀ᵐ γ ∂d.π ∅ r, ∀ j g, γ j = Sum.inr g →
        (spatialWeight d o u g)⁻¹ * ‖h γ - h (Collection.erase γ j)‖ ^ 2 ≤
          K * (Real.exp (setDiameter g.sites) *
            Real.exp (-α * setDistance {o} g.sites))) →
      ‖histCov (d.π ∅ r) h F‖ ^ 2 ≤
        K * B * Real.exp (-c * d.b) * d.form ∅ r (spatialWeight d o u) F := by
  classical
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₁, hb₁, hcov⟩ := cov_le_form n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B, c, b₂, hB, hc, _, hmom⟩ :=
    HistoryMoments.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP 1 le_rfl
  obtain ⟨S, hS, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hα
  refine ⟨4 * (S * B), c, max b₁ b₂, by positivity, hc, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hRules hSmooth hInc r hr h F hhm hFm hhb hFb o u hu huα
    K hK hdecay
  obtain ⟨-, -, -, -, -, hnormal⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP
    R hR X Y J d hRules hSmooth ∅ MeasurableSet.empty
  obtain ⟨-, -, hprob, hact⟩ := hnormal r hr
  -- the moment integrand at one site
  let w : Site R R → Shape J d.budget → ℝ := fun x s =>
    if x ∈ s.1.biUnion (fun j => (d.rules j).patch) then
      Real.exp (1 * ((s.count : ℝ) + setDiameter (s.1.biUnion fun j => (d.rules j).patch)))
    else 0
  have hw0 : ∀ x s, 0 ≤ w x s := by
    intro x s
    simp only [w]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have : Fintype (Shape J d.budget) := Fintype.ofFinite _
  let m : Site R R → d.Collection → ℝ := fun x => memberSum (d := d) (fun g _ _ => w x g.1)
  have hmi : ∀ x, Integrable (m x) (d.π ∅ r) := by
    intro x
    refine integrable_memberSum (d := d) (fun _ => ?_) (K := ∑ s, w x s)
      (Finset.sum_nonneg fun s _ => hw0 x s) (fun g _ _ => ?_) _
    · exact (HistoryInverseEnergy.measurable_shape_fun (d := d) (w x)).comp measurable_fst
    · rw [Real.norm_of_nonneg (hw0 _ _)]
      exact Finset.single_le_sum (fun s _ => hw0 x s) (Finset.mem_univ _)
  have hmB : ∀ x, ∫ γ, m x γ ∂d.π ∅ r ≤ B * Real.exp (-c * d.b) := by
    intro x
    refine le_trans (le_of_eq ?_) (hmom R hR X Y J d ((le_max_right _ _).trans hb) hRules
      hSmooth hInc ∅ MeasurableSet.empty r hr x)
    unfold StepData.moment
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only
    rw [Real.rpow_one]
    simp only [m]
    rw [← sum_members_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j with
    | inl _ => rfl
    | inr g => rfl
  set Φ : d.Collection → ℝ := fun γ =>
    K * ∑ x, Real.exp (-α * siteDist o x) * m x γ with hΦ
  have hΦi : Integrable Φ (d.π ∅ r) :=
    (integrable_finsetSum _ fun x _ => (hmi x).const_mul _).const_mul _
  have hle : ∀ᵐ γ ∂d.π ∅ r, memberSum (d := d) (fun g j γ => (spatialWeight d o u g)⁻¹ *
      ‖h γ - h (Collection.erase γ j)‖ ^ 2) γ ≤ Φ γ := by
    filter_upwards [hdecay, hact] with γ hγ ha
    have hΦγ : Φ γ = memberSum (d := d) (fun g _ _ =>
        K * ∑ x, Real.exp (-α * siteDist o x) * w x g.1) γ := by
      simp only [hΦ, m]
      unfold memberSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases γ j with
      | inl _ => simp
      | inr g => simp
    rw [hΦγ]
    unfold memberSum
    refine Finset.sum_le_sum fun j _ => ?_
    cases hj : γ j with
    | inl _ => exact le_rfl
    | inr g =>
      simp only [Sum.elim_inr]
      refine (hγ j g hj).trans (mul_le_mul_of_nonneg_left ?_ hK)
      obtain ⟨hhist, hfail, -⟩ := ha.2.1.1 j g hj
      have hne : g.sites.Nonempty := by
        obtain ⟨y, hy⟩ := (hRules.moving j).1
        exact ⟨y, Finset.mem_biUnion.2
          ⟨j, HistoryInverseEnergy.failure_mem_pending hhist hfail, (hRules.locality j).1 hy⟩⟩
      have hne' : (({o} : Finset (Site R R)) ×ˢ g.sites).Nonempty :=
        (Finset.singleton_nonempty o).product hne
      obtain ⟨⟨a, x⟩, hax, heq⟩ := Finset.exists_mem_eq_inf' hne' fun p => siteDist p.1 p.2
      obtain ⟨ha1, hx⟩ := Finset.mem_product.1 hax
      obtain rfl := Finset.mem_singleton.1 ha1
      have hdist : setDistance {a} g.sites = siteDist a x := by
        unfold setDistance
        rw [dite_eq_left hne']
        exact heq
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun x => Real.exp (-α * siteDist a x) * w x g.1)
        (fun y _ => mul_nonneg (Real.exp_pos _).le (hw0 _ _)) (Finset.mem_univ x))
      have hwx : w x g.1 = Real.exp (1 * ((g.1.count : ℝ) + setDiameter g.sites)) :=
        ite_eq_left hx
      rw [hdist, hwx, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      have : (0 : ℝ) ≤ (g.1.count : ℝ) := Nat.cast_nonneg _
      linarith
  have hΦM : ∫ γ, Φ γ ∂d.π ∅ r ≤ K * (S * (B * Real.exp (-c * d.b))) := by
    simp only [hΦ]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => (hmi x).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ hK
    calc ∑ x, ∫ γ, Real.exp (-α * siteDist o x) * m x γ ∂d.π ∅ r
        ≤ ∑ x, Real.exp (-α * siteDist o x) * (B * Real.exp (-c * d.b)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hmB x) (Real.exp_pos _).le
      _ = (∑ x, Real.exp (-α * siteDist o x)) * (B * Real.exp (-c * d.b)) := by
          rw [Finset.sum_mul]
      _ ≤ S * (B * Real.exp (-c * d.b)) :=
          mul_le_mul_of_nonneg_right (hsum R o) (by positivity)
  refine (hcov R hR X Y J d ((le_max_left _ _).trans hb) hRules hSmooth hInc r hr h F hhm hFm
    hhb hFb o u hu huα Φ hΦi hle _ (by positivity) hΦM).trans_eq ?_
  ring

end SigmaModel.DelReverseHistoryBias
