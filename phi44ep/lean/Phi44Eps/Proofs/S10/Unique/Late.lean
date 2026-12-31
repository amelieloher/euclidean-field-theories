module

public import Phi44Eps.Proofs.S10.Unique.Mean
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S10.Unique.Barrier
import Phi44Eps.Proofs.S10.Unique.Compare
import Phi44Eps.Proofs.S10.Unique.Critical
import Phi44Eps.Proofs.S10.Unique.Moments
import Phi44Eps.Proofs.S10.Unique.Window

/-!
# Late laws converge to the fixed point

Paper `paper/phi44eps.tex`, lines 3518–3536, Steps 1 and 2 of the proof of Proposition 10.1. `IsGood ε l g lam N` collects what the later steps use of a family of laws along a filter: the laws exist, `N → ∞`, the functionals, the masses and the couplings
converge to those of the fixed point, and all moments of the measures `μ_{n,N}` are bounded. By Step 1 (`exists_window`) and the Cauchy property of the critical law (`exists_critical_cauchy`), the sequences of Proposition 10.1 and the critical laws
with any coupling have these properties (`exists_good`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

/-- A family of laws along the filter `l` that converges to the fixed point. -/
structure IsGood (ε : ℝ) {κ : Type*} (l : Filter κ) (g : κ → ℝ≥0∞) (lam N : κ → ℝ) : Prop where
  law : ∀ᶠ k in l, IsLaw ε (g k) (lam k) (N k)
  length : Tendsto N l atTop
  functional : ∀ q : Space → ℝ, IsCc q → Tendsto (fun k => runningW ε (g k) (lam k) (N k) q) l (𝓝 (fixedW ε q))
  mass : Tendsto (fun k => runningMass ε (g k) (lam k) (N k)) l (𝓝 (fixedMass ε))
  coupling : Tendsto (fun k => runningCoupling ε (g k) (lam k) (N k)) l (𝓝 (fixedCoupling ε))
  moment : ∀ n k : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ᶠ j in l, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂runningShape ε (g j) (lam j) (N j) n ≤ ENNReal.ofReal C

private theorem mass_le_lawDistance {ε : ℝ} {g g' : ℝ≥0∞} {lam lam' R R' D : ℝ} (hD : 0 ≤ D)
    (h : lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' ≤ ENNReal.ofReal D) : |runningMass ε g lam R - runningMass ε g' lam' R'| ≤ D := by
  refine (ENNReal.ofReal_le_ofReal_iff hD).1 (le_trans ?_ h)
  unfold lawDistance
  exact (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)))

/-- What is used of the critical law with `g = 1`, for a fixed `ε`: it is a law with a bounded `χ̄`, and it is Cauchy in the length. -/
private structure Reference (ε X r : ℝ) : Prop where
  law : ∀ R : ℝ, r ≤ R → IsLaw ε 1 (criticalMass ε 1) R ∧ scaledChi ε 1 (criticalMass ε 1) R ≤ X
  cauchy : ∀ δ > (0 : ℝ), ∃ L : ℝ, 1 ≤ L ∧ ∀ R R' : ℝ, L ≤ R → L ≤ R' →
      lawDistance ε (LinearIsometryEquiv.refl ℝ Space) 1 (criticalMass ε 1) R 1 (criticalMass ε 1) R' ≤ ENNReal.ofReal δ ∧
      |runningCoupling ε 1 (criticalMass ε 1) R - runningCoupling ε 1 (criticalMass ε 1) R'| ≤ δ

private theorem tendsto_lim {F : ℝ → ℝ} (h : ∀ δ > (0 : ℝ), ∃ L : ℝ, ∀ R R' : ℝ, L ≤ R → L ≤ R' → |F R - F R'| ≤ δ) : Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun δ hδ => ?_))
  obtain ⟨L, hL⟩ := h (δ / 2) (by positivity)
  exact ⟨L, fun R hR R' hR' => ((Real.dist_eq _ _).trans_le (hL R R' hR hR')).trans_lt (by linarith)⟩

private theorem Reference.functional {ε X r : ℝ} (H : Reference ε X r) {q : Space → ℝ} (hq : IsCc q) :
    Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) R q) atTop (𝓝 (fixedW ε q)) := by
  refine tendsto_lim fun δ hδ => ?_
  obtain ⟨C, hC, h⟩ := exists_compare hq X (half_pos hδ)
  obtain ⟨L, -, hL⟩ := H.cauchy (δ / (2 * (C + 1))) (by positivity)
  refine ⟨max r L, fun R R' hR hR' => ?_⟩
  obtain ⟨a1, a2⟩ := H.law R ((le_max_left _ _).trans hR)
  obtain ⟨b1, b2⟩ := H.law R' ((le_max_left _ _).trans hR')
  refine (h a1 b1 a2 b2 _ (by positivity) (hL R R' ((le_max_right _ _).trans hR) ((le_max_right _ _).trans hR')).1).trans ?_
  have h1 : C * (δ / (2 * (C + 1))) ≤ δ / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

private theorem Reference.mass {ε X r : ℝ} (H : Reference ε X r) : Tendsto (fun R : ℝ => runningMass ε 1 (criticalMass ε 1) R) atTop (𝓝 (fixedMass ε)) :=
  tendsto_lim fun δ hδ => (H.cauchy δ hδ).imp fun _ hL R R' hR hR' => mass_le_lawDistance hδ.le (hL.2 R R' hR hR').1

private theorem Reference.coupling {ε X r : ℝ} (H : Reference ε X r) : Tendsto (fun R : ℝ => runningCoupling ε 1 (criticalMass ε 1) R) atTop (𝓝 (fixedCoupling ε)) :=
  tendsto_lim fun δ hδ => (H.cauchy δ hδ).imp fun _ hL R R' hR hR' => (hL.2 R R' hR hR').2

private theorem tendsto_of_sub {κ : Type*} {l : Filter κ} {F G : κ → ℝ} {x : ℝ} (hG : Tendsto G l (𝓝 x)) (h : ∀ δ > (0 : ℝ), ∀ᶠ k in l, |F k - G k| ≤ δ) : Tendsto F l (𝓝 x) := by
  have h1 : Tendsto (fun k => F k - G k) l (𝓝 0) := Metric.tendsto_nhds.2 fun δ hδ => (h (δ / 2) (by positivity)).mono fun k hk => by
    rw [Real.dist_0_eq_abs]
    linarith
  simpa using h1.add hG

/-- Laws whose distance to the critical law with `g = 1`, at lengths that tend to infinity, tends to zero (line 3528). -/
private theorem good_of_close {ε X r : ℝ} (H : Reference ε X r) {κ : Type*} {l : Filter κ} {g : κ → ℝ≥0∞} {lam N r' D : κ → ℝ}
    (hlaw : ∀ᶠ k in l, IsLaw ε (g k) (lam k) (N k) ∧ scaledChi ε (g k) (lam k) (N k) ≤ X) (hN : Tendsto N l atTop) (hr : Tendsto r' l atTop) (hD : Tendsto D l (𝓝 0))
    (hD0 : ∀ᶠ k in l, 0 ≤ D k)
    (hclose : ∀ᶠ k in l, lawDistance ε (LinearIsometryEquiv.refl ℝ Space) (g k) (lam k) (N k) 1 (criticalMass ε 1) (r' k) ≤ ENNReal.ofReal (D k) ∧
      |runningCoupling ε (g k) (lam k) (N k) - runningCoupling ε 1 (criticalMass ε 1) (r' k)| ≤ D k)
    (hmom : ∀ n k : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ᶠ j in l, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂runningShape ε (g j) (lam j) (N j) n ≤ ENNReal.ofReal C) :
    IsGood ε l g lam N where
  law := hlaw.mono fun _ h => h.1
  length := hN
  functional q hq := by
    refine tendsto_of_sub ((H.functional hq).comp hr) fun δ hδ => ?_
    obtain ⟨C, hC, h⟩ := exists_compare hq X (half_pos hδ)
    have h1 : Tendsto (fun k => C * D k) l (𝓝 0) := by simpa using hD.const_mul C
    filter_upwards [hlaw, hD0, hclose, hr.eventually_ge_atTop r, h1.eventually_le_const (half_pos hδ)] with k a1 a2 a3 a4 a5
    obtain ⟨b1, b2⟩ := H.law _ a4
    exact (h a1.1 b1 a1.2 b2 _ a2 a3.1).trans (by linarith)
  mass := tendsto_of_sub (H.mass.comp hr) fun δ hδ => by
    filter_upwards [hD0, hclose, hD.eventually_le_const hδ] with k a1 a2 a3
    exact (mass_le_lawDistance a1 a2.1).trans a3
  coupling := tendsto_of_sub (H.coupling.comp hr) fun δ hδ => by
    filter_upwards [hclose, hD.eventually_le_const hδ] with k a2 a3
    exact a2.2.trans a3
  moment := hmom

/-- **Late laws converge to the fixed point** (lines 3518–3534): the sequences of Proposition 10.1, and the critical laws with any coupling. -/
theorem exists_good (h1 : CriticalLawDecay.Stmt) (h2 : LawComparison.Stmt) : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ε < 1 / 10 ∧ 0 < fixedMass ε ∧
    (∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N → IsGood ε atTop g lam N) ∧
    ∀ g : ℝ≥0∞, 0 < g → IsGood ε (atTop : Filter ℝ) (fun _ => g) (fun _ => criticalMass ε g) fun R => R := by
  obtain ⟨ε₁, hε₁, hcrit⟩ := exists_critical_cauchy h1
  filter_upwards [exists_window h2, exists_moments, criticalMassFlowCritical] with Cw w1 w2 ⟨_, w3⟩
  refine (((w1.and w2).and w3).and (forStaticConstants_bounds Cw one_half_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨⟨_, ε₂, hε₂, w1⟩, ε₃, hε₃, w2⟩, ε₄, hε₄, w3⟩, ⟨_, hδ⟩, _, hK⟩ => ?_
  refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (1 / 10)), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨a, ha, B, hB, w1⟩ := w1 ε h0 e2
  replace w2 := w2 ε h0 e3
  replace w3 := w3 ε h0.le e4
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  have href : Reference ε (2 / cutMass ε 1) K.Rstar := by
    refine ⟨fun R hR => ?_, hcrit ε h0 e1⟩
    obtain ⟨-, c1, c2, -⟩ := w3 1 one_pos
    obtain ⟨d1, -, d2⟩ := IsWeak.isLaw h0.le e5.le c1 (hK.trans hR) hδ (c2 R hR)
    exact ⟨d1, d2⟩
  have hpos : 0 < fixedMass ε := by
    refine one_pos.trans_le (ge_of_tendsto href.mass ?_)
    filter_upwards [eventually_ge_atTop K.Rstar] with R hR
    exact ((w3 1 one_pos).2.2.2.1 R hR).1
  -- a family of laws that are weak up to the length `N t`, with `N/R_g → ∞` and `t → ∞`
  have key {κ : Type} {l : Filter κ} {g : κ → ℝ≥0∞} {lam N t : κ → ℝ} (hp : ∀ k, IsFerroParam (g k) (-lam k)) (hN : Tendsto (fun k => N k / lateLength K.Rstar ε (g k)) l atTop)
      (ht : Tendsto t l atTop) (hw : ∀ᶠ k in l, WeakOn K ε (g k) (lam k) (lengthsFrom K.Rstar (ENNReal.ofReal (N k * t k)))) : IsGood ε l g lam N := by
    have hL (k : κ) := lateLength_pos (ε := ε) hK (g k)
    have hNL (k : κ) : lateLength K.Rstar ε (g k) * (N k / lateLength K.Rstar ε (g k)) = N k := mul_div_cancel₀ _ (hL k).ne'
    have hNR (k : κ) (hk : 1 ≤ N k / lateLength K.Rstar ε (g k)) : K.Rstar ≤ N k := by
      rw [one_le_div (hL k)] at hk
      exact (Rstar_le_lateLength h0 (by linarith) hK _).trans hk
    have hNt : Tendsto N l atTop := by
      refine tendsto_atTop_mono' l ?_ (hN.const_mul_atTop hK0)
      filter_upwards [hN.eventually_ge_atTop 1] with k hk
      conv_rhs => rw [← hNL k]
      exact mul_le_mul_of_nonneg_right (Rstar_le_lateLength h0 (by linarith) hK _) (zero_le_one.trans hk)
    have hweak : ∀ᶠ k in l, K.Rstar ≤ N k ∧ WeakOn K ε (g k) (lam k) (Set.Icc K.Rstar (N k)) := by
      filter_upwards [hN.eventually_ge_atTop 1, ht.eventually_gt_atTop 1, hw] with k k1 k2 k3
      have h3 := hNR k k1
      have h4 : 0 < N k := hK0.trans_le h3
      exact ⟨h3, k3.mono fun R hR => ⟨hR.1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hR.2.trans_lt (lt_mul_of_one_lt_right h4 k2))⟩⟩
    refine good_of_close href (r' := fun k => lateLength K.Rstar ε 1 * (N k / lateLength K.Rstar ε (g k)))
      (D := fun k => B * spread a (N k / lateLength K.Rstar ε (g k) * t k) (N k / lateLength K.Rstar ε (g k))) ?_ hNt (hN.const_mul_atTop (lateLength_pos hK _)) ?_ ?_ ?_ ?_
    · filter_upwards [hweak] with k ⟨k1, k2⟩
      obtain ⟨d1, -, d2⟩ := IsWeak.isLaw h0.le e5.le (hp k) (hK.trans k1) hδ (k2 _ ⟨k1, le_rfl⟩)
      exact ⟨d1, d2⟩
    · have h3 : Tendsto (fun k => (N k / lateLength K.Rstar ε (g k)) ^ (-a) + (t k)⁻¹) l (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop ha).comp hN).add (tendsto_inv_atTop_zero.comp ht)
      have h4 : Tendsto (fun k => B * ((N k / lateLength K.Rstar ε (g k)) ^ (-a) + (t k)⁻¹)) l (𝓝 0) := by simpa using h3.const_mul B
      refine h4.congr' ?_
      filter_upwards [hN.eventually_ge_atTop 1] with k k1
      have k2 : N k / lateLength K.Rstar ε (g k) ≠ 0 := (one_pos.trans_le k1).ne'
      rw [spread, div_mul_cancel_left₀ k2]
    · filter_upwards [hN.eventually_ge_atTop 1, ht.eventually_gt_atTop 1] with k k1 k2
      have k3 : 0 < N k / lateLength K.Rstar ε (g k) := one_pos.trans_le k1
      exact mul_nonneg hB (spread_pos (by positivity) k3).le
    · filter_upwards [hN.eventually_ge_atTop 1, ht.eventually_gt_atTop 1, hw] with k k1 k2 k3
      have k4 : 0 < N k / lateLength K.Rstar ε (g k) := one_pos.trans_le k1
      have k5 := w1 (g k) (lam k) (N k / lateLength K.Rstar ε (g k) * t k) (hp k) (one_lt_mul_of_le_of_lt k1 k2) (by rwa [← mul_assoc, hNL]) _ k1 (lt_mul_of_one_lt_right k4 k2)
      rwa [hNL] at k5
    · intro n k hn
      obtain ⟨C, hC⟩ := w2 n k hn
      exact ⟨C, hweak.mono fun j hj => hC _ _ _ (hp j) hj.1 hj.2⟩
  refine ⟨e5, hpos, fun g lam S N hS => ?_, fun g hg => ?_⟩
  · -- a finite length in place of `S k = ∞` (line 3518)
    set T : ℕ → ℝ≥0∞ := fun k => min (S k / ENNReal.ofReal (N k)) (k + 1) with hT
    have hTtop (k : ℕ) : T k ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
    have h3 : Tendsto (fun k => (T k).toReal) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      have h4 : ∀ᶠ k : ℕ in atTop, M ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop M
      filter_upwards [hS.before.eventually (eventually_ge_nhds (b := ENNReal.ofReal M) ENNReal.ofReal_lt_top), h4] with k k1 k2
      refine (ENNReal.ofReal_le_iff_le_toReal (hTtop k)).1 (le_min k1 ?_)
      refine (ENNReal.ofReal_le_ofReal k2).trans ?_
      rw [ENNReal.ofReal_natCast]
      exact le_self_add
    refine key hS.param hS.late h3 ?_
    filter_upwards [hS.late.eventually_ge_atTop 1] with k k1
    refine (hS.weak k).mono fun R hR => ⟨hR.1, hR.2.trans_le ?_⟩
    have k2 : 0 ≤ N k := (lateLength_pos hK (g k)).le.trans ((one_le_div (lateLength_pos hK (g k))).1 k1)
    rw [ENNReal.ofReal_mul k2, ENNReal.ofReal_toReal (hTtop k)]
    exact (mul_le_mul_right (min_le_left _ _) _).trans ENNReal.mul_div_le
  · obtain ⟨-, c1, c2, -⟩ := w3 g hg
    exact key (t := fun R => R) (fun _ => c1) (tendsto_id.atTop_div_const (lateLength_pos hK g)) tendsto_id (Eventually.of_forall fun R => c2.mono fun R' hR' => hR'.1)

end Phi44Eps.Proofs.FixedUnique
