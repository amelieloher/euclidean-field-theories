module

public import Phi44Eps.Proofs.S18A.HeatBathCost.Response
import Phi44Eps.Proofs.Closed.ProofsUncutRate
import Phi44Eps.Proofs.Closed.ProofsCriticalCostComparison
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.Fluctuations.Variance
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S18A.ToIsing.Main
import Phi44Eps.Proofs.S18A.HeatBath.Schur

/-!
# Common choices of constants for the proof of Theorem A.1

The good-torus estimates, Lemmas 18.4 and A.3, and (e.exist.slow) can be used
with the same start length. The remaining estimates at each observation
length hold close to criticality.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.HeatCost

@[expose] noncomputable def condVar (M : ObsModel) (r : ℝ) (v : M.Fld) : ℝ :=
  meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v)

theorem criticalCost_le_const {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {a : ℝ≥0∞}
    (h : CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r ≤ a) :
    criticalCost ε g s₀ r ≤ a := by
  have hh : ∀ᶠ lam in 𝓝[>] criticalMass ε g, ∀ᶠ n : ℕ+ in atTop,
      (ObsModel.mk ε g lam n s₀).cost r ≤ a := h
  exact limsup_le_of_le (h := hh.mono fun _ h => limsup_le_of_le (h := h))

theorem eventually_cost_lt {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {a : ℝ≥0∞}
    (h : criticalCost ε g s₀ r < a) :
    CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r < a := by
  have hh : ∀ᶠ lam in 𝓝[>] criticalMass ε g, limsup
      (fun n : ℕ+ => (ObsModel.mk ε g lam n s₀).cost r) atTop < a :=
    eventually_lt_of_limsup_lt h
  exact hh.mono fun _ hl => eventually_lt_of_limsup_lt hl

private theorem eventually_gbar_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop,
      0 < JunctionConstants.gbar ⟨k, Λ, 0⟩ ∧ JunctionConstants.gbar ⟨k, Λ, 0⟩ ≤ η := by
  have hb := forJunctionConstants_small hη
  change ∀ᶠ k : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
    (0 < JunctionConstants.gbar ⟨k, Λ, s⟩ ∧ JunctionConstants.gbar ⟨k, Λ, s⟩ ≤ η) ∧ _ at hb
  exact hb.mono fun k h => h.mono fun Λ h => by
    obtain ⟨s, hs⟩ := h.exists
    exact hs.1

theorem alpha_range {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) :
    1 ≤ alphaExp ε ∧ alphaExp ε < 2 := by
  unfold alphaExp
  constructor <;> linarith [hε.1, hε.2]

structure TorusEstimates (M : ObsModel) (r A B : ℝ) : Prop where
  admissible : M.IsAdmissible
  finite : M.cost r < ⊤
  zeroVar : 1 / 2 ≤ cutMass M.ε r * condVar M r (zeroWave M.N)
  farVar : ∀ v : M.Fld, (∫ χ, fieldPairing v χ ^ 2 ∂torusLaw M.N M.ε M.g M.lam 0 0) - condVar M r v ≤
    B * r ^ (-(3 - M.α)) * (∑ x, |v x|) ^ 2
  response : ∀ p : M.Fld, ∀ κ : ℝ, 0 < κ →
    let v := M.smooth r *ᵥ p
    let V := condVar M r v
    0 < V → V ^ 2 ≤ torusHeatBathResponse M.ε M.lam M.N κ v *
      (V + κ * (A * (M.cost r).toReal * r ^ (2 * M.α) * sqNorm p))

structure Inputs (C : ℝ) (ε : ℝ) (g : ℝ≥0∞) (s₀ A B : ℝ) : Prop where
  start : 1 ≤ s₀
  const_ge : 1 ≤ C
  costPos : ∀ r : ℝ, 4 * s₀ ≤ r → 0 < criticalCost ε g s₀ r
  costFinite : ∀ r : ℝ, 4 * s₀ ≤ r → criticalCost ε g s₀ r < ⊤
  growth : ∀ r R : ℝ, 4 * s₀ ≤ r → r ≤ R →
    criticalCost ε g s₀ R ≤ .ofReal (C * (R / r)) * criticalCost ε g s₀ r
  uncut : ∀ R : ℝ, C * s₀ ≤ R → CloseToCriticality ε g fun lam n =>
    let M := ObsModel.mk ε g lam n s₀
    M.IsAdmissible ∧ (∀ κ : ℝ, 0 < κ → responseLength ε (fun q => torusHeatBathResponse ε lam n q (zeroWave n)) κ ≤ C * M.length ⊤ κ) ∧ ∃ k : ℝ, 0 < k ∧ M.length ⊤ k ≤ R ∧ M.cost R ≤ .ofReal (C * M.invMob ⊤ k)
  estimates : ∀ r : ℝ, 4 * s₀ ≤ r → CloseToCriticality ε g fun lam n =>
    TorusEstimates (ObsModel.mk ε g lam n s₀) r A B

theorem common_inputs
    {cap : ℝ} (hcap : 0 < cap) :
    ForCriticalSettings fun C ε S =>
      ε ∈ Set.Ioc (0 : ℝ) (1 / 5) ∧ ε < cap ∧ ∀ s₀, S ⊤ s₀ →
        ∃ B : ℝ, 0 < B ∧ Inputs (C s₀) ε ⊤ s₀ (C s₀) B := by
  obtain ⟨Cw, ⟨K, hgood⟩, hvar⟩ := (Eventually.and goodToriExist varianceGivenObservation).exists
  obtain ⟨δ, hgood⟩ := Eventually.exists hgood
  obtain ⟨gw, hgood⟩ := Eventually.exists hgood
  obtain ⟨rgood, hgood⟩ := eventually_atTop.1 hgood
  obtain ⟨B, hB, hvar⟩ := hvar K
  obtain ⟨δ', hvar⟩ := Eventually.exists hvar
  obtain ⟨gw', hvar⟩ := Eventually.exists hvar
  obtain ⟨rvar, hvar⟩ := eventually_atTop.1 hvar
  obtain ⟨T, hT, gCov, hgCov, hcov⟩ := observationToIsing K
  obtain ⟨rcov, hcov⟩ := eventually_atTop.1 hcov
  obtain ⟨c₁, D, hD, gSize, hgSize, hsize⟩ := (obsNaturalSizeMoments K).exists
  obtain ⟨rsize, hsize⟩ := eventually_atTop.1 hsize
  obtain ⟨gComp, hgComp, rcomp, Ccomp, _, hCcomp, hcomp⟩ := criticalCostComparison 1 one_pos
  obtain ⟨k, huncut, hgb⟩ := (Eventually.and (uncutRate K) (eventually_gbar_small one_pos)).exists
  obtain ⟨Λ, ⟨U, hU, runcut, huncut⟩, hgb, _⟩ := (huncut.and hgb).exists
  let gb := JunctionConstants.gbar ⟨k, Λ, 0⟩
  let g₀ := min gb (min gComp (min gCov (min gSize (1 / (2 * B)))))
  have hg₀ : 0 < g₀ := by dsimp [g₀, gb]; positivity
  let C := fun s : ℝ => max 1 (max U (max (Ccomp s) (max (T s) (T s * D 1))))
  have hC (s : ℝ) : 0 < C s := lt_of_lt_of_le one_pos (le_max_left _ _)
  let r₀ := max 1 (max rgood (max rvar (max rcov (max rsize (max rcomp runcut)))))
  refine ⟨g₀, hg₀, r₀, C, lt_of_lt_of_le one_pos (le_max_left _ _), hC, ?_⟩
  intro Rs hRs
  have hrs : 1 ≤ Rs := (le_max_left _ _).trans hRs
  have hRs' := hRs
  simp only [r₀, max_le_iff] at hRs'
  obtain ⟨eGood, heGood, hgood⟩ := hgood Rs hRs'.2.1
  obtain ⟨eVar, heVar, hvar⟩ := hvar Rs hRs'.2.2.1
  obtain ⟨eCov, heCov, hcov⟩ := hcov Rs hRs'.2.2.2.1
  obtain ⟨eSize, heSize, hsize⟩ := hsize Rs hRs'.2.2.2.2.1
  obtain ⟨eComp, heComp, hcomp⟩ := hcomp Rs hRs'.2.2.2.2.2.1
  obtain ⟨eUncut, heUncut, huncut⟩ := huncut Rs hRs'.2.2.2.2.2.2
  let e₀ := min (1 / 5) (min (cap / 2) (min (eGood / 2) (min (eVar / 2) (min eCov (min eSize (min eComp eUncut))))))
  refine ⟨e₀, by dsimp [e₀]; positivity, fun ε he he₀ => ?_⟩
  simp only [e₀, le_min_iff] at he₀
  have hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨he, he₀.1⟩
  refine ⟨hε, by linarith [he₀.2.1], ?_⟩
  intro s₀ hS
  let g : ℝ≥0∞ := ⊤
  have hg : 0 < g := ENNReal.zero_lt_top
  have hs₀ : 1 ≤ s₀ := hrs.trans hS.Rstar_le
  have hSgb (r : ℝ) (hr : s₀ ≤ r) : runningCoupling ε g (criticalMass ε g) r ≤ gb :=
    (hS.coupling_le r hr).trans (min_le_left _ _)
  have hSg0 : g₀ ≤ gComp := (min_le_right _ _).trans (min_le_left _ _)
  have hComp := hcomp ε he he₀.2.2.2.2.2.2.1 g s₀ hg
    ⟨hS.Rstar_le, fun r hr => (hS.coupling_le r hr).trans hSg0⟩
  have hfinite (r : ℝ) (hr : 4 * s₀ ≤ r) := (hComp r r hr le_rfl).2.2.2
  have hpos (r : ℝ) (hr : 4 * s₀ ≤ r) : 0 < criticalCost ε g s₀ r :=
    (ENNReal.ofReal_pos.2 (inv_pos.mpr (hCcomp s₀))).trans_le (hComp r r hr le_rfl).2.2.1
  have hCcomp_le : Ccomp s₀ ≤ C s₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_le : T s₀ ≤ C s₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hA_le : T s₀ * D 1 ≤ C s₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hgc : g₀ ≤ gCov := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨B, hB, hs₀, le_max_left _ _, hpos, hfinite, ?_, ?_, ?_⟩
  · intro r R hr hR
    refine (hComp r R hr hR).2.1.trans ?_
    rw [Real.rpow_one]
    have hc := hCcomp_le
    have hdiv : 0 ≤ R / r := div_nonneg (by linarith) (by linarith)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hdiv)) le_rfl
  · intro R hR
    have hu : U * s₀ ≤ R := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by linarith : 0 ≤ s₀)).trans hR
    obtain ⟨R', huncut⟩ := huncut ε g s₀ R hu
    let Rmax := max R' (5 * s₀)
    have hRm : 4 * s₀ < Rmax := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine (hgood ε he (by linarith [he₀.2.2.1]) g hg Rmax (by linarith [hS.Rstar_le])).mono fun lam n hn => ?_
    let M := ObsModel.mk ε g lam n s₀
    have hset : ObsSetting K Rs eUncut gb Rmax M :=
      ⟨he, he₀.2.2.2.2.2.2.2, hn, hS.Rstar_le, hgb, hSgb, hRm⟩
    have hM : M.IsAdmissible := ⟨he.le, hε.2, hn.ferroParam, by linarith⟩
    obtain ⟨κ, hκ, hlen, hcost⟩ := huncut lam n Rmax (le_max_left _ _) hset
    have hsetC : ObsSetting K Rs eCov g₀ Rmax M :=
      ⟨he, he₀.2.2.2.2.1, hn, hS.Rstar_le, hg₀, hS.coupling_le, hRm⟩
    refine ⟨hM, ?_, κ, hκ, hlen, hcost.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · intro k hk
      exact ((hcov M g₀ Rmax hgc hsetC rfl).1 k hk).trans
        (mul_le_mul_of_nonneg_right hT_le (lengthSlopes M hM ⊤ le_top k hk).1.le)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (le_trans zero_le_one (lengthSlopes M hM ⊤ le_top κ hκ).2.2.2.1)
  · intro r hr
    let Rmax := max (5 * s₀) r
    have hRm : 4 * s₀ < Rmax := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hrR : r ≤ Rmax := le_max_right _ _
    have hr0 : 0 < r := by linarith
    have hgood' := hgood ε he (by linarith [he₀.2.2.1]) g hg Rmax (by linarith [hS.Rstar_le])
    filter_upwards [hgood', eventually_cost_lt (hfinite r hr)] with q hn hN
    let M := ObsModel.mk ε g q.1 q.2 s₀
    have hM : M.IsAdmissible := ⟨he.le, hε.2, hn.ferroParam, by linarith⟩
    have hset (e : ℝ) (he' : ε ≤ e) : ObsSetting K Rs e g₀ Rmax M :=
      ⟨he, he', hn, hS.Rstar_le, hg₀, hS.coupling_le, hRm⟩
    obtain ⟨hfar, hz⟩ := hvar ε he (by linarith [he₀.2.2.2.1]) g hg q.1 q.2 Rmax hn r
      ⟨by linarith [hS.Rstar_le], hrR⟩
    have hsmall : B * runningCoupling ε g (criticalMass ε g) r ≤ 1 / 2 := by
      have hh := (hS.coupling_le r (by linarith)).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      calc
        _ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hh hB.le
        _ = _ := by field_simp
    have hm (x : TorusSite M.N) : Integrable (fun k => M.size r x k) (M.obsLaw r ⊤ 0) ∧
        ∫ k, M.size r x k ∂M.obsLaw r ⊤ 0 ≤ D 1 := by
      have hgs : g₀ ≤ gSize := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hp := hsize M g₀ Rmax hgs (hset eSize he₀.2.2.2.2.2.1) ⊤ 0
        ⟨⟨⟨⟨ENNReal.zero_lt_top, fun _ => rfl⟩, ENNReal.ofReal_lt_top⟩, le_top⟩, Or.inr rfl⟩ r (by linarith) le_top hrR x 1 zero_le_one
      have hpow : 0 < (3 - M.α) / 2 := by
        have := (alpha_range hε).2
        change 0 < (3 - alphaExp ε) / 2
        linarith
      simpa only [Real.rpow_one, ENNReal.toReal_top, div_zero, Real.zero_rpow hpow.ne', zero_mul, add_zero, mul_one] using hp
    refine ⟨hM, hN, ?_, fun v => (hfar v).2.2, ?_⟩
    · have h := (abs_le.mp (hz.trans hsmall)).1
      change 1 / 2 ≤ cutMass ε r * meanCondCov M.N ε g M.lam r ⊤ 0 (fieldPairing (zeroWave M.N)) (fieldPairing (zeroWave M.N))
      linarith only [h]
    · intro p κ hκ V hv hV
      have h := response_from_covariance M hM he rfl hr0 (hT s₀) (hD 1) hN p (averaged_size M p hm)
        (fun k F hF => (hcov M g₀ Rmax hgc (hset eCov he₀.2.2.2.2.1) rfl).2 r hr hrR k p F hF) hκ hV
      have hG : 0 ≤ torusHeatBathResponse ε q.1 q.2 κ (M.smooth r *ᵥ p) :=
        (heatBathResponseSchur ε hε q.1 q.2 (neg_pos.1 (hM.param.2 rfl)) κ _ hκ).1
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hκ.le)) hG)
      rw [mul_assoc (T s₀), ← mul_assoc (T s₀)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le ENNReal.toReal_nonneg) (Real.rpow_nonneg hr0.le _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Phi44Eps.Proofs.HeatCost
