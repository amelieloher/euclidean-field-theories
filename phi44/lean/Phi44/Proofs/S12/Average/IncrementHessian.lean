module

public import Phi44.Proofs.S12.Average.ResponseTail
import Phi44.Proofs.S12.Average.TailWeight
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Weighted Hessian of a response increment

The Hessians supplied by locality and the increment sizes give the
initial weighted bound of Step 6 (paper lines 4241–4250 and 4269).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

private theorem constant_weakGrad {I : Type*} [Fintype I] [DecidableEq I]
    {H : (I → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H) (z : ℂ) :
    IsWeakGrad (gibbsLaw H) (fun _ => z) (fun _ _ => 0) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  have hh : ∀ i, partialAt (fun _ : I → ℝ => z) i = 0 := by
    intro i
    funext φ
    simp [partialAt]
  have hW := Lift.weakGradOfDifferentiable hH hd (differentiable_const z) (memLp_const z)
    (fun i => (hh i).symm ▸ (memLp_const (0 : ℂ) : MemLp (0 : (I → ℝ) → ℂ) 2 (gibbsLaw H)))
  convert hW using 1
  funext φ i
  exact (congrFun (hh i) φ).symm

private theorem offbond_of_size {I : Type*} {μ : Measure (I → ℝ)} {h : (I → ℝ) → ℂ}
    (hh : MemLp h 2 μ) {r a : ℝ} (hr : 0 < r) (_ha : 0 ≤ a)
    (ha' : r * Real.sqrt (sqNorm μ h).toReal ≤ a) :
    sqNorm μ h ≤ ENNReal.ofReal ((a / r) ^ 2) := by
  have hle : Real.sqrt (sqNorm μ h).toReal ≤ a / r :=
    (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using ha')
  have hle' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hle'
  have hf : sqNorm μ h ≠ ∞ := by
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hh.aestronglyMeasurable
    norm_num at he
    rw [sqNorm, ← he]
    rw [pow_two]
    exact ENNReal.mul_ne_top hh.eLpNorm_ne_top hh.eLpNorm_ne_top
  exact (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).mpr hle'

private theorem square_allowance {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    {U : TorusField L → TorusSite L → TorusSite L → ℂ}
    {v : TorusField L → TorusSite L → ℂ} {h : TorusField L → ℂ} {r a K : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hK : 0 ≤ K) (hh : MemLp h 2 μ)
    (hv : sqNormField μ v ≤ ENNReal.ofReal (a ^ 2)) (hgen : r * Real.sqrt (sqNorm μ h).toReal ≤ a)
    (hU : farNormSq μ U r ≤ sqNorm μ h + ENNReal.ofReal (K / r ^ 2) * sqNormField μ v) :
    farNormSq μ U r ≤ ENNReal.ofReal ((1 + K) * (a / r) ^ 2) := by
  have hpow : K / r ^ 2 * a ^ 2 = K * (a / r) ^ 2 := by rw [div_pow]; ring
  calc
    _ ≤ ENNReal.ofReal ((a / r) ^ 2) + ENNReal.ofReal (K / r ^ 2) * ENNReal.ofReal (a ^ 2) :=
      hU.trans (add_le_add (offbond_of_size hh hr ha hgen) (mul_le_mul' le_rfl hv))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), hpow, ← ENNReal.ofReal_add (by positivity) (by positivity),
        add_mul, one_mul]

/-- The weighted Hessian bound for each increment of the actual response
family. The constant is fixed before the coupling. -/
public theorem increment_weighted_hessian (hL : SecondDerivativeLocality.Stmt)
    (hComp : ResponseComparison.Stmt) (hI : ResponseIdentities.Stmt) (hD : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ (k : TorusSite (D.side M)) (A : ℝ → ℝ)
        (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G →
      ∀ (m : ℕ) (δ : ℕ → ℝ), ResponseHypothesis Ch k Z D.kap m δ →
      ∀ j ≤ m,
        let v := scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) j
        ∃ U : TorusField (D.side M) → TorusSite (D.side M) → TorusSite (D.side M) → ℂ,
          (∀ x, IsWeakGrad (T.gibbs M) (fun φ => v φ x) (fun φ y => U φ x y)) ∧
          sqNormField (T.gibbs M) (fun φ (p : TorusSite (D.side M) × TorusSite (D.side M)) =>
            ((max (torusDist p.1 p.2 / D.ell j - 1) 0) ^ 4 : ℝ) * U φ p.1 p.2) ≤
            ENNReal.ofReal ((C * (δ j / D.ell j)) ^ 2) := by
  obtain ⟨c, hc, K, hK, hL⟩ := hL
  have hb : TunedSetup.Eventually fun D =>
      4 * (K * Real.exp (-c * ((D.b : ℝ) - 1))) ^ 2 * (D.b : ℝ) ^ (2 + 2 * D.kap) ≤ 1 := by
    unfold TunedSetup.Eventually
    refine Eventually.of_forall fun κ => ?_
    filter_upwards [eventually_tail_absorb c K κ hc] with b hb
    intro hb₀ hodd
    exact Eventually.of_forall fun θ Q hQ hr =>
      Eventually.of_forall fun C => Eventually.of_forall fun K' => hb
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hb (scale_increment_size hComp hI hD))
  intro D ⟨hb, B, hB, hsize⟩
  let b := (D.b : ℝ)
  let A₀ := (1 + K) * B ^ 2
  let W := 8 * A₀ * (1 + (b * b ^ D.kap) ^ 2) * (K * Real.exp c) ^ 2
  let S := ∑' n : ℕ, (n : ℝ) ^ 8 * Real.exp (-(2 * c) * n)
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hW : 0 ≤ W := by dsimp [W, A₀]; positivity
  have hb₁ : 1 ≤ b := by
    change (1 : ℝ) ≤ (D.b : ℝ)
    exact_mod_cast (show 1 ≤ D.b from D.b_pos)
  refine ⟨Real.sqrt (1 + W * S), Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [hsize] with g hsize
  intro hg T M hM Ch k A Z G hF m δ hδ j hj v
  let μ := T.gibbs M
  let L := D.side M
  obtain ⟨hdec, hoff⟩ := hL L (T.lam M) g hg
  have hdec' (n : ℕ) := hdec k A Z G hF (D.ell n) (one_le_pow₀ hb₁)
  choose U hU using fun n => (hdec' n).1
  let V := scaleIncrement U 0
  have hV (n : ℕ) (x : TorusSite L) :
      IsWeakGrad μ (fun φ => scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) n φ x)
        (fun φ y => V n φ x y) := by
    change IsWeakGrad (torusGibbs L (T.lam M) g) _ _
    cases n with
    | zero =>
      have hh := constant_weakGrad (S12Exist.smoothEnergy (T.lam M) g (L := L)).continuous
        (S12Exist.torusDensity hD (T.lam M) g hg (L := L)) (waveCoeff k x)
      simpa only [V, scaleIncrement, Pi.sub_apply, Pi.zero_apply, one_mul, neg_one_mul, sub_eq_add_neg, neg_zero,
        add_zero] using TwoGrad.weakGrad_lincomb (hU 0 x) hh 1 (-1)
    | succ n =>
      simpa only [V, scaleIncrement, Pi.sub_apply, one_mul, neg_one_mul, sub_eq_add_neg] using
        TwoGrad.weakGrad_lincomb (hU (n + 1) x) (hU n x) 1 (-1)
  have hsz (n : ℕ) (hn : n ≤ m) :
      farNormSq μ (V n) (b ^ n) ≤ ENNReal.ofReal (A₀ * (δ n / b ^ n) ^ 2) := by
    obtain ⟨hv, h, hh, hg⟩ := hsize hg T M hM k A Z G hF m δ hδ n hn
    have hhV := hoff _ _ _ (V n) hh (hV n) (D.ell n) (one_le_pow₀ hb₁)
    have hh' := square_allowance (pow_pos (zero_lt_one.trans_le hb₁) n)
      (mul_nonneg hB.le (hδ.2.1 n hn).1.le) hK.le hh.2.1 hv hg hhV
    convert hh' using 2
    dsimp [A₀]
    rw [div_pow, div_pow]
    ring
  have htail := response_increment_tail U δ m hb₁ hc hK.le (by dsimp [A₀]; positivity) hb
    (fun n hn => (hδ.2.1 n hn).1.le) (fun n hn => (hδ.2.2.2 n hn).1)
    (fun n _ x y => (hU n x).2.1 y)
    (fun n _ d hd => (hdec' n).2 (U n) (hU n) (D.ell n) d (pow_nonneg (zero_le_one.trans hb₁) _) hd)
    hsz j hj
  refine ⟨V j, hV j, ?_⟩
  have hweighted := weighted_hessian_le μ (V j) (fun x y => (hV j x).2.1 y)
    (pow_pos (zero_lt_one.trans_le hb₁) j) (show 0 < 2 * c by positivity)
    (ENNReal.ofReal (W * (δ j / b ^ j) ^ 2)) (fun n hn => htail n (by exact_mod_cast hn))
  refine hweighted.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    change W * (δ j / b ^ j) ^ 2 * S ≤ (1 + W * S) * (δ j / b ^ j) ^ 2
    linarith only [sq_nonneg (δ j / b ^ j)])

end Phi44.Proofs.Average
