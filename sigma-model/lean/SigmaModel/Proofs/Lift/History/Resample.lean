module

public import SigmaModel.Proofs.Lift.History.Forward
public import SigmaModel.Proofs.Lift.History.ConditionalNorm
public import SigmaModel.Proofs.Lift.History.SupportNorm

/-! Resampling, `LiftResample` (L3816–L3845), from the coalesced history pair. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftHistoryProof

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}

private theorem disagreement_measurable (k : ℕ) :
    MeasurableSet {v : X.LocHistory J n × X.LocHistory J n |
      ∃ j : Fin (J + 1), k ≤ j.val ∧ v.1 j ≠ v.2 j} := by
  classical
  rw [show {v : X.LocHistory J n × X.LocHistory J n |
      ∃ j : Fin (J + 1), k ≤ j.val ∧ v.1 j ≠ v.2 j} =
    ⋃ j : Fin (J + 1), {v | k ≤ j.val ∧ v.1 j ≠ v.2 j} from by
      ext v; simp]
  refine MeasurableSet.iUnion fun j => ?_
  by_cases hj : k ≤ j.val
  · simp only [hj, true_and, ne_eq]
    exact (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).compl
  · simp [hj]

private theorem pair_norm (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hcompat : X.IsCompatible g J) (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    {ν : Measure (X.LocHistory J n × X.LocHistory J n)}
    {avg : (X.LocHistory J n → ℝ) → Config (X.Grp 0) n → ℝ}
    (hpair : LiftResamplePair X g b β ν avg)
    (k : ℕ) (f : X.LocHistory J n → ℝ) (hfut : X.IsLocFuture k f)
    (p : ℝ) (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal (2 * p))
      (X.locHistoryLaw g b β J)) :
    MemLp (X.liftHat g b f - avg f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ∧
      eLpNorm (X.liftHat g b f - avg f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ≤
        2 * ν {v | ∃ j : Fin (J + 1), k ≤ j.val ∧ v.1 j ≠ v.2 j} ^ (1 / (2 * p)) *
          eLpNorm f (ENNReal.ofReal (2 * p)) (X.locHistoryLaw g b β J) := by
  let μ := X.locHistoryLaw (n := n) g b β J
  change MemLp f (ENNReal.ofReal (2 * p)) μ at hf
  let μ₀ := X.locMarginal (n := n) g b β 0
  let e : X.LocHistory J n × X.LocHistory J n → Config (X.Grp 0) n := fun v => v.1 0
  let F : X.LocHistory J n × X.LocHistory J n → ℝ := fun v => f v.1 - f v.2
  let G := X.liftHat g b f - avg f
  let bad : Set (X.LocHistory J n × X.LocHistory J n) :=
    {v | ∃ j : Fin (J + 1), k ≤ j.val ∧ v.1 j ≠ v.2 j}
  obtain ⟨hμ, hmarg⟩ := LocHistoryMarginals.proof n hn g A b β J X hcompat hr
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨hfst, hsnd, hmean⟩ := hpair
  change ν.map Prod.fst = μ at hfst
  change ν.map Prod.snd = μ at hsnd
  let : IsProbabilityMeasure (ν.map Prod.fst) := hfst ▸ hμ
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have he : Measurable e := (measurable_pi_apply 0).comp measurable_fst
  have hemap : ν.map e = μ₀ := by
    change ν.map ((fun h : X.LocHistory J n => h 0) ∘ Prod.fst) = μ₀
    rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst, hfst]
    exact (hmarg 0).2.2.2
  have hf1 : MemLp (f ∘ Prod.fst) (ENNReal.ofReal (2 * p)) ν := by
    rw [← hfst] at hf
    exact (memLp_map_measure_iff hf.aestronglyMeasurable measurable_fst.aemeasurable).1 hf
  have hf2 : MemLp (f ∘ Prod.snd) (ENNReal.ofReal (2 * p)) ν := by
    rw [← hsnd] at hf
    exact (memLp_map_measure_iff hf.aestronglyMeasurable measurable_snd.aemeasurable).1 hf
  have hq : 1 ≤ ENNReal.ofReal (2 * p) := ENNReal.one_le_ofReal.mpr (by linarith)
  have hF : MemLp F (ENNReal.ofReal (2 * p)) ν := hf1.sub hf2
  have hfi := hf.integrable hq
  obtain ⟨_, hhat, hhat_eq⟩ := (LiftHistory.proof n hn g A b β J X hcompat hr).2 f hfi
  obtain ⟨havg, havg_eq⟩ := hmean f hfi
  have hG : Integrable G (ν.map e) := by
    rw [hemap]
    exact hhat.sub havg
  have hG_eq (S : Set (Config (X.Grp 0) n)) (hS : MeasurableSet S) :
      (∫ t in S, G t ∂ν.map e) = ∫ v in e ⁻¹' S, F v ∂ν := by
    rw [hemap]
    change (∫ t in S, X.liftHat g b f t - avg f t ∂X.locMarginal g b β 0) = _
    rw [integral_sub hhat.integrableOn havg.integrableOn, hhat_eq S hS, ← havg_eq S hS]
    change _ = ∫ v in e ⁻¹' S, (f ∘ Prod.fst) v - (f ∘ Prod.snd) v ∂ν
    rw [integral_sub (hf1.integrable hq).integrableOn (hf2.integrable hq).integrableOn]
    congr 1
    have hS' : MeasurableSet ((fun h : X.LocHistory J n => h 0) ⁻¹' S) :=
      measurable_pi_apply 0 hS
    have hmap := setIntegral_map hS' (hfst.symm ▸ hf.aestronglyMeasurable)
      measurable_fst.aemeasurable
    rw [hfst] at hmap
    exact hmap
  have hzero (v : X.LocHistory J n × X.LocHistory J n) (hv : v ∉ bad) : F v = 0 := by
    apply sub_eq_zero.mpr
    apply hfut.2
    intro j hj
    by_contra hne
    exact hv ⟨j, hj, hne⟩
  obtain ⟨hFp, hFn⟩ := supported_memLp (disagreement_measurable (X := X) (J := J) (n := n) k)
    hzero hp hF
  obtain ⟨hGp, hGn⟩ := weakMean_memLp he (ENNReal.one_le_ofReal.mpr hp) hFp hG hG_eq
  rw [hemap] at hGp hGn
  refine ⟨hGp, hGn.trans (hFn.trans ?_)⟩
  have hnorm1 : eLpNorm (f ∘ Prod.fst) (ENNReal.ofReal (2 * p)) ν =
      eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
    rw [← hfst]
    exact (eLpNorm_map_measure (hfst.symm ▸ hf.aestronglyMeasurable)
      measurable_fst.aemeasurable).symm
  have hnorm2 : eLpNorm (f ∘ Prod.snd) (ENNReal.ofReal (2 * p)) ν =
      eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
    rw [← hsnd]
    exact (eLpNorm_map_measure (hsnd.symm ▸ hf.aestronglyMeasurable)
      measurable_snd.aemeasurable).symm
  have htriangle : eLpNorm F (ENNReal.ofReal (2 * p)) ν ≤
      2 * eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
    calc
      _ ≤ eLpNorm (f ∘ Prod.fst) (ENNReal.ofReal (2 * p)) ν +
          eLpNorm (f ∘ Prod.snd) (ENNReal.ofReal (2 * p)) ν := eLpNorm_sub_le hq
      _ = _ := by
        rw [hnorm1, hnorm2]
        exact (two_mul _).symm
  calc
    _ ≤ ν bad ^ (1 / (2 * p)) * (2 * eLpNorm f (ENNReal.ofReal (2 * p)) μ) := by
      gcongr
    _ = _ := by unfold bad μ; ac_rfl

private theorem resampling_rate {C p a x : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hx : 0 < x) :
    2 * (ENNReal.ofReal (C * x ^ (-(2 * p * a)))) ^ (1 / (2 * p)) =
      ENNReal.ofReal (2 * C ^ (1 / (2 * p)) * x ^ (-a)) := by
  have hq : 0 < 2 * p := by positivity
  rw [ENNReal.ofReal_rpow_of_pos (mul_pos hC (Real.rpow_pos_of_pos hx _)),
    Real.mul_rpow hC.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
  have hexp : -(2 * p * a) * (1 / (2 * p)) = -a := by
    field_simp
  rw [hexp, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C ^ (1 / (2 * p))),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul
      (Real.rpow_nonneg hC.le _)]
  norm_num
  ac_rfl

end SigmaModel.LiftHistoryProof

namespace SigmaModel

open LiftHistoryProof

theorem LiftResample.proof_of (hCoupled : LiftResampleCoupled.Stmt) : LiftResample.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨L₀, hL₀⟩ := hCoupled n hn φ A F hφ
  refine ⟨L₀, ?_⟩
  intro L instL hL hLlarge hdy K C_L σ hR P D H M₀ hP hH hM₀ p a hp ha
  have hp' : 0 < p := by linarith
  obtain ⟨C, P₀, hC, hP₀, hthreshold⟩ :=
    hL₀ L hL hLlarge hdy K C_L σ hR P D H M₀ hP hH hM₀ (2 * p * a) (by positivity)
  refine ⟨2 * C ^ (1 / (2 * p)), P₀, by positivity, hP₀, ?_⟩
  intro Pper hPper
  obtain ⟨B₀, hB₀, hpair⟩ := hthreshold Pper hPper
  refine ⟨B₀, hB₀, ?_⟩
  intro s β b B Y κ Cfree J m₀ t w instt instw hκ hκ0 hfree hHistory hB
  dsimp only
  intro l k hlk hkm S hS f hfut hf
  have hJ : m₀ < J := hHistory.2.2.2.2.1
  obtain ⟨ν, hν, hbad⟩ :=
    hpair s β b B Y κ Cfree J m₀ t w hκ hκ0 hfree hHistory hB l k hlk hkm S hS (by omega)
  have hr (i : ℕ) (hi : i < J) : (K.grid i).IsRegular A ∧ 0 < b i := by
    refine ⟨by rw [hR.2.1]; exact hR.1, ?_⟩
    have hstrength := (hHistory.1.2.2.2 i (hi.le.trans hHistory.2.1.le)).1.1
    have hsc := hHistory.1.1
    have hγ : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      positivity
    have hheight : 0 < s.h i := by
      rw [hsc]
      unfold StepScales.h stepH
      have := mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (gridTop n L H β - i))
      linarith
    linarith
  obtain ⟨hm, hnorm⟩ := pair_norm A hn hHistory.2.1.compatible hr hν k f hfut p
    (by linarith) hf
  refine ⟨hm, hnorm.trans ?_⟩
  have hpow := ENNReal.rpow_le_rpow hbad (by positivity : 0 ≤ 1 / (2 * p))
  calc
    _ ≤ 2 * (ENNReal.ofReal (C * (1 + (k - l : ℕ)) ^ (-(2 * p * a)))) ^
        (1 / (2 * p)) * eLpNorm f (ENNReal.ofReal (2 * p)) _ := by
      gcongr
    _ = _ := by rw [resampling_rate hC hp' (by positivity)]

end SigmaModel
