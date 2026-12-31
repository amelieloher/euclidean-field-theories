module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Defs.S9.TunedFlow

/-!
# Tuned expansion and odd-observable bounds

The same expansion rate is chosen for the tuned-mass window and
the odd-observable estimate. The bare coupling threshold precedes
the smaller localization rate, as in line 4445.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- Tuned level data for the comparison of the two cubic energies.
The expansion and projection estimates are evaluated at the mass
and coordinates of the supplied tuned flow. -/
public theorem cubic_tuned_score_inputs (hT : TunedMass.Stmt) (hO : OddObservable.Stmt)
    (hE : EnergyExpansion.Stmt) :
    TunedSetup.Eventually fun D =>
      ∃ ϱ' > (0 : ℝ), ∃ B > (0 : ℝ), ∃ R > (0 : ℝ), ∃ g₀ > (0 : ℝ),
      ∀ r ∈ Set.Ioc (0 : ℝ) (ϱ' / 2), ∀ n : ℝ, 1 ≤ n → ∃ P > (0 : ℝ),
      ∀ g ∈ Set.Ioo 0 g₀, ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M → ∀ j ≤ M,
      let N := D.levSide M j
      let H := flowEnergy D.b D.Q M (T.lam M) g j
      let t := schedAt D.b M D.θ j
      let ν := T.nu M j
      let γ := T.coup M j
      let μ := T.law M j
      let C := refCov D.b j N ν t
      3 ≤ D.b ∧ Odd D.b ∧ Even N ∧ t ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ t * (N : ℝ) ^ 2 ∧
      0 < γ ∧ γ ≤ 1 ∧ ν ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ IsRegularEnergy H ∧ C.PosDef ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound ϱ' k (expandRemainder D.b j N ν t γ H) (R * γ ^ 2)) ∧
      (∀ φ i k, |hessian H φ i k - C⁻¹ i k| ≤ B * γ * envGrowth ϱ' 1 ![i, k] φ) ∧
      IsProbabilityMeasure μ ∧ MemLp (wave (0 : TorusSite N)) 2 μ ∧
      0 < sqNorm μ (wave (0 : TorusSite N)) ∧
      ∀ K F, IsOddObservable (0 : TorusSite N) r n K F →
        MemLp F 2 μ ∧ sqNorm μ (perpPart μ (wave (0 : TorusSite N)) F) ≤ ENNReal.ofReal ((P * K) ^ 2) := by
  obtain ⟨ϱ, hϱ⟩ := hT.exists
  obtain ⟨κ, hκ⟩ := hϱ.exists
  obtain ⟨δ, hδ⟩ := hκ.exists
  obtain ⟨Λ, hΛ⟩ := hδ.exists
  obtain ⟨ϱ', hϱT, hϱO, hϱE, hϱpos⟩ := (hΛ.and (hO.and (hE.and self_mem_nhdsWithin))).exists
  have hϱ' : 0 < ϱ' := hϱpos
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hϱT, hϱO, eventually_ge_atTop (3 : ℕ)] with b hbT hbO hb
  intro bpos ho
  have : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨Cₑ, hCₑ, hExp⟩ := hϱE b hb ho
  filter_upwards [hbT ho, hbO ho] with θ hθT hθO
  intro Q Qpos hratio
  have : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hΛ'⟩ := hθT.exists
  obtain ⟨ς, hς⟩ := hΛ'.exists
  obtain ⟨K, hK⟩ := (hς Q hratio).exists
  obtain ⟨_, _, Cₜ, hCₜ, hTune⟩ := hK
  filter_upwards [hTune, hθO Q hratio] with Cbar hTune hOdd
  filter_upwards [hTune, hOdd, eventually_ge_atTop (1 : ℝ)] with K' hgT hgO hK'
  obtain ⟨gO, hgOpos, hgO⟩ := hgO
  obtain ⟨gT, hgTpos, hgT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgT
  let g₀ := min (min gT gO) (1 / 2)
  let R := Cₑ * (Cₜ * K')
  let B := Cₑ * (1 + Cₜ * K')
  have hKpos : 0 < K' := zero_lt_one.trans_le hK'
  have hg₀ : 0 < g₀ := lt_min (lt_min hgTpos hgOpos) (by norm_num)
  refine ⟨ϱ', hϱ', B, by dsimp [B]; positivity, R, by dsimp [R]; positivity, g₀, hg₀, ?_⟩
  intro r hr n hn
  obtain ⟨P, hP, hOdd⟩ := hgO r hr n hn
  refine ⟨P, hP, ?_⟩
  intro g hg T M hM j hj N H t ν γ μ C
  have hgT' : g ∈ Set.Ioo 0 gT := ⟨hg.1, hg.2.trans_le ((min_le_left ..).trans (min_le_left ..))⟩
  have hgO' : g ∈ Set.Ioc 0 gO := ⟨hg.1, hg.2.le.trans ((min_le_left ..).trans (min_le_right ..))⟩
  have hg₁ : g ≤ 1 / 2 := hg.2.le.trans (min_le_right ..)
  let s := Stop.last b θ M hM hb ho hratio.1
  have hMass := T.isTunedMass M hM
  obtain ⟨α, β, hα, hβ, hUnique, hWin⟩ := (hgT hgT' M s).2 (T.lam M) hMass
  have hi : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  obtain ⟨v, w, z, hCoords⟩ := hUnique.exists_isFlowCoords
  obtain ⟨w', hTcoords⟩ := T.isFlowCoords M hM
  have hEq : (v j (T.lam M), w j (T.lam M), z j (T.lam M)) =
      (ν, w' j (T.lam M), γ) := by
    apply (hUnique j hj (T.lam M) hi).unique
    · exact hCoords j hj (T.lam M) hi
    · exact hTcoords j hj (T.lam M) (Set.mem_singleton _)
  have hv : v j (T.lam M) = ν := congrArg Prod.fst hEq
  have hz : z j (T.lam M) = γ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hEq
  have hwin := ((hWin v w z hCoords).1 j hj).2.2.2 (T.lam M) hi
  rw [hv, hz] at hwin
  obtain ⟨_, hAdm, hCoords', hRem, hγ, hγg, hν, hw⟩ := hwin
  have hγ₁ : γ ≤ 1 := by linarith only [hγg, hg₁]
  have hν' : ν ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    exact ⟨by linarith only [(abs_le.mp hν).1], by linarith only [(abs_le.mp hν).2]⟩
  have hN : Even N := hratio.2.2.1.mul_right _
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨s.sched_pos j, hCoords'.1.1.2.trans (hRem.1.2.2.2.1.trans (by norm_num))⟩
  have hmass : 1 ≤ t * (N : ℝ) ^ 2 := s.one_le_sched_mul_sq hratio hj
  have hw' : |w j (T.lam M)| ≤ (Cₜ * K') * γ ^ 2 := by simpa only [add_zero] using hw
  obtain ⟨hC, hVr, hHess⟩ := hExp θ ⟨hratio.1, hRem.1.2.2.2.1.trans (by norm_num)⟩
    (Cₜ * K') (mul_nonneg hCₜ.le hKpos.le) N hN j t H ν (w j (T.lam M)) γ hCoords' hγ hγ₁ hRem hw'
  have hHess' (φ : TorusField N) (i k : TorusSite N) :
      |hessian H φ i k - C⁻¹ i k| ≤ B * γ * envGrowth ϱ' 1 ![i, k] φ := by
    refine (hHess φ i k).trans ?_
    have henv : 0 ≤ envGrowth ϱ' 1 ![i, k] φ := by
      unfold envGrowth
      exact Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (by simp) (Real.exp_nonneg _))
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ henv
    dsimp only [B]
    have h := mul_le_mul_of_nonneg_left hγ₁ (mul_nonneg hCₜ.le hKpos.le)
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hCₑ.le hγ.le)]
  obtain ⟨hPr, hOdd⟩ := hOdd g hgO' M s (T.lam M) hMass j hj
  have hzero : IsOddObservable (0 : TorusSite N) r n 0 0 := by
    refine ⟨contDiff_const, ?_, ?_, ?_⟩ <;> simp [derivEntryC]
  obtain ⟨hY, hYpos, _, _⟩ := hOdd 0 0 0 hzero
  refine ⟨hb, ho, hN, ht, hmass, hγ, hγ₁, hν', hAdm.2.1, hC, hVr, hHess', hPr, hY, hYpos, ?_⟩
  intro K F hF
  exact (hOdd 0 K F hF).2.2

end Phi44.Proofs
