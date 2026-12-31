module

public import SigmaModel.Proofs.Spin.Covariance.TiltReplacement

/-!
# Tilt expansion with integrable polynomial tails

L3683–L3687. The bounded expansion is applied to the cutoff polynomial
tests, then their full Gaussian coefficients are restored in the moments.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- All cutoff errors are measured in the moments used for the two
covariances and the inserted triple moment. -/
structure TiltReplacementBudget {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ ν : Measure X) (K ε : ℝ)
    (f h F H : X → E) (A B A' B' : ℕ → X → E) (u U : X → ℝ) : Prop where
  fLp : MemLp f 2 ν
  hLp : MemLp h 2 ν
  FLp : MemLp F 2 ν
  HLp : MemLp H 2 ν
  hNorm : eLpNorm h 2 ν ≤ ENNReal.ofReal K
  FNorm : eLpNorm F 2 ν ≤ ENNReal.ofReal K
  fError : eLpNorm (f-F) 2 ν ≤ ENNReal.ofReal ε
  hError : eLpNorm (h-H) 2 ν ≤ ENNReal.ofReal ε
  ALp : ∀ m, 1 ≤ m → m ≤ 4 → MemLp (A m) 4 μ
  BLp : ∀ m, 1 ≤ m → m ≤ 4 → MemLp (B m) 4 μ
  A'Lp : ∀ m, 1 ≤ m → m ≤ 4 → MemLp (A' m) 4 μ
  B'Lp : ∀ m, 1 ≤ m → m ≤ 4 → MemLp (B' m) 4 μ
  BNorm : ∀ m, 1 ≤ m → m ≤ 4 → eLpNorm (B m) 4 μ ≤ ENNReal.ofReal K
  A'Norm : ∀ m, 1 ≤ m → m ≤ 4 → eLpNorm (A' m) 4 μ ≤ ENNReal.ofReal K
  B'Norm : ∀ m, 1 ≤ m → m ≤ 4 → eLpNorm (B' m) 4 μ ≤ ENNReal.ofReal K
  AError : ∀ m, 1 ≤ m → m ≤ 4 → eLpNorm (A m-A' m) 4 μ ≤ ENNReal.ofReal ε
  BError : ∀ m, 1 ≤ m → m ≤ 4 → eLpNorm (B m-B' m) 4 μ ≤ ENNReal.ofReal ε
  uLp : MemLp u 2 μ
  ULp : MemLp U 2 μ
  uNorm : eLpNorm u 2 μ ≤ ENNReal.ofReal K
  uError : eLpNorm (u-U) 2 μ ≤ ENNReal.ofReal ε

/-- Replacing polynomial cutoffs costs their higher-moment tail errors. -/
theorem tilt_expansion_replacement :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
      (g K ε : ℝ) (f h F H : X → E) (e : E)
      (A B A' B' : ℕ → X → E) (W u U : X → ℝ),
    0 < g → g ≤ 1 → 1 ≤ K → K*g^2 ≤ 1 → 0 ≤ ε →
    StronglyMeasurable F → StronglyMeasurable H → Measurable W → Measurable U →
    (∀ m, StronglyMeasurable (A' m) ∧ StronglyMeasurable (B' m)) →
    (∀ m z, 1 ≤ m → m ≤ 4 → ‖A' m z‖ + ‖B' m z‖ ≤ K) →
    (∀ m k z y, Odd (m+k) → inner ℝ (A' m z) (B' k y) = 0) →
    (∀ z, |W z| ≤ K*g^2 ∧ |U z| ≤ K ∧ |W z-g^2*U z| ≤ K*g^4) →
    (∀ z, ‖F z-e-∑ m ∈ Finset.Icc 1 4, g^m • A' m z‖ ≤ K*g^5 ∧
      ‖H z-e-∑ m ∈ Finset.Icc 1 4, g^m • B' m z‖ ≤ K*g^5) →
    let ν := μ.tilted (fun z => -W z)
    IsProbabilityMeasure ν →
    TiltReplacementBudget μ ν K ε f h F H A B A' B' u U →
    let lead := spinContractedCovariance μ (A 1) (B 1)
    let corr := (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4-m))) -
      spinContractedTriple μ (A 1) (B 1) u
    |spinContractedCovariance ν f h - g^2*lead - g^4*corr| ≤ C*K^6*g^6 + 64*K^2*ε := by
  obtain ⟨C,hC,Htilt⟩ := SpinCovarianceTilt.proof
  refine ⟨C,hC,?_⟩
  intro X E _ _ _ _ μ _ g K ε f h F H e A B A' B' W u U
    hg hg' hK hsmall hε hF hH hW hU hAB hcoeff hpar hWb hTaylor ν hν D lead corr
  let _ := hν
  have htilt := Htilt μ g K F H e A' B' W U hg hg' hK hsmall hF hH hW hU
    hAB hcoeff hpar hWb hTaylor
  have htest := covariance_lp_replacement ν D.fLp D.hLp D.FLp D.HLp
    K ε (by linarith) hε D.hNorm D.FNorm D.fError D.hError
  have hp (f : X → E) : eLpNorm f 2 μ ≤ eLpNorm f 4 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hmem {j k : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 4) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      |spinContractedCovariance μ (A j) (B k) -
        spinContractedCovariance μ (A' j) (B' k)| ≤ 8*K*ε := by
    apply covariance_lp_replacement μ ((D.ALp j hj hj').mono_exponent (by norm_num))
      ((D.BLp k hk hk').mono_exponent (by norm_num))
      ((D.A'Lp j hj hj').mono_exponent (by norm_num))
      ((D.B'Lp k hk hk').mono_exponent (by norm_num)) K ε (by linarith) hε
    · exact (hp _).trans (D.BNorm k hk hk')
    · exact (hp _).trans (D.A'Norm j hj hj')
    · exact (hp _).trans (D.AError j hj hj')
    · exact (hp _).trans (D.BError k hk hk')
  have hlead := hmem (j := 1) (k := 1) (by decide) (by decide) (by decide) (by decide)
  have hsum : |(∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4-m))) -
      (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A' m) (B' (4-m)))| ≤ 24*K*ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ Finset.Icc 1 3, 8*K*ε := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨hm₁,hm₃⟩ := Finset.mem_Icc.mp hm
        exact hmem hm₁ (by omega) (by omega) (by omega)
      _ = _ := by norm_num; ring
  have ht := triple_lp_replacement μ (D.ALp 1 le_rfl (by decide))
    (D.BLp 1 le_rfl (by decide)) (D.A'Lp 1 le_rfl (by decide)) (D.B'Lp 1 le_rfl (by decide))
    D.uLp D.ULp K ε (by linarith) hε (D.BNorm 1 le_rfl (by decide))
    (D.A'Norm 1 le_rfl (by decide)) (D.B'Norm 1 le_rfl (by decide)) D.uNorm
    (D.AError 1 le_rfl (by decide)) (D.BError 1 le_rfl (by decide)) D.uError
  let l' := spinContractedCovariance μ (A' 1) (B' 1)
  let c' := (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A' m) (B' (4-m))) -
    spinContractedTriple μ (A' 1) (B' 1) U
  have hc' : |corr-c'| ≤ 24*K*ε + 24*K^2*ε := by
    dsimp [corr,c']
    rw [show (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4-m))) -
        spinContractedTriple μ (A 1) (B 1) u -
      ((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A' m) (B' (4-m))) -
        spinContractedTriple μ (A' 1) (B' 1) U) =
      ((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4-m))) -
        (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A' m) (B' (4-m)))) -
      (spinContractedTriple μ (A 1) (B 1) u -
        spinContractedTriple μ (A' 1) (B' 1) U) by ring]
    exact (abs_sub _ _).trans (add_le_add hsum ht)
  change |spinContractedCovariance ν F H - g^2*l' - g^4*c'| ≤ _ at htilt
  rw [show spinContractedCovariance ν f h - g^2*lead - g^4*corr =
      (spinContractedCovariance ν F H - g^2*l' - g^4*c') +
      (spinContractedCovariance ν f h-spinContractedCovariance ν F H) -
        (g^2*(lead-l')+g^4*(corr-c')) by ring]
  have hlast : |g^2*(lead-l')+g^4*(corr-c')| ≤ 8*K*ε + (24*K*ε + 24*K^2*ε) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g^2)]
      exact (mul_le_mul_of_nonneg_left hlead (by positivity)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg.le hg'))
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g^4)]
      exact (mul_le_mul_of_nonneg_left hc' (by positivity)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg.le hg'))
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htilt htest)) hlast)
    |>.trans ?_
  nlinarith only [mul_nonneg (show 0 ≤ K*(K-1) by nlinarith) hε]

end SigmaModel.SpinCovarianceProof
