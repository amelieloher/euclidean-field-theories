module

public import SigmaModel.Proofs.Spin.Tilt.Covariance
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments

/-! L3683–L3687: using the bounded tilt expansion with polynomial coefficients. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- A local bounded Taylor expansion can be integrated using the original
polynomials, when their tails in the required moment norms are small. -/
theorem tilt_polynomial_replacement :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (g K L ε : ℝ), 0 < g → g ≤ 1 → 1 ≤ K → K*g^2 ≤ 1 → 1 ≤ L → 0 ≤ ε →
      ∀ (W U U₀ : Ω → ℝ) (f f₀ : Ω → E) (A A₀ : ℕ → Ω → E),
      Measurable W → Measurable U₀ → StronglyMeasurable f₀ →
      (∀ m, StronglyMeasurable (A₀ m)) →
      (∀ m z, 1 ≤ m → m ≤ 4 → 2*‖A₀ m z‖ ≤ K) →
      (∀ m k z y, Odd (m+k) → inner ℝ (A₀ m z) (A₀ k y) = 0) →
      (∀ z, |W z| ≤ K*g^2 ∧ |U₀ z| ≤ K ∧ |W z-g^2*U₀ z| ≤ K*g^4) →
      (∀ z, ‖f₀ z - ∑ m ∈ Finset.Icc 1 4, g^m • A₀ m z‖ ≤ K*g^5) →
      let ν := μ.tilted (fun z => -W z)
      MemLp f 2 ν → MemLp f₀ 2 ν →
      eLpNorm f 2 ν ≤ ENNReal.ofReal L → eLpNorm f₀ 2 ν ≤ ENNReal.ofReal L →
      eLpNorm (f-f₀) 2 ν ≤ ENNReal.ofReal ε →
      (∀ m, 1 ≤ m → m ≤ 4 → MemLp (A m) 4 μ ∧ MemLp (A₀ m) 4 μ ∧
        eLpNorm (A m) 4 μ ≤ ENNReal.ofReal L ∧ eLpNorm (A₀ m) 4 μ ≤ ENNReal.ofReal L ∧
        eLpNorm (A m-A₀ m) 4 μ ≤ ENNReal.ofReal ε) →
      MemLp U 2 μ → MemLp U₀ 2 μ → eLpNorm U 2 μ ≤ ENNReal.ofReal L →
      eLpNorm (U-U₀) 2 μ ≤ ENNReal.ofReal ε →
      |spinContractedCovariance ν f f - g^2*spinContractedCovariance μ (A 1) (A 1) -
        g^4*((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (A (4-m))) -
          spinContractedTriple μ (A 1) (A 1) U)| ≤ C*K^6*g^6 + 64*L^2*ε := by
  obtain ⟨C,hC,H⟩ := SpinCovarianceTilt.proof
  refine ⟨C,hC,?_⟩
  intro Ω E _ _ _ _ μ _ g K L ε hg hg₁ hK hgK hL hε W U U₀ f f₀ A A₀ hW hU₀ hf₀ hA₀
    hc hpar hpot hrem ν hf hf₀mem hfL hf₀L hdiff hAs hU hU₀mem hUL hUdiff
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hWint : Integrable (fun z => Real.exp (-W z)) μ := by
    refine (integrable_const (Real.exp (K*g^2))).mono' ((hW.neg.exp).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hpot z).1)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hWint
  have htilt := H μ g K f₀ f₀ 0 A₀ A₀ W U₀ hg hg₁ hK hgK hf₀ hf₀ hW hU₀
    (fun m => ⟨hA₀ m,hA₀ m⟩)
    (fun m z hm hm' => by rw [← two_mul]; exact hc m z hm hm') hpar hpot
    (fun z => by simpa only [zero_sub, sub_zero] using And.intro (hrem z) (hrem z))
  have hfirst := covariance_change_norm ν hf hf hf₀mem hf₀mem hL₀ hε hfL hf₀L hdiff hdiff
  have hcov (m k : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      |spinContractedCovariance μ (A m) (A k) -
        spinContractedCovariance μ (A₀ m) (A₀ k)| ≤ 8*L*ε := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hAs m hm hm'
    obtain ⟨h₆,h₇,h₈,h₉,h₁₀⟩ := hAs k hk hk'
    have hp : (2 : ℝ≥0∞) ≤ 4 := by norm_num
    exact covariance_change_norm μ (h₁.mono_exponent hp) (h₆.mono_exponent hp)
      (h₂.mono_exponent hp) (h₇.mono_exponent hp) hL₀ hε
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans h₈)
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans h₄)
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans h₅)
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans h₁₀)
  have hsum :
      |(∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (A (4-m))) -
        ∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A₀ m) (A₀ (4-m))| ≤ 24*L*ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 3, 8*L*ε := by
        apply Finset.sum_le_sum
        intro m hm
        have h := Finset.mem_Icc.mp hm
        exact hcov m (4-m) (by omega) (by omega) (by omega) (by omega)
      _ = _ := by norm_num [Nat.card_Icc]; ring
  obtain ⟨ha,h₀,haL,h₀L,haε⟩ := hAs 1 (by norm_num) (by norm_num)
  have htr := triple_change_norm μ ha ha h₀ h₀ hU hU₀mem hL₀ hε haL h₀L h₀L hUL haε haε hUdiff
  let a := spinContractedCovariance ν f f
  let a₀ := spinContractedCovariance ν f₀ f₀
  let b := spinContractedCovariance μ (A 1) (A 1)
  let b₀ := spinContractedCovariance μ (A₀ 1) (A₀ 1)
  let p := ∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (A (4-m))
  let p₀ := ∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A₀ m) (A₀ (4-m))
  let t := spinContractedTriple μ (A 1) (A 1) U
  let t₀ := spinContractedTriple μ (A₀ 1) (A₀ 1) U₀
  change |a₀-g^2*b₀-g^4*(p₀-t₀)| ≤ C*K^6*g^6 at htilt
  change |a-g^2*b-g^4*(p-t)| ≤ _
  rw [show a-g^2*b-g^4*(p-t) = (a₀-g^2*b₀-g^4*(p₀-t₀))+
    ((a-a₀)+g^2*(b₀-b)+g^4*(p₀-p+t-t₀)) by ring]
  refine (abs_add_le _ _).trans (add_le_add htilt ?_)
  have hbb : |g^2*(b₀-b)| ≤ 8*L*ε := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg g),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg₁) (abs_nonneg _)).trans
      (by simpa [b,b₀] using hcov 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hpp : |g^4*(p₀-p+t-t₀)| ≤ 24*L*ε+24*L^2*ε := by
    rw [abs_mul,abs_of_nonneg (by positivity),show p₀-p+t-t₀ = (p₀-p)+(t-t₀) by ring]
    refine (mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg₁) (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_sub_comm]; exact hsum) htr)
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hfirst hbb)) hpp)).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg hL₀ hε)]

end SigmaModel.SpinSameAncestor
