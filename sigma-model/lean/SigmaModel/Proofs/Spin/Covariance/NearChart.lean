module

public import SigmaModel.Proofs.Spin.Covariance.ChartBudget
public import SigmaModel.Proofs.Spin.Covariance.RankOne

/-! L3678–L3698. Auxiliary chart covariance of two distinct harmonic
companions with a common pole and a common action. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource MeasureTheory
open scoped RealInnerProductSpace

/-- The two action polynomials and their Taylor error at the actual output. -/
structure CovarianceActionData {I J : Type} [Fintype I] [Fintype J]
    (dist : I ⊕ J → I ⊕ J → ℝ) (w : J → ℝ) (g σ η K : ℝ) (d : ℕ) where
  potential : (I → ℝ) → ℝ
  quadratic : (Fin 2 → I ⊕ J) → ℝ
  quartic : (Fin 4 → I ⊕ J) → ℝ
  measurable : Measurable potential
  bound : ∀ z, |potential z| ≤ K*g^2*σ^d
  incident₂ : ∀ i, spinWickIncident dist η i quadratic ≤ K
  incident₄ : ∀ i, spinWickIncident dist η i quartic ≤ K
  taylor : ∀ z, ‖z‖ ≤ σ^16 →
    |potential z-g^2*(spinWickEval quadratic (Sum.elim z w) +
      spinWickEval quartic (Sum.elim z w))| ≤ K*g^4*σ^d

/-- At fixed good output, the local error is a spatially decaying fourth-order
term plus the uniform sixth-order Taylor error. -/
theorem near_chart_covariance (n : ℕ) (hn : 3 ≤ n) (η K : ℝ) (hη : 0 < η)
    (hK : 1 ≤ K) (d₀ : ℕ) :
    ∃ C c b₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 < b₀ ∧ ∃ k : ℕ,
    ∀ b σ : ℝ, b₀ ≤ b → 1+Real.log b/2 ≤ σ → 1 < σ →
      σ ≤ 2*(1+Real.log b) → (n : ℝ) ≤ σ^2 →
      |spinNoise b| * (2*σ^20) ≤ 1/2 →
    ∀ {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
      (dist : (X × Fin n) ⊕ J → (X × Fin n) ⊕ J → ℝ)
      (d : X → X → ℝ),
      (∀ i j : X × Fin n, dist (Sum.inl i) (Sum.inl j) = d i.1 j.1) →
      ∀ (o o' : X) (e : Sph n) (P : X → X → ℝ)
        (u : X × Fin n → ℝ) (w : J → ℝ) (M : ℝ), 1 ≤ M →
      MixedChartData dist (o,⟨0,by omega⟩) (spinCovCoords n P) u w K M σ η →
      ∀ (p q : X → ℝ), (∑ x, p x) = 1 → (∑ x, q x) = 1 →
        (∑ x, Real.exp (η*d o x)*|p x|) ≤ K →
        (∑ x, Real.exp (η*d o' x)*|q x|) ≤ K →
      ∀ A : CovarianceActionData dist w (spinNoise b) σ η K d₀,
      let f := fun z => spinLinear (n := n) 1 p
        (fun x => spinChartReadAmbient e (spinNoise b) σ z x)
      let h := fun z => spinLinear (n := n) 1 q
        (fun x => spinChartReadAmbient e (spinNoise b) σ z x)
      let ν := spinChartLaw (spinCovCoords n P) u A.potential
      |spinContractedCovariance ν f h -
        spinNoise b^2*((n:ℝ)-1)*(∑ x, ∑ y, p x*P x y*q y)| ≤
        C*(spinNoise b^4*M^6*Real.exp (-c*d o o')+spinNoise b^6*σ^k) := by
  obtain ⟨η',Q,hη',hQ,Hcoef⟩ := harmonic_coefficients n hn η K hη (by linarith)
  obtain ⟨T,bt,hT,hbt,dt,Ht⟩ := harmonic_series_taylor n hn K hK
  obtain ⟨B,hB,Hg⟩ := chart_readout_global n 1 (by omega) K hK
  let η₁ := min η η'
  have hη₁ : 0 < η₁ := lt_min hη hη'
  -- `N` and `d₁` are opaque so that unification never unfolds them.
  obtain ⟨N,hNdef⟩ : ∃ N : ℝ,
      N = 1+K+Q+2*(Fintype.card (Fin 1 → Fin n) : ℝ)*Q+T+10*K^2*(1+K^2)^4 := ⟨_,rfl⟩
  have hcN : 0 ≤ 2*(Fintype.card (Fin 1 → Fin n) : ℝ)*Q := by positivity
  have haN : 0 ≤ 10*K^2*(1+K^2)^4 := by positivity
  have hN : 1 ≤ N := by linarith only [hNdef,hcN,haN,hK,hQ,hT]
  obtain ⟨d₁,hd₁def⟩ : ∃ d₁ : ℕ, d₁ = d₀+dt+100 := ⟨_,rfl⟩
  obtain ⟨C₁,b₁,hC₁,hb₁,k,Htilt⟩ := gaussian_tilt_expansion N hN d₁
  obtain ⟨c,C₂,hc,hC₂,Hcorr⟩ := mixed_correction_bound η₁ N hη₁ (by linarith)
  obtain ⟨C₄,hC₄,H₄⟩ := gaussian_growth_lp 4 4 d₁ (by decide) (by decide) N hN
  obtain ⟨C₂',hC₂',H₂⟩ := gaussian_growth_lp 2 4 d₁ (by decide) (by decide) N hN
  refine ⟨C₁+C₂*(Fintype.card (Fin 1 → Fin n) : ℝ),c,max bt b₁,by positivity,hc,
    hbt.trans_le (le_max_left _ _),k,?_⟩
  intro b σ hb hσ hσ₁ hσ' hnσ hg X J _ _ _ _ dist d hdist o o' e P u w M hM H
    p q hp hq hpB hqB A f h ν
  let o₀ : X × Fin n := (o,⟨0,by omega⟩)
  let o₁ : X × Fin n := (o',⟨0,by omega⟩)
  let V := spinCovCoords n P
  let μ := gaussianCoords u V
  let g := spinNoise b
  let U₂ := fun z : X × Fin n → ℝ => spinWickEval A.quadratic (Sum.elim z w)
  let U₄ := fun z : X × Fin n → ℝ => spinWickEval A.quartic (Sum.elim z w)
  have hKN : K ≤ N := by linarith only [hNdef,hcN,haN,hK,hQ,hT]
  have hQN : Q ≤ N := by linarith only [hNdef,hcN,haN,hK,hQ,hT]
  have hTN : T ≤ N := by linarith only [hNdef,hcN,haN,hK,hQ,hT]
  have hnonneg (x y : X) : 0 ≤ d x y := by
    rw [← hdist (x,o₀.2) (y,o₀.2)]
    exact (H.bounds.nonnegSymm _ _).1
  obtain ⟨F⟩ := Hcoef d o e σ (by linarith) (hnonneg o) p hp hpB
  obtain ⟨G⟩ := Hcoef d o' e σ (by linarith) (hnonneg o') q hq hqB
  have hpabs : (∑ x, |p x|) ≤ K := (Finset.sum_le_sum (fun x _ =>
    le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hη.le (hnonneg o x))))).trans hpB
  have hqabs : (∑ x, |q x|) ≤ K := (Finset.sum_le_sum (fun x _ =>
    le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hη.le (hnonneg o' x))))).trans hqB
  have hf := Hg e g σ (by linarith) hg p hpabs
  have hh := Hg e g σ (by linarith) hg q hqabs
  have hF := Ht b σ ((le_max_left _ _).trans hb) hσ₁ hσ' hnσ d o e η' Q p hp hpabs F
  have hG := Ht b σ ((le_max_left _ _).trans hb) hσ₁ hσ' hnσ d o' e η' Q q hq hqabs G
  have hjet (m : ℕ) (hm : m ≤ 4) (z : X × Fin n → ℝ) :
      ‖harmonicSeries F.coeff m z‖+‖harmonicSeries G.coeff m z‖ ≤
        N*σ^d₁*(1+‖z‖)^4 := by
    have Hf := harmonic_series_growth F hQ.le (hnonneg o) hη'.le m (by omega) z
    have Hg' := harmonic_series_growth G hQ.le (hnonneg o') hη'.le m (by omega) z
    have hN' : 2*(Fintype.card (Fin 1 → Fin n) : ℝ)*Q ≤ N := by
      linarith only [hNdef,hcN,haN,hK,hQ,hT]
    have hσN : N ≤ N*σ^d₁ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hσ₁.le)
    linarith only [Hf,Hg',mul_le_mul_of_nonneg_right (hN'.trans hσN)
      (by positivity : 0 ≤ (1+‖z‖)^4)]
  have hU (z : X × Fin n → ℝ) : |U₂ z|+|U₄ z| ≤ N*σ^d₁*(1+‖z‖)^4 := by
    have h₂ := action_value_growth H hK hσ₁.le hη.le (by decide : 0 < 2) (by decide)
      A.quadratic A.incident₂ z
    have h₄ := action_value_growth H hK hσ₁.le hη.le (by decide : 0 < 4) (by decide)
      A.quartic A.incident₄ z
    have hN' : 10*K^2*(1+K^2)^4 ≤ N := by
      linarith only [hNdef,hcN,haN,hK,hQ,hT]
    have hp : σ^100 ≤ σ^d₁ := pow_le_pow_right₀ hσ₁.le (by omega)
    have hb := mul_le_mul hN' hp (by positivity) (by linarith : 0 ≤ N)
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1+‖z‖)^4)]
  have hcoef (a : ℕ) (ha : a ≤ d₁) (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ N) :
      D*σ^a ≤ N*σ^d₁ := mul_le_mul hD' (pow_le_pow_right₀ hσ₁.le ha)
        (by positivity) (by linarith)
  have hbounds : GaussianTiltBounds g σ N d₁ f h (harmonic 1 (e : Amb n))
      (harmonicSeries F.coeff) (harmonicSeries G.coeff) A.potential (U₂+U₄) := by
    refine ⟨hf.1.continuous.stronglyMeasurable,hh.1.continuous.stronglyMeasurable,
      A.measurable,(joint_insertion_continuous A.quadratic w).measurable.add
        (joint_insertion_continuous A.quartic w).measurable,
      fun m => ⟨(harmonicSeries_continuous F.coeff m).stronglyMeasurable,
        (harmonicSeries_continuous G.coeff m).stronglyMeasurable⟩,
      fun z => ⟨(hf.2 z 0).1.trans hN,(hh.2 z 0).1.trans hN⟩,
      (norm_harmonic_le _ _).trans hN,fun m z _ hm => hjet m hm z,
      harmonic_series_parity (by omega) F G hσ₁ hnσ,?_,?_,?_,?_⟩
    · intro z
      have h' := hcoef d₀ (by omega) K (by linarith) hKN
      exact (A.bound z).trans (by linarith only
        [mul_le_mul_of_nonneg_right h' (sq_nonneg g)])
    · intro z
      exact (abs_add_le _ _).trans (hU z)
    · intro z hz
      have h' := hcoef d₀ (by omega) K (by linarith) hKN
      have h4 : 0 ≤ g^4 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h' h4
      exact (A.taylor z hz).trans (by
        linarith only [hmul])
    · intro z hz
      have h' := hcoef dt (by omega) T hT.le hTN
      have h'' : T*g^5*σ^dt ≤ N*σ^d₁*g^5 := by
        have hg' : 0 ≤ g := by unfold g spinNoise; positivity
        linarith only [mul_le_mul_of_nonneg_right h' (pow_nonneg hg' 5)]
      exact ⟨(hF z hz).trans h'',(hG z hz).trans h''⟩
  have hdiag (i) : V i i ≤ N := (H.bounds.diagonal i).trans hKN
  have hm (i) : |u i| ≤ N*σ^12 := (H.bounds.meanSup i).trans (by gcongr)
  have hcard : (Fintype.card (X × Fin n) : ℝ) ≤ N*σ^20 := H.fineCard.trans (by gcongr)
  have htilt := Htilt b σ ((le_max_right _ _).trans hb) hσ hσ' V u H.posDef hdiag hm hcard
    f h (harmonic 1 (e : Amb n)) (harmonicSeries F.coeff) (harmonicSeries G.coeff)
    A.potential (U₂+U₄) hbounds
  have hA₄ := (H₄ V u σ hσ₁.le H.bounds.covariance hdiag hm hcard (harmonicSeries F.coeff 1)
    (harmonicSeries_continuous F.coeff 1).stronglyMeasurable
    (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hjet 1 (by decide) z))).1
  have hB₄ := (H₄ V u σ hσ₁.le H.bounds.covariance hdiag hm hcard (harmonicSeries G.coeff 1)
    (harmonicSeries_continuous G.coeff 1).stronglyMeasurable
    (fun z => (le_add_of_nonneg_left (norm_nonneg _)).trans (hjet 1 (by decide) z))).1
  have hU₂ := (H₂ V u σ hσ₁.le H.bounds.covariance hdiag hm hcard U₂
    (joint_insertion_continuous A.quadratic w).stronglyMeasurable
    (fun z => by rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_right
      (abs_nonneg _)).trans (hU z))).1
  have hU₄ := (H₂ V u σ hσ₁.le H.bounds.covariance hdiag hm hcard U₄
    (joint_insertion_continuous A.quartic w).stronglyMeasurable
    (fun z => by rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_left
      (abs_nonneg _)).trans (hU z))).1
  have hrow (i : X × Fin n) :
      ∑ j, Real.exp (η₁*dist (Sum.inl i) (Sum.inl j))*|V i j| ≤ N :=
    (finite_row_rate_mono (V i) (fun j => dist (Sum.inl i) (Sum.inl j))
      (min_le_left _ _) (fun j => (H.bounds.nonnegSymm _ _).1)).trans
      ((H.bounds.row i).trans hKN)
  have hanchor (a : X) (v : X → ℝ) (D : HarmonicCoefficientData d a e σ η' Q v)
      (m : Fin 5) (j : Fin 1 → Fin n) :
      spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η₁ (a,o₀.2)
        (D.coeff m j) ≤ N := by
    refine (anchor_rate_mono (D.coeff m j) (fun i j => dist (Sum.inl i) (Sum.inl j))
      (a,o₀.2) (min_le_right _ _) (fun i =>
      (H.bounds.nonnegSymm _ _).1)).trans ?_
    unfold spinWickAnchor
    simp_rw [hdist]
    exact (D.anchor m j).trans hQN
  have hinsert {m : ℕ} (D : (Fin m → (X × Fin n) ⊕ J) → ℝ)
      (hD : ∀ i, spinWickIncident dist η i D ≤ K) (i) :
      spinWickIncident dist η₁ i D ≤ N :=
    (incident_rate_mono D dist i (min_le_left _ _) (fun j => (H.bounds.nonnegSymm _ _).1)).trans
      ((hD i).trans hKN)
  have hcorr := Hcorr dist H.bounds.nonnegSymm H.bounds.self H.bounds.triangle o₀ o₁ V u w M
    H.bounds.covariance hM hrow H.bounds.mean F.coeff G.coeff A.quadratic A.quartic
    (hanchor o p F) (hanchor o' q G) (hinsert _ A.incident₂) (hinsert _ A.incident₄)
    hA₄ hB₄ hU₂ hU₄
  have hlead := leading_polynomial_covariance e P H.bounds.covariance u p q
    (harmonicSeries F.coeff 1) (harmonicSeries G.coeff 1)
    (polynomial_first_rankOne (by omega) e σ (by linarith) p hp (F.coeff 1) (F.coeff 2)
      (F.represents 1) (F.represents 2))
    (polynomial_first_rankOne (by omega) e σ (by linarith) q hq (G.coeff 1) (G.coeff 2)
      (G.represents 1) (G.represents 2))
  change |spinContractedCovariance ν f h - g^2*spinContractedCovariance μ
    (harmonicSeries F.coeff 1) (harmonicSeries G.coeff 1) -
    g^4*((∑ j ∈ Finset.Icc 1 3, spinContractedCovariance μ
      (harmonicSeries F.coeff j) (harmonicSeries G.coeff (4-j))) -
      spinContractedTriple μ (harmonicSeries F.coeff 1) (harmonicSeries G.coeff 1) (U₂+U₄))| ≤ _
    at htilt
  rw [hlead] at htilt
  let corr := (∑ j ∈ Finset.Icc 1 3, spinContractedCovariance μ
      (harmonicSeries F.coeff j) (harmonicSeries G.coeff (4-j))) -
      spinContractedTriple μ (harmonicSeries F.coeff 1) (harmonicSeries G.coeff 1) (U₂+U₄)
  change |corr| ≤ _ at hcorr
  rw [hdist] at hcorr
  have ht := abs_add_le (spinContractedCovariance ν f h -
    g^2*((n:ℝ)-1)*(∑ x, ∑ y, p x*P x y*q y)-g^4*corr) (g^4*corr)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ g^4)] at ht
  change |spinContractedCovariance ν f h-g^2*(((n:ℝ)-1)*(∑ x, ∑ y, p x*P x y*q y))-g^4*corr|
    ≤ C₁*g^6*σ^k at htilt
  rw [← mul_assoc] at htilt
  have htot := mul_le_mul_of_nonneg_left hcorr (by positivity : 0 ≤ g^4)
  change |spinContractedCovariance ν f h-g^2*((n:ℝ)-1)*(∑ x, ∑ y, p x*P x y*q y)| ≤ _
  refine ht.trans ?_
  have hnon : 0 ≤ g^4*M^6*Real.exp (-c*d o o') := by positivity
  have hnon' : 0 ≤ g^6*σ^k := by
    have : 0 ≤ g := by unfold g spinNoise; positivity
    positivity
  linarith only [htilt,htot, mul_nonneg hC₁.le hnon,
    mul_nonneg (show 0 ≤ C₂*(Fintype.card (Fin 1 → Fin n) : ℝ) by positivity) hnon']

end SigmaModel.SpinCovarianceProof
