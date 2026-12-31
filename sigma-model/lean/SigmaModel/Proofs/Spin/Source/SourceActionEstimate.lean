module

public import SigmaModel.Proofs.Spin.Source.SourceJointBounds
public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# Uniform action insertions for one leading source coefficient
L3483–L3489. The true action, its translation score, and the two
ordered action polynomials are all evaluated in the same chart.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- The action and score covariances of a leading coefficient are of order
two in the noise, with a sixth-power size bound. -/
theorem source_action_estimate (m d : ℕ) (hm : 0 < m) (hm' : m ≤ 2)
    (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (dist : I ⊕ J → I ⊕ J → ℝ) (o : I) (P : Matrix I I ℝ)
        (u h : I → ℝ) (w v : J → ℝ) (M : ℝ), 1 ≤ M →
        SourceJointBounds dist o P u h w v K M σ η →
        ∀ (A : (Fin m → I) → ℝ) (D₂ : (Fin 2 → I ⊕ J) → ℝ)
          (D₄ : (Fin 4 → I ⊕ J) → ℝ),
          spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o A ≤ K →
          (∀ i, spinWickIncident dist η i D₂ ≤ K) →
          (∀ i, spinWickIncident dist η i D₄ ≤ K) →
          ∀ (W s : (I → ℝ) → ℝ), Continuous W → Continuous s →
          (∀ z, |W z| + |s z| ≤ K * σ ^ d) →
          let a := fun z => spinWickEval D₂ (Sum.elim z w) + spinWickEval D₄ (Sum.elim z w)
          let da := fun z => fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v) +
            fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v)
          (∀ z, ‖z‖ ≤ σ ^ 16 →
            |W z - spinNoise b ^ 2 * a z| + |s z - spinNoise b ^ 2 * da z| ≤
              K * spinNoise b ^ 4 * σ ^ d) →
          let μ := gaussianCoords u P
          let f := spinWickEval A
          let df := fun z => fderiv ℝ f z h
          let R := C * spinNoise b ^ 2 * M ^ 6
          |scalarCov μ W f| ≤ R ∧ |scalarCov μ W df| ≤ R ∧ |scalarCov μ s f| ≤ R := by
  obtain ⟨C₂, hC₂, H₂⟩ := joint_polynomial_insertions m 2 2 η K hη (by linarith)
  obtain ⟨C₄, hC₄, H₄⟩ := joint_polynomial_insertions m 4 2 η K hη (by linarith)
  obtain ⟨Cₘ, hCₘ, Hm⟩ := scalar_polynomial_moments m 2 hm η K hη (by linarith)
  let B := K + 15 * K ^ 2 * (1 + K ^ 2) ^ 4
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ 15 * K ^ 2 * (1 + K ^ 2) ^ 4 by positivity]
  let d' := d + 100
  obtain ⟨Cᵣ, br, q, hCᵣ, hbr, Hr⟩ := action_residual_moments B hB d' 4 (by decide)
  obtain ⟨bs, hbs, Hs⟩ := noise_mul_log_pow_small q (ε := Cᵣ⁻¹) (inv_pos.mpr hCᵣ)
  let C := 1 + (C₂ + C₄) * K ^ 2 + Cₘ * K
  have hC : 1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ (C₂ + C₄) * K ^ 2 + Cₘ * K by positivity]
  refine ⟨2 * C + C ^ 2, max br bs, by positivity, hbr.trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hσ' I J _ _ _ _ dist o P u h w v M hM H A D₂ D₄ hA hD₂ hD₄
    W s hW hs hWb a da hlocal μ f df R
  have hσ₁ : 1 ≤ σ := by
    linarith [Real.log_nonneg (hbr.trans_le ((le_max_left _ _).trans hb)).le]
  have hbpos : 0 < b := by linarith [hbr.trans_le ((le_max_left _ _).trans hb)]
  have hg₀ : 0 < spinNoise b := by unfold spinNoise; positivity
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by
      nlinarith [hbr.trans_le ((le_max_left _ _).trans hb)]))
  have hK₀ : 0 ≤ K := by linarith
  have hKB : K ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ 15 * K ^ 2 * (1 + K ^ 2) ^ 4 by positivity]
  have hcard : (Fintype.card I : ℝ) ≤ K * σ ^ 20 := by
    have h := H.card
    rw [Fintype.card_sum, Nat.cast_add] at h
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  let a₂ := fun z : I → ℝ => spinWickEval D₂ (Sum.elim z w)
  let a₄ := fun z : I → ℝ => spinWickEval D₄ (Sum.elim z w)
  let da₂ := fun z : I → ℝ => fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v)
  let da₄ := fun z : I → ℝ => fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v)
  have hcont {k : ℕ} (B : (Fin k → I ⊕ J) → ℝ) : ContDiff ℝ 2 (spinWickEval B) := by
    unfold spinWickEval
    fun_prop
  have hcA : ContDiff ℝ 2 f := by unfold f spinWickEval; fun_prop
  have hcR : Continuous (fun z : I → ℝ => Sum.elim z w) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_apply i
    | inr i => exact continuous_const
  have ha₂ : Continuous a₂ := (hcont D₂).continuous.comp hcR
  have ha₄ : Continuous a₄ := (hcont D₄).continuous.comp hcR
  have hda₂ : Continuous da₂ :=
    (((hcont D₂).continuous_fderiv (by norm_num)).comp hcR).clm_apply continuous_const
  have hda₄ : Continuous da₄ :=
    (((hcont D₄).continuous_fderiv (by norm_num)).comp hcR).clm_apply continuous_const
  have hf : Continuous f := hcA.continuous
  have hdf : Continuous df := (hcA.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ha : Continuous a := ha₂.add ha₄
  have hda : Continuous da := hda₂.add hda₄
  have hsum (z : I → ℝ) := source_joint_global hm hm' K M σ η hK hσ₁ hη
    dist o P u h w v H A D₂ D₄ hA hD₂ hD₄ z
  have hglobal (z : I → ℝ) :
      |W z| + |s z| + |a z| + |da z| + |f z| + |df z| ≤ B * σ ^ d' * (1 + ‖z‖) ^ 4 := by
    have hpow := pow_le_pow_right₀ hσ₁ (show d ≤ d' by dsimp [d']; omega)
    have hpow' := pow_le_pow_right₀ hσ₁ (show 100 ≤ d' by dsimp [d']; omega)
    have h₁ := (hWb z).trans (mul_le_mul_of_nonneg_left hpow hK₀)
    have h₂ := le_mul_of_one_le_right (show 0 ≤ K * σ ^ d' by positivity)
      (one_le_pow₀ (show 1 ≤ 1 + ‖z‖ by linarith [norm_nonneg z]) (n := 4))
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow'
      (show 0 ≤ 15 * K ^ 2 * (1 + K ^ 2) ^ 4 by positivity))
      (pow_nonneg (show 0 ≤ 1 + ‖z‖ by positivity) 4)
    dsimp only [B]
    have H' := hsum z
    change |a z| + |da z| + |f z| + |df z| ≤
      15 * K ^ 2 * (1 + K ^ 2) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4 at H'
    have hle := add_le_add (h₁.trans h₂) (H'.trans h₃)
    linarith only [hle]
  have hlocal' (z : I → ℝ) (hz : ‖z‖ ≤ σ ^ 16) :
      |W z - spinNoise b ^ 2 * a z| + |s z - spinNoise b ^ 2 * da z| ≤
        B * spinNoise b ^ 4 * σ ^ d' := by
    refine (hlocal z hz).trans ?_
    gcongr
    omega
  obtain ⟨hRi, hRm⟩ := Hr b σ ((le_max_left _ _).trans hb) hσ hσ' P u H.covariance
    (fun i => (H.diagonal i).trans hKB)
    (fun i => (H.meanSup i).trans (mul_le_mul_of_nonneg_right hKB (by positivity)))
    (hcard.trans (mul_le_mul_of_nonneg_right hKB (by positivity)))
    W s a da f df hW hs ha hda hf hdf hglobal hlocal'
  let ε := Cᵣ * spinNoise b ^ 4 * σ ^ q
  have hsmall : ε ≤ C * spinNoise b ^ 2 := by
    have hh := Hs b σ ((le_max_right _ _).trans hb) (zero_le_one.trans hσ₁) hσ'
    have H' : Cᵣ * (spinNoise b * σ ^ q) ≤ 1 := (le_inv_mul_iff₀ hCᵣ).mp (by simpa using hh)
    have hg := mul_le_mul_of_nonneg_left hg₁ (pow_nonneg hg₀.le 2)
    have hh' := mul_le_mul_of_nonneg_right H' (pow_nonneg hg₀.le 3)
    dsimp only [ε]
    nlinarith only [hh', hg, mul_le_mul_of_nonneg_right hC (pow_nonneg hg₀.le 2)]
  have hbound (F : (I → ℝ) → ℝ)
      (hF : ∀ z, |F z| ≤ |W z| + |s z| + |a z| + |da z| + |f z| + |df z|) :
      ∀ z, |F z| ≤ (B * σ ^ d') * (1 + ‖z‖) ^ 4 := fun z => (hF z).trans (hglobal z)
  -- The rest of the proof uses the same free-law coefficient and covariance estimates.
  have hF := Hm P u h H.covariance H.diagonal (fun i j => dist (Sum.inl i) (Sum.inl j))
    o (fun i => (H.nonnegSymm _ _).1) M hM (fun i => H.mean (Sum.inl i))
      (fun i => H.direction (Sum.inl i)) A
  dsimp only at hF
  have hfm : (∫ z, |f z| ∂μ) ≤ C * M ^ m := hF.2.2.1.trans (by
    gcongr
    dsimp only [C]
    nlinarith only [show 0 ≤ (C₂ + C₄) * K ^ 2 by positivity,
      mul_le_mul_of_nonneg_left hA hCₘ.le])
  have hdfm : (∫ z, |df z| ∂μ) ≤ C * M ^ m := hF.2.2.2.trans (by
    gcongr
    dsimp only [C]
    nlinarith only [show 0 ≤ (C₂ + C₄) * K ^ 2 by positivity,
      mul_le_mul_of_nonneg_left hA hCₘ.le])
  have h₂cov := H₂ dist H.nonnegSymm H.self H.triangle o P u h w v M H.covariance
    hM H.row H.mean H.direction A D₂ K hK₀ hD₂
  have h₄cov := H₄ dist H.nonnegSymm H.self H.triangle o P u h w v M H.covariance
    hM H.row H.mean H.direction A D₄ K hK₀ hD₄
  have hcomp₂ (z : I → ℝ) : |a₂ z| + |da₂ z| ≤ B * σ ^ d' * (1 + ‖z‖) ^ 4 := by
    refine (source_joint_component_growth (by decide : 0 < 2) (by decide : 2 ≤ 4)
      K M σ η hK hσ₁ hη dist o P u h w v H D₂ hD₂ z).trans ?_
    gcongr
    · dsimp only [B]
      nlinarith only [hK₀, show 0 ≤ K ^ 2 * (1 + K ^ 2) ^ 4 by positivity]
    · dsimp [d']; omega
  have hcomp₄ (z : I → ℝ) : |a₄ z| + |da₄ z| ≤ B * σ ^ d' * (1 + ‖z‖) ^ 4 := by
    refine (source_joint_component_growth (by decide : 0 < 4) (by decide : 4 ≤ 4)
      K M σ η hK hσ₁ hη dist o P u h w v H D₄ hD₄ z).trans ?_
    gcongr
    · dsimp only [B]
      nlinarith only [hK₀, show 0 ≤ K ^ 2 * (1 + K ^ 2) ^ 4 by positivity]
    · dsimp [d']; omega
  have hbf := hbound f (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hbdf := hbound df (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hbW := hbound W (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hbs := hbound s (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hba := hbound a (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hbda := hbound da (fun z => by
    linarith only [abs_nonneg (W z), abs_nonneg (s z), abs_nonneg (a z),
      abs_nonneg (da z), abs_nonneg (f z), abs_nonneg (df z)])
  have hb₂ (z : I → ℝ) := (le_add_of_nonneg_right (abs_nonneg (da₂ z))).trans (hcomp₂ z)
  have hb₄ (z : I → ℝ) := (le_add_of_nonneg_right (abs_nonneg (da₄ z))).trans (hcomp₄ z)
  have hbd₂ (z : I → ℝ) := (le_add_of_nonneg_left (abs_nonneg (a₂ z))).trans (hcomp₂ z)
  have hbd₄ (z : I → ℝ) := (le_add_of_nonneg_left (abs_nonneg (a₄ z))).trans (hcomp₄ z)
  have hI (F G : (I → ℝ) → ℝ) (hf : Continuous F) (hg : Continuous G)
      (hF : ∀ z, |F z| ≤ B * σ ^ d' * (1 + ‖z‖) ^ 4)
      (hG : ∀ z, |G z| ≤ B * σ ^ d' * (1 + ‖z‖) ^ 4) :=
    chart_growth_integrable P u F G hf hg (B * σ ^ d') 4 (by positivity) hF hG
  have hWf := hI W f hW hf hbW hbf
  have hWdf := hI W df hW hdf hbW hbdf
  have hsf := hI s f hs hf hbs hbf
  have haf := hI a f ha hf hba hbf
  have hadf := hI a df ha hdf hba hbdf
  have hdaf := hI da f hda hf hbda hbf
  have hreplace := action_covariance_replacement μ W s a da f df (spinNoise b)
    hWf.1 hsf.1 haf.1 hdaf.1 hF.1 hF.2.1 hWf.2 hWdf.2 hsf.2
      haf.2 hadf.2 hdaf.2 hRi
  have hRm' : (∫ z, (|W z - spinNoise b ^ 2 * a z| +
    |s z - spinNoise b ^ 2 * da z|) * (1 + |f z| + |df z|) ∂μ) ≤ ε := hRm
  have hreplace' :
      |scalarCov μ W f - spinNoise b ^ 2 * scalarCov μ a f| ≤
        ε * (1 + ∫ z, |f z| ∂μ) ∧
      |scalarCov μ W df - spinNoise b ^ 2 * scalarCov μ a df| ≤
        ε * (1 + ∫ z, |df z| ∂μ) ∧
      |scalarCov μ s f - spinNoise b ^ 2 * scalarCov μ da f| ≤
        ε * (1 + ∫ z, |f z| ∂μ) := by
    have hf₀ : 0 ≤ ∫ z, |f z| ∂μ := integral_nonneg fun z => abs_nonneg _
    have hdf₀ : 0 ≤ ∫ z, |df z| ∂μ := integral_nonneg fun z => abs_nonneg _
    exact ⟨hreplace.1.trans (mul_le_mul_of_nonneg_right hRm' (by linarith)),
      hreplace.2.1.trans (mul_le_mul_of_nonneg_right hRm' (by linarith)),
      hreplace.2.2.trans (mul_le_mul_of_nonneg_right hRm' (by linarith))⟩
  have h₂b : C₂ * spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o A *
      K * M ^ (m + 2) ≤ C₂ * K ^ 2 * M ^ 6 := by
    calc
      _ ≤ C₂ * K * K * M ^ 6 := by gcongr; omega
      _ = _ := by ring
  have h₄b : C₄ * spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o A *
      K * M ^ (m + 4) ≤ C₄ * K ^ 2 * M ^ 6 := by
    calc
      _ ≤ C₄ * K * K * M ^ 6 := by gcongr; omega
      _ = _ := by ring
  have hsumCov (s t F : (I → ℝ) → ℝ) (hF : Integrable F μ)
      (hs : Integrable s μ) (ht : Integrable t μ)
      (hsF : Integrable (fun z => s z * F z) μ)
      (htF : Integrable (fun z => t z * F z) μ)
      (h₁ : |scalarCov μ s F| ≤ C₂ * K ^ 2 * M ^ 6)
      (h₂ : |scalarCov μ t F| ≤ C₄ * K ^ 2 * M ^ 6) :
      |scalarCov μ (fun z => s z + t z) F| ≤ C * M ^ 6 := by
    rw [scalarCov_add_left μ s t F hF hs ht hsF htF]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hle : (C₂ + C₄) * K ^ 2 ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ Cₘ * K by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right hle (pow_nonneg (show 0 ≤ M by linarith) 6)]
  have h₂f := hI a₂ f ha₂ hf hb₂ hbf
  have h₄f := hI a₄ f ha₄ hf hb₄ hbf
  have h₂df := hI a₂ df ha₂ hdf hb₂ hbdf
  have h₄df := hI a₄ df ha₄ hdf hb₄ hbdf
  have hd₂f := hI da₂ f hda₂ hf hbd₂ hbf
  have hd₄f := hI da₄ f hda₄ hf hbd₄ hbf
  have hcov : |scalarCov μ a f| ≤ C * M ^ 6 ∧
      |scalarCov μ a df| ≤ C * M ^ 6 ∧ |scalarCov μ da f| ≤ C * M ^ 6 :=
    ⟨hsumCov a₂ a₄ f hF.1 h₂f.1 h₄f.1 h₂f.2 h₄f.2
      (h₂cov.1.trans h₂b) (h₄cov.1.trans h₄b),
    hsumCov a₂ a₄ df hF.2.1 h₂df.1 h₄df.1 h₂df.2 h₄df.2
      (h₂cov.2.1.trans h₂b) (h₄cov.2.1.trans h₄b),
    hsumCov da₂ da₄ f hF.1 hd₂f.1 hd₄f.1 hd₂f.2 hd₄f.2
      (h₂cov.2.2.trans h₂b) (h₄cov.2.2.trans h₄b)⟩
  exact action_covariance_power μ W s a da f df (spinNoise b) M C ε m hm' hM
    (zero_le_one.trans hC) hsmall hfm hdfm hcov hreplace'

end SigmaModel.SpinSource
