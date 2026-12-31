module

public import SigmaModel.Proofs.Spin.SameAncestor.TailReplacement
public import SigmaModel.Proofs.Spin.SameAncestor.CutoffData

/-! The local Gaussian tilt expansion with polynomial tails (L3683–L3687). -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinContraction
open scoped ENNReal RealInnerProductSpace

private theorem tilted_norm_two {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {W : Ω → ℝ} [IsProbabilityMeasure μ] (hW : Measurable W)
    (h : ∀ z, |W z| ≤ 1) (f : Ω → E) :
    eLpNorm f 2 (μ.tilted fun z => -W z) ≤ ENNReal.ofReal (Real.exp 2)*eLpNorm f 2 μ := by
  have H := eLpNorm_le_of_measure_le_smul (p := 2) (f := f) (bounded_tilt_measure μ W hW h)
  refine H.trans ?_
  change ENNReal.ofReal (Real.exp 2) ^ (1 / (2:ℝ≥0∞)).toReal * _ ≤ _
  apply mul_le_mul_left
  refine (ENNReal.rpow_le_rpow_of_exponent_le (by
    rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp (by norm_num)) ?_).trans_eq
    (ENNReal.rpow_one _)
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

private theorem error_scale {L g C : ℝ} (hL : 1 ≤ L) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hC : 0 ≤ C) (hs : L^6*g ≤ 1) :
    C*L^6*g^6 + 64*L^2*(Real.exp 2*g^8) ≤ (C+64*Real.exp 2)*g^5 := by
  have hg₃ : g^3 ≤ g := calc
    g^3 = g*g^2 := by ring
    _ ≤ g*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hg hg₁) hg
    _ = g := mul_one g
  have hL₂g : L^2*g^3 ≤ 1 :=
    (mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) hg₃
      (by positivity) (by positivity)).trans hs
  calc
    _ = C*(L^6*g)*g^5+64*Real.exp 2*(L^2*g^3)*g^5 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C*g^5),
      mul_le_mul_of_nonneg_right hL₂g (by positivity : 0 ≤ 64*Real.exp 2*g^5)]

/-- Integrate the local expansion while retaining the original polynomial
coefficients in the leading variance and the quartic correction. -/
theorem gaussian_local_tilt (K : ℝ) (hK : 1 ≤ K) (h m : ℕ) (hm : 0 < m) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      ∀ {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [CompleteSpace E],
      ∀ (P : Matrix I I ℝ) (u : I → ℝ),
        P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K*σ^12) →
        (Fintype.card I : ℝ) ≤ K*σ^20 →
        ∀ (f : (I → ℝ) → E) (A : ℕ → (I → ℝ) → E) (U W : (I → ℝ) → ℝ),
        StronglyMeasurable f → (∀ j, StronglyMeasurable (A j)) → Measurable W → Measurable U →
        (∀ z, ‖f z‖ ≤ K*σ^h*(1+‖z‖)^m) →
        (∀ j z, 1 ≤ j → j ≤ 4 → ‖A j z‖ ≤ K*σ^h*(1+‖z‖)^m) →
        (∀ z, |U z| ≤ K*σ^h*(1+‖z‖)^m) →
        (∀ z, |W z| ≤ K*spinNoise b^2*σ^h) →
        (∀ j k z y, ‖z‖ ≤ σ^16 → ‖y‖ ≤ σ^16 → 1 ≤ j → j ≤ 4 →
          1 ≤ k → k ≤ 4 → Odd (j+k) → inner ℝ (A j z) (A k y) = 0) →
        (∀ z, ‖z‖ ≤ σ^16 → |W z-spinNoise b^2*U z| ≤ K*spinNoise b^4*σ^h) →
        (∀ z, ‖z‖ ≤ σ^16 →
          ‖f z-∑ j ∈ Finset.Icc 1 4, spinNoise b^j • A j z‖ ≤ K*spinNoise b^5*σ^h) →
        let μ := gaussianCoords u P
        |spinContractedCovariance (μ.tilted fun z => -W z) f f -
          spinNoise b^2*spinContractedCovariance μ (A 1) (A 1) -
          spinNoise b^4*((∑ j ∈ Finset.Icc 1 3, spinContractedCovariance μ (A j) (A (4-j))) -
            spinContractedTriple μ (A 1) (A 1) U)| ≤ C*spinNoise b^5 := by
  let K' := 2*K
  have hK' : 1 ≤ K' := by dsimp [K']; linarith only [hK]
  obtain ⟨C₂,b₂,d₂,hC₂,hb₂,H₂⟩ := gaussian_tail_norms K' hK' m h 2 8 (by norm_num) hm
  obtain ⟨C₄,b₄,d₄,hC₄,hb₄,H₄⟩ := gaussian_tail_norms K' hK' m h 4 8 (by norm_num) hm
  -- `B`, `d`, `g`, `L` are opaque so that unification never unfolds them.
  obtain ⟨B,hBdef⟩ : ∃ B : ℝ, B = 1+2*K*2^m+Real.exp 2*C₂+C₄ := ⟨_,rfl⟩
  obtain ⟨d,hddef⟩ : ∃ d : ℕ, d = max (h+16*m) (max d₂ d₄) := ⟨_,rfl⟩
  have hB₁ : 0 ≤ 2*K*2^m := by positivity
  have hB₂ : 0 ≤ Real.exp 2*C₂ := by positivity
  have hB : 1 ≤ B := by linarith only [hBdef,hB₁,hB₂,hC₄]
  obtain ⟨bs,hbs,Hs⟩ := noise_mul_log_pow_small (6*d) (ε := (B^6)⁻¹) (by positivity)
  obtain ⟨Ct,hCt,Ht⟩ := tilt_polynomial_replacement
  refine ⟨Ct+64*Real.exp 2,max b₂ (max b₄ bs),by positivity,
    hb₂.trans_le (le_max_left _ _),?_⟩
  intro b σ hb hσ hσ' I E _ _ _ _ _ P u hP hdiag hu hcard f A U W hf hA hW hU
    hfB hAB hUB hWB hpar hpot hrem μ
  have hb₁ : 1 < b := hb₂.trans_le ((le_max_left _ _).trans hb)
  obtain ⟨g,hgdef⟩ : ∃ g : ℝ, g = spinNoise b := ⟨_,rfl⟩
  have hg : 0 < g := hgdef ▸ inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans hb₁))
  have hg₁ : g ≤ 1 := hgdef ▸ inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb₁.le)
  have hσ₁ : 1 ≤ σ := by linarith only [hσ,Real.log_nonneg hb₁.le]
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ₁
  obtain ⟨L,hLdef⟩ : ∃ L : ℝ, L = B*σ^d := ⟨_,rfl⟩
  have hL : 1 ≤ L := hLdef ▸ one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hσ₁)
  have hsmall : L^6*g ≤ 1 := by
    have hs := Hs b σ ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) hσ₀ hσ'
    rw [← hgdef] at hs
    have he : B^6*(g*σ^(6*d)) ≤ 1 :=
      (le_inv_mul_iff₀ (pow_pos (zero_lt_one.trans_le hB) 6)).mp (by simpa only [mul_one] using hs)
    rw [hLdef,mul_pow,←pow_mul,Nat.mul_comm d 6]
    convert he using 1
    ring
  have hLg : L*g^2 ≤ 1 := by
    calc
      _ ≤ L^6*g := by
        gcongr
        · exact le_self_pow₀ hL (by norm_num)
        · rw [pow_two]; exact mul_le_of_le_one_right hg.le hg₁
      _ ≤ _ := hsmall
  have hLh : K*σ^h ≤ L := by
    rw [hLdef]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hσ₁ ?_) (by positivity) (by positivity)
    · have h2 : 2*K ≤ 2*K*2^m := le_mul_of_one_le_right
        (mul_nonneg zero_le_two (zero_le_one.trans hK)) (one_le_pow₀ one_le_two)
      linarith only [hBdef,h2,hK,hB₂,hC₄]
    · omega
  rw [← hgdef] at hWB hpot hrem ⊢
  have hWsmall (z) : |W z| ≤ 1 := (hWB z).trans (by
    rw [show K*g^2*σ^h = (K*σ^h)*g^2 by ring]
    exact (mul_le_mul_of_nonneg_right hLh (sq_nonneg g)).trans hLg)
  let s : Set (I → ℝ) := {z | ‖z‖ ≤ σ^16}
  have hs : MeasurableSet s := measurableSet_le continuous_norm.measurable measurable_const
  let f₀ := s.indicator f
  let A₀ := fun j => if 1 ≤ j ∧ j ≤ 4 then s.indicator (A j) else 0
  let U₀ := fun z => if z ∈ s then U z else W z/g^2
  let ν := μ.tilted (fun z => -W z)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hLgood (z : I → ℝ) (hz : z ∈ s) :
      2*(K*σ^h*(1+‖z‖)^m) ≤ L := by
    have hz' : 1+‖z‖ ≤ 2*σ^16 := by
      change ‖z‖ ≤ σ^16 at hz
      linarith only [hz,one_le_pow₀ hσ₁ (n := 16)]
    calc
      _ ≤ 2*(K*σ^h*(2*σ^16)^m) := by gcongr
      _ = (2*K*2^m)*σ^(h+16*m) := by rw [mul_pow,←pow_mul,pow_add]; ring
      _ ≤ _ := by
        rw [hLdef]
        apply mul_le_mul
        · linarith only [hBdef,hB₂,hC₄]
        · exact pow_le_pow_right₀ hσ₁ (by omega)
        · positivity
        · exact zero_le_one.trans hB
  obtain ⟨hf₀,hA₀,hU₀,hcoeff,hpar₀,hpot₀,hrem₀⟩ :=
    cutoff_polynomial s hs g L hg (zero_le_one.trans hL) f A U W hf hA hU hW
      (fun j z hj hj' hz => (mul_le_mul_of_nonneg_left (hAB j z hj hj') (by norm_num)).trans
        (hLgood z hz))
      (fun z hz => (hUB z).trans (by linarith only [hLgood z hz,hUB z,abs_nonneg (U z)]))
      (fun z => (hWB z).trans (by
        rw [mul_comm K (g^2),mul_assoc,mul_comm (g^2)]
        exact mul_le_mul_of_nonneg_right hLh (sq_nonneg g)))
      hpar
      (fun z hz => (hpot z hz).trans (by
        rw [mul_comm K (g^4),mul_assoc,mul_comm (g^4)]
        exact mul_le_mul_of_nonneg_right hLh (by positivity)))
      (fun z hz => (hrem z hz).trans (by
        rw [mul_comm K (g^5),mul_assoc,mul_comm (g^5)]
        exact mul_le_mul_of_nonneg_right hLh (by positivity)))
  have hKK' : K ≤ K' := by dsimp [K']; linarith only [hK]
  have hdiag' := fun i => (hdiag i).trans hKK'
  have hu' : ∀ i, |u i| ≤ K'*σ^12 := fun i => (hu i).trans (by
    apply mul_le_mul_of_nonneg_right hKK' (pow_nonneg hσ₀ _))
  have hcard' : (Fintype.card I : ℝ) ≤ K'*σ^20 := hcard.trans (by
    apply mul_le_mul_of_nonneg_right hKK' (pow_nonneg hσ₀ _))
  have H₂' {E' : Type} [NormedAddCommGroup E'] := H₂ b σ ((le_max_left _ _).trans hb)
    hσ hσ' P u (E := E') hP hdiag' hu' hcard'
  have H₄' {E' : Type} [NormedAddCommGroup E'] := H₄ b σ
    ((le_max_left _ _).trans ((le_max_right _ _).trans hb)) hσ hσ'
    P u (E := E') hP hdiag' hu' hcard'
  let Bd := fun z : I → ℝ => K*σ^h*(1+‖z‖)^m
  have H2 {E' : Type} [NormedAddCommGroup E'] (F : (I → ℝ) → E')
      (hF : AEStronglyMeasurable F μ) (hFB : ∀ z, ‖F z‖ ≤ 2*Bd z) :=
    H₂' F hF (fun z => (hFB z).trans_eq (by dsimp [Bd,K']; ring))
  have H4 {E' : Type} [NormedAddCommGroup E'] (F : (I → ℝ) → E')
      (hF : AEStronglyMeasurable F μ) (hFB : ∀ z, ‖F z‖ ≤ 2*Bd z) :=
    H₄' F hF (fun z => (hFB z).trans_eq (by dsimp [Bd,K']; ring))
  simp only [← hgdef] at H2 H4
  have hC2L : Real.exp 2*(C₂*σ^d₂) ≤ L := by
    rw [← mul_assoc,hLdef]
    apply mul_le_mul
    · linarith only [hBdef,hB₁,hC₄]
    · exact pow_le_pow_right₀ hσ₁ (by omega)
    · positivity
    · exact zero_le_one.trans hB
  have hC4L : C₄*σ^d₄ ≤ L := by
    rw [hLdef]
    apply mul_le_mul
    · linarith only [hBdef,hB₁,hB₂]
    · exact pow_le_pow_right₀ hσ₁ (by omega)
    · positivity
    · exact zero_le_one.trans hB
  have hf₀B (z) : ‖f₀ z‖ ≤ Bd z := by
    by_cases hz : z ∈ s
    · simpa [f₀,hz,Bd] using hfB z
    · simp [f₀,hz,Bd]; positivity
  have hFpair := pair_tail_norm μ ν 2 s Bd (C₂*σ^d₂) (g^8) (Real.exp 2) L
    (Real.exp_nonneg _) hC2L H2 (tilted_norm_two hW hWsmall) f f₀ hf hf₀ hfB hf₀B
    (fun z hz => (Set.indicator_of_mem hz f).symm)
  have hAs (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :
      MemLp (A j) 4 μ ∧ MemLp (A₀ j) 4 μ ∧
        eLpNorm (A j) 4 μ ≤ ENNReal.ofReal L ∧ eLpNorm (A₀ j) 4 μ ≤ ENNReal.ofReal L ∧
        eLpNorm (A j-A₀ j) 4 μ ≤ ENNReal.ofReal (Real.exp 2*g^8) := by
    have hA₀B (z) : ‖A₀ j z‖ ≤ Bd z := by
      simp only [A₀,ite_eq_left (And.intro hj hj'),Bd]
      by_cases hz : z ∈ s
      · simpa [hz] using hAB j z hj hj'
      · simp [hz]; positivity
    have h := pair_tail_norm μ μ 4 s Bd (C₄*σ^d₄) (g^8) 1 L zero_le_one
      (by simpa using hC4L) H4 (fun F => by simp) (A j) (A₀ j) (hA j) (hA₀ j)
      (fun z => hAB j z hj hj') hA₀B (fun z hz => by simp [A₀,hj,hj',hz])
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) (pow_nonneg hg.le 8)
  have hU₀B (z) : |U₀ z| ≤ K*σ^h*(1+‖z‖)^m := by
    by_cases hz : z ∈ s
    · simpa [U₀,hz] using hUB z
    · dsimp [U₀]
      rw [ite_eq_right hz,abs_div,abs_of_nonneg (sq_nonneg g)]
      have h : |W z|/g^2 ≤ K*σ^h := (div_le_iff₀ (sq_pos_of_pos hg)).2
        ((hWB z).trans_eq (by ring))
      exact h.trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))))
  have hUbound : C₂*σ^d₂ ≤ L :=
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))).trans hC2L
  have hUpair := pair_tail_norm μ μ 2 s Bd (C₂*σ^d₂) (g^8) 1 L zero_le_one
    (by simpa using hUbound) H2 (fun F => by simp) U U₀ hU.stronglyMeasurable
    hU₀.stronglyMeasurable (fun z => by rw [Real.norm_eq_abs]; exact hUB z)
    (fun z => by rw [Real.norm_eq_abs]; exact hU₀B z) (fun z hz => by simp [U₀,hz])
  have hUdiff' : eLpNorm (U-U₀) 2 μ ≤ ENNReal.ofReal (Real.exp 2*g^8) :=
    hUpair.2.2.2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) (pow_nonneg hg.le 8)))
  have hFinal := Ht μ g L L (Real.exp 2*g^8) hg hg₁ hL hLg hL (by positivity)
    W U U₀ f f₀ A A₀ hW hU₀ hf₀ hA₀ hcoeff hpar₀ hpot₀ hrem₀
    hFpair.1 hFpair.2.1 hFpair.2.2.1 hFpair.2.2.2.1
    hFpair.2.2.2.2 hAs hUpair.1 hUpair.2.1 hUpair.2.2.1 hUdiff'
  exact hFinal.trans (error_scale hL hg.le hg₁ hCt.le hsmall)

end SigmaModel.SpinSameAncestor


