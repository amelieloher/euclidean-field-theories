module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import SigmaModel.Proofs.Spin.SameAncestor.Coefficients
public import SigmaModel.Proofs.Spin.Source.Insertion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Component contraction of Gaussian polynomial covariances, L3685–L3697 and L3727. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory Bg SpinSource
open scoped RealInnerProductSpace

private theorem wickEval_memLp {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    MemLp (spinWickEval A) 2 (gaussianCoords u P) := by
  rw [memLp_two_iff_integrable_sq]
  · simpa only [pow_two] using wickEval_mul_integrable A A P u
  · exact (show Continuous (spinWickEval A) by unfold spinWickEval; fun_prop).aestronglyMeasurable

private theorem vector_wick_integrable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {m : ℕ} (A : J → (Fin m → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    Integrable (fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J))
      (gaussianCoords u P) := by
  classical
  have he (z : I → ℝ) : (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J) =
      ∑ j, spinWickEval (A j) z • (EuclideanSpace.single j 1 : EuclideanSpace ℝ J) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  simp_rw [he]
  exact integrable_finsetSum _ (fun j _ => (wickEval_integrable (A j) P u).smul_const _)

private theorem wick_centered_coordinate {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    MemLp (fun z => spinWickEval A z - ∫ y, spinWickEval A y ∂gaussianCoords u P)
      2 (gaussianCoords u P) := (wickEval_memLp A P u).sub (memLp_const _)

/-- Contracting two vector polynomials over the output coordinates gives the sum of
the scalar connected pairings. -/
theorem vector_covariance_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {m s : ℕ}
    (A : J → (Fin m → I) → ℝ) (B : J → (Fin s → I) → ℝ)
    (P : Matrix I I ℝ) (u : I → ℝ) :
    let μ := gaussianCoords u P
    let F := fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)
    let G := fun z => (WithLp.toLp 2 fun j => spinWickEval (B j) z : EuclideanSpace ℝ J)
    spinContractedCovariance μ F G =
      ∑ j, spinWickMoment μ (spinWickEval (A j)) (spinWickEval (B j)) none := by
  intro μ F G
  have hF := vector_wick_integrable A P u
  have hG := vector_wick_integrable B P u
  have hf (j : J) : (∫ z, F z ∂μ) j = ∫ z, spinWickEval (A j) z ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hF).symm
  have hg (j : J) : (∫ z, G z ∂μ) j = ∫ z, spinWickEval (B j) z ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hG).symm
  unfold spinContractedCovariance spinWickMoment
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hf, hg, mul_one]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun z => by
      change (spinWickEval (B j) z - _) * (spinWickEval (A j) z - _) = _
      ring)
  · intro j _
    exact (wick_centered_coordinate (B j) P u).integrable_mul
      (wick_centered_coordinate (A j) P u)

private theorem wick_centered_growth {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (a : ℝ) (z : I → ℝ) :
    ‖spinWickEval A z-a‖ ≤ ((∑ v, |A v|)+|a|)*(1+‖z‖)^m := by
  have h := norm_sub_le (spinWickEval A z) a
  refine h.trans ?_
  rw [add_mul,Real.norm_eq_abs a]
  exact add_le_add (wickEval_growth A z)
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))))

private theorem wick_centered_triple_integrable {I : Type} [Fintype I] [DecidableEq I]
    {m s k : ℕ} (A : (Fin m → I) → ℝ) (B : (Fin s → I) → ℝ)
    (D : (Fin k → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) (a b c : ℝ) :
    Integrable (fun z => (spinWickEval A z-a)*(spinWickEval B z-b)*
      (spinWickEval D z-c)) (gaussianCoords u P) := by
  apply Homotopy.gaussian_integrable_of_growth
    (C := ((∑ v, |A v|)+|a|)*((∑ v, |B v|)+|b|)*((∑ v, |D v|)+|c|))
    (k := m+s+k) (by unfold spinWickEval; fun_prop) u P
  intro z
  rw [norm_mul, norm_mul, pow_add, pow_add]
  refine (mul_le_mul (mul_le_mul (wick_centered_growth A a z) (wick_centered_growth B b z)
    (norm_nonneg _) (by positivity)) (wick_centered_growth D c z) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Contraction of two vector test polynomials with one scalar insertion. -/
theorem vector_triple_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {m s k : ℕ}
    (A : J → (Fin m → I) → ℝ) (B : J → (Fin s → I) → ℝ)
    (D : (Fin k → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    let μ := gaussianCoords u P
    let F := fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)
    let G := fun z => (WithLp.toLp 2 fun j => spinWickEval (B j) z : EuclideanSpace ℝ J)
    spinContractedTriple μ F G (spinWickEval D) =
      ∑ j, spinWickMoment μ (spinWickEval (A j)) (spinWickEval (B j)) (some (spinWickEval D)) := by
  intro μ F G
  have hF := vector_wick_integrable A P u
  have hG := vector_wick_integrable B P u
  have hf (j : J) : (∫ z, F z ∂μ) j = ∫ z, spinWickEval (A j) z ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hF).symm
  have hg (j : J) : (∫ z, G z ∂μ) j = ∫ z, spinWickEval (B j) z ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hG).symm
  unfold spinContractedTriple spinWickMoment
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hf, hg]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun z => by
      change (spinWickEval (B j) z - _) * (spinWickEval (A j) z - _) * _ = _
      ring)
  · intro j _
    exact wick_centered_triple_integrable (B j) (A j) D P u _ _ _

/-- The two centred test coefficients each contribute the common-centre defect. -/
theorem common_vector_pairings (m s k r : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (d : I → I → ℝ),
      (∀ i j, 0 ≤ d i j ∧ d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j t, d i t ≤ d i j + d j t) →
      ∀ (o : I) (P : Matrix I I ℝ) (u : I → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η*d i j) * |P i j| ≤ K) →
        (∀ i, |u i| ≤ M*(1+d o i)^r) →
        ∀ (A : J → (Fin m → I) → ℝ) (B : J → (Fin s → I) → ℝ)
          (D : (Fin k → I) → ℝ) (δ N₁ N₂ Q : ℝ),
        0 ≤ δ → 0 ≤ N₁ → 0 ≤ N₂ → 0 ≤ Q →
        (∀ j, spinWickAnchor d η o (A j) ≤ N₁*δ) →
        (∀ j, spinWickAnchor d η o (B j) ≤ N₂*δ) →
        (∀ i, spinWickIncident d η i D ≤ Q) →
        let μ := gaussianCoords u P
        let F := fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)
        let G := fun z => (WithLp.toLp 2 fun j => spinWickEval (B j) z : EuclideanSpace ℝ J)
        |spinContractedCovariance μ F G| ≤ C*Fintype.card J*N₁*N₂*δ^2*M^(m+s) ∧
        |spinContractedTriple μ F G (spinWickEval D)| ≤
          C*Fintype.card J*N₁*N₂*Q*δ^2*M^(m+s+k) := by
  obtain ⟨C,hC,H⟩ := common_wick_moment m s k r η K hη hK
  refine ⟨C,hC,?_⟩
  intro I J _ _ _ d hd hself htri o P u M hP hM hrow hmean A B D δ N₁ N₂ Q
    hδ hN₁ hN₂ hQ hA hB hD μ F G
  have h (j : J) := H d hd hself htri o P u M hP hM hrow hmean
    (A j) (B j) D δ N₁ N₂ Q hδ hN₁ hN₂ hQ (hA j) (hB j) hD
  constructor
  · rw [vector_covariance_eq A B P u]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : J, C*N₁*N₂*δ^2*M^(m+s) := Finset.sum_le_sum fun j _ => (h j).1
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  · rw [vector_triple_eq A B D P u]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : J, C*N₁*N₂*Q*δ^2*M^(m+s+k) := Finset.sum_le_sum fun j _ => (h j).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- The quartic correction after the tilt expansion is controlled by the
square of the common-centre defect and a sixth moment of the mean envelope. -/
theorem common_quartic_correction (r : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (d : I → I → ℝ),
      (∀ i j, 0 ≤ d i j ∧ d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j t, d i t ≤ d i j + d j t) →
      ∀ (o : I) (P : Matrix I I ℝ) (u : I → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η*d i j) * |P i j| ≤ K) →
        (∀ i, |u i| ≤ M*(1+d o i)^r) →
        ∀ (A : ∀ m : ℕ, J → (Fin m → I) → ℝ)
          (D₂ : (Fin 2 → I) → ℝ) (D₄ : (Fin 4 → I) → ℝ) (δ N Q : ℝ),
        0 ≤ δ → 0 ≤ N → 0 ≤ Q →
        (∀ m, 1 ≤ m → m ≤ 3 → ∀ j, spinWickAnchor d η o (A m j) ≤ N*δ) →
        (∀ i, spinWickIncident d η i D₂ ≤ Q ∧ spinWickIncident d η i D₄ ≤ Q) →
        let μ := gaussianCoords u P
        let F := fun m z =>
          (WithLp.toLp 2 fun j => spinWickEval (A m j) z : EuclideanSpace ℝ J)
        let U₂ := spinWickEval D₂
        let U₄ := spinWickEval D₄
        |(∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (F m) (F (4-m))) -
            spinContractedTriple μ (F 1) (F 1) U₂ -
            spinContractedTriple μ (F 1) (F 1) U₄| ≤
          C*Fintype.card J*N^2*(1+Q)*δ^2*M^6 := by
  have H (m : Fin 3) := common_vector_pairings (m.val+1) (3-m.val) 0 r η K hη hK
  choose D hD hpair using H
  obtain ⟨C₂,hC₂,H₂⟩ := common_vector_pairings 1 1 2 r η K hη hK
  obtain ⟨C₄,hC₄,H₄⟩ := common_vector_pairings 1 1 4 r η K hη hK
  let C := (∑ m, D m)+C₂+C₄
  have hsum₀ : 0 ≤ ∑ m, D m := Finset.sum_nonneg fun m _ => (hD m).le
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro I J _ _ _ d hd hself htri o P u M hP hM hrow hmean A D₂ D₄ δ N Q
    hδ hN hQ hA hIns μ F U₂ U₄
  have hsum (m : Fin 3) :
      |spinContractedCovariance μ (F (m.val+1)) (F (3-m.val))| ≤
        D m*Fintype.card J*N*N*δ^2*M^4 := by
    have h := (hpair m d hd hself htri o P u M hP hM hrow hmean (A (m.val+1))
      (A (3-m.val)) 0 δ N N 0 hδ hN hN le_rfl
      (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega))
      (by intro i; simp [spinWickIncident])).1
    rw [show m.val+1+(3-m.val) = 4 by omega] at h
    exact h
  have hs : |∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (F m) (F (4-m))| ≤
      (∑ m, D m)*Fintype.card J*N*N*δ^2*M^4 := by
    have hset : Finset.Icc (1:ℕ) 3 = (Finset.univ : Finset (Fin 3)).image (fun m => m.val+1) := by
      decide
    rw [hset, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (Nat.add_right_cancel h))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ m : Fin 3, D m*Fintype.card J*N*N*δ^2*M^4 := by
        apply Finset.sum_le_sum
        intro m _
        rw [show 4-(m.val+1) = 3-m.val by omega]
        exact hsum m
      _ = _ := by simp only [Finset.sum_mul]
  have h₂ := (H₂ d hd hself htri o P u M hP hM hrow hmean (A 1) (A 1) D₂ δ N N Q
    hδ hN hN hQ (hA 1 (by norm_num) (by norm_num)) (hA 1 (by norm_num) (by norm_num))
    (fun i => (hIns i).1)).2
  have h₄ := (H₄ d hd hself htri o P u M hP hM hrow hmean (A 1) (A 1) D₄ δ N N Q
    hδ hN hN hQ (hA 1 (by norm_num) (by norm_num)) (hA 1 (by norm_num) (by norm_num))
    (fun i => (hIns i).2)).2
  have hM₄ : M^4 ≤ M^6 := pow_le_pow_right₀ hM (by norm_num)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hs h₂)) h₄) |>.trans ?_
  norm_num only [Nat.reduceAdd]
  have h₁ := mul_le_mul_of_nonneg_left hM₄
    (show 0 ≤ (∑ m, D m)*Fintype.card J*N*N*δ^2 by positivity)
  have h₂' := mul_le_mul_of_nonneg_left hM₄ (show 0 ≤ C₂*Fintype.card J*N*N*Q*δ^2 by positivity)
  calc
    _ ≤ ((∑ m, D m)*Fintype.card J*N*N*δ^2*M^6) +
        C₂*Fintype.card J*N*N*Q*δ^2*M^6+C₄*Fintype.card J*N*N*Q*δ^2*M^6 := by
      exact add_le_add (add_le_add h₁ h₂') le_rfl
    _ ≤ _ := by
      dsimp only [C]
      nlinarith only [show 0 ≤ ((∑ m, D m)*Q+C₂+C₄)*Fintype.card J*N^2*δ^2*M^6
        by positivity]

end SigmaModel.SpinSameAncestor
