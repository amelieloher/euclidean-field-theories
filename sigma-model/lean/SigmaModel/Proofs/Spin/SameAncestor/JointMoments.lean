module

public import SigmaModel.Proofs.Spin.SameAncestor.WickCovariance
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian
public import SigmaModel.Proofs.Spin.Source.AnchorTransport

/-! L3685–L3697 and L3727: the output chart coordinates are deterministic
legs of the same connected Gaussian moment. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinSource
open scoped RealInnerProductSpace ENNReal

/-- The contracted covariance is preserved under pushforward. -/
theorem covariance_map {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (T : X → Y) (hT : Measurable T)
    (F G : Y → E) (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    spinContractedCovariance μ (F ∘ T) (G ∘ T) =
      spinContractedCovariance (μ.map T) F G := by
  unfold spinContractedCovariance
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable,
    integral_map hT.aemeasurable hG.aestronglyMeasurable]
  have hm : StronglyMeasurable (fun y => inner ℝ
      (F y - ∫ x, F (T x) ∂μ) (G y - ∫ x, G (T x) ∂μ)) :=
    (hF.sub stronglyMeasurable_const).inner (hG.sub stronglyMeasurable_const)
  exact (integral_map hT.aemeasurable hm.aestronglyMeasurable).symm

/-- The fully centred triple contraction is preserved under pushforward. -/
theorem triple_map {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (T : X → Y) (hT : Measurable T)
    (F G : Y → E) (U : Y → ℝ) (hF : StronglyMeasurable F)
    (hG : StronglyMeasurable G) (hU : StronglyMeasurable U) :
    spinContractedTriple μ (F ∘ T) (G ∘ T) (U ∘ T) =
      spinContractedTriple (μ.map T) F G U := by
  unfold spinContractedTriple
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable,
    integral_map hT.aemeasurable hG.aestronglyMeasurable,
    integral_map hT.aemeasurable hU.aestronglyMeasurable]
  exact (integral_map hT.aemeasurable
    (((hF.sub stronglyMeasurable_const).inner (hG.sub stronglyMeasurable_const)).mul
      (hU.sub stronglyMeasurable_const)).aestronglyMeasurable).symm

/-- The action insertion is additive in its polynomial terms. -/
theorem triple_add {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) [IsProbabilityMeasure μ]
    {F G : X → E} {U V : X → ℝ} (hF : MemLp F 4 μ) (hG : MemLp G 4 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    spinContractedTriple μ F G (U+V) =
      spinContractedTriple μ F G U + spinContractedTriple μ F G V := by
  have h := triple_difference μ hF hG hF hG (hU.add hV) hU
  rw [show U+V-U = V by abel] at h
  have h₀ : spinContractedTriple μ (0 : X → E) G (U+V) = 0 := by
    simp [spinContractedTriple]
  have h₁ : spinContractedTriple μ F (0 : X → E) (U+V) = 0 := by
    simp [spinContractedTriple]
  rw [sub_self,sub_self,h₀,h₁,zero_add,zero_add] at h
  linarith

/-- All positive integral moments of a continuously polynomially bounded
function of Gaussian coordinates are finite. -/
theorem gaussian_growth_memLp {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] (μ₀ : I → ℝ) (P : Matrix I I ℝ)
    (f : (I → ℝ) → E) (hf : Continuous f) {C : ℝ} (_hC : 0 ≤ C)
    (m p : ℕ) (hp : 0 < p) (hB : ∀ z, ‖f z‖ ≤ C*(1+‖z‖)^m) :
    MemLp f (p : ℝ≥0∞) (gaussianCoords μ₀ P) := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by exact_mod_cast hp.ne') (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  apply Homotopy.gaussian_integrable_of_growth (C := C^p) (k := m*p) (by fun_prop) μ₀ P
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB z) p

/-- A vector ordered polynomial has the corresponding global growth bound. -/
theorem vector_wick_growth {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (A : J → (Fin m → I) → ℝ) (z : I → ℝ) :
    ‖(WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)‖ ≤
      (∑ j, ∑ v, |A j v|)*(1+‖z‖)^m := by
  classical
  have he : (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J) =
      ∑ j, spinWickEval (A j) z • (EuclideanSpace.single j 1 : EuclideanSpace ℝ J) := by
    ext i
    simp [EuclideanSpace.single,Pi.single_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  simpa [norm_smul,EuclideanSpace.single,PiLp.norm_single] using wickEval_growth (A j) z

/-- The vector ordered polynomial is continuous. -/
theorem vector_wick_continuous {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (A : J → (Fin m → I) → ℝ) :
    Continuous (fun z => (WithLp.toLp 2 fun j => spinWickEval (A j) z : EuclideanSpace ℝ J)) := by
  unfold spinWickEval
  fun_prop

/-- The quartic correction with actual fine coordinates and fixed output
coordinates has the same weighted estimate as the joint Gaussian. -/
theorem common_joint_quartic (r : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype E]
        (d : I ⊕ J → I ⊕ J → ℝ), (∀ i j, 0 ≤ d i j ∧ d i j = d j i) →
        (∀ i, d i i = 0) → (∀ i j t, d i t ≤ d i j + d j t) →
        ∀ (o : I) (P : Matrix I I ℝ) (u : I → ℝ) (w : J → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η*d (Sum.inl i) (Sum.inl j))*|P i j| ≤ K) →
        (∀ i, |Sum.elim u w i| ≤ M*(1+d (Sum.inl o) i)^r) →
        ∀ (A : ∀ m : ℕ, E → (Fin m → I) → ℝ)
          (D₂ : (Fin 2 → I ⊕ J) → ℝ) (D₄ : (Fin 4 → I ⊕ J) → ℝ) (δ N Q : ℝ),
        0 ≤ δ → 0 ≤ N → 0 ≤ Q →
        (∀ m, 1 ≤ m → m ≤ 3 → ∀ j,
          spinWickAnchor (fun i j => d (Sum.inl i) (Sum.inl j)) η o (A m j) ≤ N*δ) →
        (∀ i, spinWickIncident d η i D₂ ≤ Q ∧ spinWickIncident d η i D₄ ≤ Q) →
        let μ := gaussianCoords u P
        let F := fun m z =>
          (WithLp.toLp 2 fun j => spinWickEval (A m j) z : EuclideanSpace ℝ E)
        let U := fun z => spinWickEval D₂ (Sum.elim z w) + spinWickEval D₄ (Sum.elim z w)
        |(∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (F m) (F (4-m))) -
            spinContractedTriple μ (F 1) (F 1) U| ≤
          C*Fintype.card E*N^2*(1+Q)*δ^2*M^6 := by
  obtain ⟨C,hC,H⟩ := common_quartic_correction r η K hη hK
  refine ⟨C,hC,?_⟩
  intro I J E _ _ _ _ _ d hd hself htri o P u w M hP hM hrow hmean A D₂ D₄ δ N Q
    hδ hN hQ hA hIns μ F U
  let T := fun z : I → ℝ => Sum.elim z w
  let R : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks P 0 0 0
  let ν := gaussianCoords (Sum.elim u w) R
  have hT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro i
    cases i <;> simp [T]
    fun_prop
  obtain ⟨hR,hmap⟩ := gaussianCoords_append_deterministic u w P hP
  change μ.map T = ν at hmap
  have hr (i : I ⊕ J) : ∑ j, Real.exp (η*d i j)*|R i j| ≤ K := by
    cases i
    · rw [Fintype.sum_sum_type]
      simpa [R,Matrix.fromBlocks] using hrow _
    · simp [R,Matrix.fromBlocks,hK.le]
  have hh (m : ℕ) (j : E) :=
    anchor_transport_le Sum.inl (A m j) (fun i j => d (Sum.inl i) (Sum.inl j))
      d o (Sum.inl o) η (fun _ => rfl)
  choose B hB hBudget using hh
  let G := fun m z =>
    (WithLp.toLp 2 fun j => spinWickEval (B m j) z : EuclideanSpace ℝ E)
  have hFG (m : ℕ) : F m = G m ∘ T := by
    funext z
    ext j
    exact (hB m j (T z)).symm
  have hCov (m k : ℕ) : spinContractedCovariance μ (F m) (F k) =
      spinContractedCovariance ν (G m) (G k) := by
    rw [hFG m,hFG k, covariance_map μ T hT _ _
      (vector_wick_continuous _).stronglyMeasurable
      (vector_wick_continuous _).stronglyMeasurable,hmap]
  let U₂ := spinWickEval D₂
  let U₄ := spinWickEval D₄
  have hU₂ : Continuous U₂ := by unfold U₂ spinWickEval; fun_prop
  have hU₄ : Continuous U₄ := by unfold U₄ spinWickEval; fun_prop
  have hT' : spinContractedTriple μ (F 1) (F 1) U =
      spinContractedTriple ν (G 1) (G 1) (U₂+U₄) := by
    rw [hFG 1]
    change spinContractedTriple μ (G 1 ∘ T) (G 1 ∘ T) ((U₂+U₄) ∘ T) = _
    rw [triple_map μ T hT _ _ _ (vector_wick_continuous _).stronglyMeasurable
      (vector_wick_continuous _).stronglyMeasurable (hU₂.add hU₄).stronglyMeasurable,hmap]
  have hG₄ : MemLp (G 1) 4 ν :=
    gaussian_growth_memLp _ _ _ (vector_wick_continuous _) (by positivity) 1 4
      (by norm_num) (vector_wick_growth (B 1))
  have hU₂₂ : MemLp U₂ 2 ν :=
    gaussian_growth_memLp _ _ _ hU₂ (by positivity) 2 2 (by norm_num) (wickEval_growth D₂)
  have hU₄₂ : MemLp U₄ 2 ν :=
    gaussian_growth_memLp _ _ _ hU₄ (by positivity) 4 2 (by norm_num) (wickEval_growth D₄)
  simp_rw [hCov]
  rw [hT',triple_add ν hG₄ hG₄ hU₂₂ hU₄₂,sub_add_eq_sub_sub]
  exact H d hd hself htri (Sum.inl o) R (Sum.elim u w) M hR hM hr hmean B D₂ D₄ δ N Q
    hδ hN hQ (fun m hm hm' j => (hBudget m j).trans (hA m hm hm' j)) hIns

end SigmaModel.SpinSameAncestor
