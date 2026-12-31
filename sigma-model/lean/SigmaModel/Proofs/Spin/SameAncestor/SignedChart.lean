module

public import SigmaModel.Proofs.Spin.SameAncestor.ChartReadout
public import SigmaModel.Proofs.Spin.SameAncestor.GaussianTilt
public import SigmaModel.Proofs.Spin.Source.SourceJointBounds

/-! L3683–L3697, L3727: the fixed-output covariance expansion for an
arbitrary signed combination of mass-one rows at the same centre. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinContraction SpinSource
open scoped RealInnerProductSpace

/-- At a fixed good output, the common-centre error gains the square
of the coefficient defect in the quartic correction. -/
theorem signed_chart_covariance (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (η K : ℝ) (hη : 0 < η) (hK : 1 ≤ K) (h : ℕ) :
    ∃ η' C b₀ : ℝ, 0 < η' ∧ η' ≤ η ∧ 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b/2 ≤ σ → 1 < σ →
        σ ≤ 2*(1+Real.log b) → (n : ℝ) ≤ σ^2 →
        |spinNoise b| * (2*σ^20) ≤ 1/2 →
      ∀ {X J U : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
        (dist : X → X → ℝ) (o : X) (j₀ : Fin n)
        (d : (X × Fin n) ⊕ J → (X × Fin n) ⊕ J → ℝ),
        (∀ i j, d (Sum.inl i) (Sum.inl j) = dist i.1 j.1) →
        ∀ (e : Sph n) (P : Matrix (X × Fin n) (X × Fin n) ℝ)
          (u : X × Fin n → ℝ) (w : J → ℝ) (M : ℝ), 1 ≤ M →
        SourceJointBounds d (o,j₀) P u 0 w 0 K M σ η' →
        ∀ (s : Finset U) (a : U → ℝ) (p : U → X → ℝ) (δ : ℝ),
        0 ≤ δ → δ ≤ K → (∑ x ∈ s, |a x|) ≤ 1 → |∑ x ∈ s, a x| ≤ δ →
        (∀ x ∈ s, (∑ y, p x y) = 1 ∧
          (∑ y, Real.exp (η*dist o y)*|p x y|) ≤ K) →
        (∀ x ∈ s, ∀ y ∈ s, (∑ z, Real.exp (η*dist o z)*|p x z-p y z|) ≤ δ) →
        ∀ (D₂ : (Fin 2 → (X × Fin n) ⊕ J) → ℝ)
          (D₄ : (Fin 4 → (X × Fin n) ⊕ J) → ℝ) (W : (X × Fin n → ℝ) → ℝ),
        (∀ i, spinWickIncident d η' i D₂ ≤ K ∧ spinWickIncident d η' i D₄ ≤ K) →
        Measurable W → (∀ z, |W z| ≤ K*spinNoise b^2*σ^h) →
        (∀ z, ‖z‖ ≤ σ^16 →
          |W z-spinNoise b^2*(spinWickEval D₂ (Sum.elim z w)+
            spinWickEval D₄ (Sum.elim z w))| ≤ K*spinNoise b^4*σ^h) →
        let μ := gaussianCoords u P
        let f := fun z => ∑ x ∈ s, a x •
          (spinLinear l (p x) (ambientConfig (spinChartReadAmbient e (spinNoise b) σ z)) -
            harmonic l (e : Amb n))
        let G := fun z => fderiv ℝ (harmonic l) (e : Amb n)
          (spinProj e (WithLp.toLp 2 (coordinateRow (fun y => ∑ x ∈ s, a x*p x y) z)))
        |spinContractedCovariance (μ.tilted fun z => -W z) f f -
          spinNoise b^2*spinContractedCovariance μ G G| ≤
          C*(spinNoise b^4*δ^2*M^6 + spinNoise b^5) := by
  obtain ⟨η₀,N,hη₀,hN,Hjet⟩ := signed_jet_series n l hn hl η K hη
    (zero_lt_one.trans_le hK)
  let η' := min η η₀
  have hη' : 0 < η' := lt_min hη hη₀
  obtain ⟨T,bt,k,hT,hbt,Htay⟩ := signed_harmonic_taylor n l hn hl K hK
  obtain ⟨F,hF,Hf⟩ := signed_readout_bound n l (by omega) hl K hK
  obtain ⟨Q,hQ,HQ⟩ := common_joint_quartic 2 η' K hη' (zero_lt_one.trans_le hK)
  let Jc : ℝ := Fintype.card (Fin l → Fin n)
  let B := 1+K+F+T+Jc*N*K+10*K^2*(1+K^2)^4
  let q := max h (max k 100)
  have hJc : 0 ≤ Jc := by dsimp [Jc]; positivity
  have hBKTerm : 0 ≤ Jc*N*K := by positivity
  have hBUTerm : 0 ≤ 10*K^2*(1+K^2)^4 := by positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C,bc,hC,hbc,HC⟩ := gaussian_local_tilt B hB q 4 (by decide)
  let Aconst := Q*Jc*N^2*(1+K)
  refine ⟨η', C+Aconst,max bt bc,hη',min_le_left _ _,by dsimp [Aconst,Jc]; positivity,
    hbt.trans_le (le_max_left _ _),?_⟩
  intro b σ hb hσ hσ₁ hσ' hnσ hclip X J U _ _ _ _ dist o j₀ d hd e P u w M hM H
    s a p δ hδ hδK ha hm hp hpDiff D₂ D₄ W hIns hW hWB hpot μ f G
  let g := spinNoise b
  have hσ₀ : 0 < σ := by linarith
  have hd₀ (x : X) : 0 ≤ dist o x := by
    rw [← hd (o,j₀) (x,j₀)]
    exact (H.nonnegSymm _ _).1
  have hpabs (x : U) (hx : x ∈ s) : ∑ y, |p x y| ≤ K := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hp x hx).2
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg hη.le (hd₀ y)))
  obtain ⟨A,hAeval,hAwt⟩ := Hjet s a δ hδ dist o e σ hσ₀ hd₀ ha hm p hp hpDiff
  let V := fun m z => vectorWickEval (A m) z
  have hAwt' (m : ℕ) (hm : m ≤ 4) (j : Fin l → Fin n) :
      spinWickAnchor (fun i j => d (Sum.inl i) (Sum.inl j)) η' (o,j₀) (A m j) ≤ N*δ := by
    refine le_trans ?_ (hAwt m hm j)
    unfold spinWickAnchor
    simp only [hd]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun k _ => hd₀ (v k).1))) (abs_nonneg _)
  have hVe (m : ℕ) (hm : m ≤ 4) (z : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16) :
      V m z = ∑ x ∈ s, a x • spinHarmonicJet (l := l) e σ (p x) m z := by
    ext j
    simpa [V,vectorWickEval,PiLp.smul_apply] using hAeval m hm j z
      (site_norm_small hσ₁ hnσ z hz).2
  have hpar (j k : ℕ) (z y : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16)
      (hy : ‖y‖ ≤ σ^16) (_ : 1 ≤ j) (hj : j ≤ 4) (_ : 1 ≤ k) (hk : k ≤ 4)
      (ho : Odd (j+k)) : inner ℝ (V j z) (V k y) = 0 := by
    rw [hVe j hj z hz,hVe k hk y hy]
    exact signed_jet_parity (by omega) e σ p s a j k z y ho
  have hf := Hf e g σ hσ₀ hclip s a p ha hpabs
  have hrem (z : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16) :
      ‖f z-∑ m ∈ Finset.Icc 1 4, g^m • V m z‖ ≤ T*g^5*σ^k := by
    have he := Htay b σ ((le_max_left _ _).trans hb) hσ₁.le hσ' e s a p ha
      (fun x hx => ⟨(hp x hx).1,hpabs x hx⟩) z (site_norm_small hσ₁ hnσ z hz).1
    have heq : (∑ m ∈ Finset.Icc 1 4, g^m • V m z) =
        ∑ m ∈ Finset.Icc 1 4, g^m •
          ∑ x ∈ s, a x • spinHarmonicJet (l := l) e σ (p x) m z := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hVe m (Finset.mem_Icc.mp hm).2 z hz]
    rw [heq]
    exact he
  have hB_K : K ≤ B := by dsimp [B]; linarith
  have hB_T : T ≤ B := by dsimp [B]; linarith
  have hB_F : F ≤ B := by dsimp [B]; linarith
  have hB_A : Jc*N*K ≤ B := by dsimp [B]; linarith
  have hB_U : 10*K^2*(1+K^2)^4 ≤ B := by dsimp [B]; linarith
  have hs (m : ℕ) (hm : m ≤ 4) : ∑ j, ∑ v, |A m j v| ≤ Jc*N*K := by
    have hsum (j : Fin l → Fin n) := (anchor_total_mass (A m j) _ η' (o,j₀)
      (fun i => (H.nonnegSymm (Sum.inl (o,j₀)) (Sum.inl i)).1) hη'.le).trans (hAwt' m hm j)
    refine (Finset.sum_le_sum fun j _ => hsum j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,Jc]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hδK (by positivity)
  have hvb (m : ℕ) (z : X × Fin n → ℝ) (hm : 1 ≤ m) (hm' : m ≤ 4) :
      ‖V m z‖ ≤ B*σ^q*(1+‖z‖)^4 := by
    refine (vector_wick_growth (A m) z).trans ?_
    have h : B ≤ B*σ^q := le_mul_of_one_le_right hB₀ (one_le_pow₀ hσ₁.le)
    exact mul_le_mul ((hs m hm').trans (hB_A.trans h))
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hm')
      (by positivity) (by positivity)
  let U₀ := fun z => spinWickEval D₂ (Sum.elim z w)+spinWickEval D₄ (Sum.elim z w)
  have hJoint : Continuous (fun z : X × Fin n → ℝ => Sum.elim z w) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_apply i
    | inr j => exact continuous_const
  have hU₀c : Continuous U₀ := by unfold U₀ spinWickEval; fun_prop
  have hU₀B (z : X × Fin n → ℝ) : |U₀ z| ≤ B*σ^q*(1+‖z‖)^4 := by
    have H₂ := source_joint_component_growth (by decide : 0 < 2) (by decide : 2 ≤ 4)
      K M σ η' hK hσ₁.le hη' d (o,j₀) P u 0 w 0 H D₂ (fun i => (hIns i).1) z
    have H₄ := source_joint_component_growth (by decide : 0 < 4) (by decide : 4 ≤ 4)
      K M σ η' hK hσ₁.le hη' d (o,j₀) P u 0 w 0 H D₄ (fun i => (hIns i).2) z
    refine (abs_add_le _ _).trans ?_
    have h₂ := (le_add_of_nonneg_right (abs_nonneg _)).trans H₂
    have h₄ := (le_add_of_nonneg_right (abs_nonneg _)).trans H₄
    refine (add_le_add h₂ h₄).trans ?_
    calc
      _ = (10*K^2*(1+K^2)^4)*σ^100*(1+‖z‖)^4 := by ring
      _ ≤ _ := by
        have hq : 100 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hB_U
          (pow_le_pow_right₀ hσ₁.le hq) (by positivity) hB₀) (by positivity)
  have hcard : (Fintype.card (X × Fin n) : ℝ) ≤ B*σ^20 := by
    have h := H.card
    rw [Fintype.card_sum,Nat.cast_add] at h
    exact (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)] :
      (Fintype.card (X × Fin n) : ℝ) ≤ K*σ^20).trans (by gcongr)
  have hsmallf (z : X × Fin n → ℝ) : ‖f z‖ ≤ B*σ^q*(1+‖z‖)^4 :=
    (hf.2 z).trans (hB_F.trans ((le_mul_of_one_le_right hB₀ (one_le_pow₀ hσ₁.le (n := q))).trans
      (le_mul_of_one_le_right (mul_nonneg hB₀ (pow_nonneg hσ₀.le q))
        (one_le_pow₀ (show 1 ≤ 1+‖z‖ by linarith [norm_nonneg z]) (n := 4)))))
  have hpows (r : ℕ) (hr : r ≤ q) (C : ℝ) (hC : 0 ≤ C) (hCB : C ≤ B) (t : ℕ) :
      C*spinNoise b^t*σ^r ≤ B*spinNoise b^t*σ^q := by
    have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCB (pow_nonneg hg _))
      (pow_le_pow_right₀ hσ₁.le hr) (by positivity) (by positivity)
  have hc := HC b σ ((le_max_right _ _).trans hb) hσ hσ' P u H.covariance
    (fun i => (H.diagonal i).trans hB_K) (fun i => (H.meanSup i).trans (by gcongr))
    hcard f V U₀ W hf.1.stronglyMeasurable
    (fun m => (vector_wick_continuous (A m)).stronglyMeasurable) hW hU₀c.measurable
    hsmallf hvb hU₀B (fun z => (hWB z).trans (hpows h (le_max_left _ _) K (by positivity) hB_K 2))
    hpar (fun z hz => (hpot z hz).trans (hpows h (le_max_left _ _) K (by positivity) hB_K 4))
    (fun z hz => (hrem z hz).trans (hpows k ((le_max_left _ _).trans (le_max_right _ _))
      T hT.le hB_T 5))
  have hV₁ : V 1 = G := by
    funext z
    exact signed_first_polynomial (by omega) hl e σ hσ₀ s a p
      (fun x hx => (hp x hx).1) (A 1) (hAeval 1 (by decide)) z
  have hq' := HQ d H.nonnegSymm H.self H.triangle (o,j₀) P u w M H.covariance hM H.row
    H.mean A D₂ D₄ δ N K hδ hN.le (by positivity)
    (fun m _ hm j => hAwt' m (hm.trans (by decide)) j) hIns
  change |spinContractedCovariance (μ.tilted fun z => -W z) f f -
    g^2*spinContractedCovariance μ (V 1) (V 1) -
    g^4*((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (V m) (V (4-m))) -
      spinContractedTriple μ (V 1) (V 1) U₀)| ≤ C*g^5 at hc
  rw [← hV₁]
  have hg : 0 ≤ g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hquart := mul_le_mul_of_nonneg_left hq' (show 0 ≤ g^4 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ g^4 by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ g^4 by positivity)] at hquart
  have htri := abs_add_le
    (spinContractedCovariance (μ.tilted fun z => -W z) f f -
      g^2*spinContractedCovariance μ (V 1) (V 1) -
      g^4*((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (V m) (V (4-m))) -
        spinContractedTriple μ (V 1) (V 1) U₀))
    (g^4*((∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (V m) (V (4-m))) -
      spinContractedTriple μ (V 1) (V 1) U₀))
  rw [sub_add_cancel] at htri
  refine htri.trans ((add_le_add hc hquart).trans ?_)
  change C*g^5 + g^4*(Aconst*δ^2*M^6) ≤ (C+Aconst)*(g^4*δ^2*M^6+g^5)
  dsimp [Aconst,Jc]
  nlinarith only [show 0 ≤ C*(g^4*δ^2*M^6) by positivity,
    show 0 ≤ Q*(Fintype.card (Fin l → Fin n):ℝ)*N^2*(1+K)*g^5 by positivity]

end SigmaModel.SpinSameAncestor
