module

public import YMFlow.M456.Proofs.MovingMoments.LevelI

/-!
# l.movingmoments: the conclusion at one level (13:291-297)

From `LvlData`: the fourth moments (Wick's formula up to `K₄/s`, 13:295), part (ii) (13:297) and the conclusion
of the statement at the level, for every constant `C` above `2K₄` and `2C_r(B + C_r) + 32K₂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

section Data

variable {μ : Measure (Field (Torus L) (SU N))} {H : Field (Torus L) (SU N) → ℝ}
  {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} {α : ℝ} {Cv Kk : Kern} {B Cr V₁ : ℝ}
  {s : ℕ} {ft : Plaq ℤ → LieIdx N → Field ℤ (Lie N)} {Cl Λ lam : ℝ}

/-- `|⟨f_i, C f_0⟩| ≤ B² + K₂` (13:295, "these covariances are bounded"): by the pairs and `‖Z‖₂ ≤ B`. -/
theorem LvlData.cov_le (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L)) {q q' : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 s) q) (hq' : PlaqWithin (InCube 0 s) q') (a a' : LieIdx N) :
    |lieInner (testField q' (lieBasis N a')) (Cv.act (testField q (lieBasis N a)))| ≤
      B ^ 2 + kK₂ N B Cl V₁ Cr lam := by
  have h1 := d.pairZ z hq hq' a a'
  have h2 := abs_integral_mul_le_two (d.lpLe_two z hq a) (d.lpLe_two z hq' a') d.h.hB d.h.hB
  have hs : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast d.hs)
  have hK := d.kK₂_nonneg
  have h3 : kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ ≤ kK₂ N B Cl V₁ Cr lam := mul_le_of_le_one_right hK hs
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Part (i) for `l = 4` at one level** (13:291-295), in the form of the statement. -/
theorem LvlData.four (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    (hA : IsCentredGaussianField P A (scalarCov Cv)) (hW : Wick4 P A (scalarCov Cv)) {r : ℕ} (hr : 1 ≤ r)
    (hrL : 4 * r < (L : ℕ)) {qs : Fin 4 → Plaq ℤ} (as : Fin 4 → LieIdx N)
    (hq : ∀ i, PlaqWithin (InCube 0 r) (qs i)) (hqs : ∀ i, PlaqWithin (InCube 0 s) (qs i)) :
    Integrable (fun U => ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i))) μ ∧
    Integrable (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
    |∫ U, ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i)) ∂μ -
        ∫ ω, ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤
      kK₄ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := by
  haveI := d.h.hprob
  have hs := d.hs
  have hL := d.hL
  set Z := fun i => Zq (N := N) α z (4 * s) (qs i) (as i)
  set h := fun i => testField (qs i) (lieBasis N (as i))
  set G := fun i j => lieInner (h i) (Cv.act (h j))
  have e : (fun U => ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i))) =
      fun U => Z 0 U * (Z 1 U * Z 2 U * Z 3 U) := by
    funext U
    rw [Fin.prod_univ_four]
    simp only [Z, Zq, d.rooted z hr hrL (hq _) (hqs _) U]
    ring
  set S := Finset.univ.biUnion fun i : Fin 4 => Finset.univ.image (qs i).links
  obtain ⟨hgi, hgv⟩ := gauss_four (S := S) (h := h) (fun i => testField_supp (qs i) _ fun k =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) hW
  have hsym : ∀ i j, lieInner (h j) (Cv.act (h i)) = G i j := fun i j => gauss_symm hA _ _ _ _
  have hc : Continuous fun U => Z 0 U * (Z 1 U * Z 2 U * Z 3 U) := by
    have hZ : ∀ i, Continuous (Z i) := fun i => continuous_Zq _ _ _ _ _
    exact (hZ 0).mul (((hZ 1).mul (hZ 2)).mul (hZ 3))
  rw [e, hgv]
  refine ⟨integrable_of_continuous hc μ, hgi, ?_⟩
  -- the recursion (13:291-293)
  have hh : ∀ i, PlaqWithin (InCube 0 (4 * s / 2)) (qs i) := fun i => plaqWithin_mono (by omega) (hqs i)
  have h4 := d.h.four d.hl z (by omega) (by omega) hh as
  have hΛ0 := d.hl.Λ_nonneg (qs 0) (as 0)
  have r1 := sqrt_resB_le (N := N) d.hs d.h.hα d.hη d.hCl d.hV d.h.hCr d.hlam hΛ0 d.hΛ
  have r2 := lin_err_le d.hs d.h.hα d.hη d.hCl d.h.hCr hΛ0 d.hΛ
  have hB := d.h.hB
  have hsi : 0 ≤ (s : ℝ)⁻¹ := by positivity
  have hrec : |∫ U, Z 0 U * (Z 1 U * Z 2 U * Z 3 U) ∂μ - (G 0 1 * ∫ U, Z 2 U * Z 3 U ∂μ +
      G 0 2 * ∫ U, Z 1 U * Z 3 U ∂μ + G 0 3 * ∫ U, Z 1 U * Z 2 U ∂μ)| ≤
      (kc₁ N Cl V₁ Cr lam * B ^ 3 + 3 * kc₂ Cl Cr lam * B ^ 2) * (s : ℝ)⁻¹ := by
    rw [← hsym 0 1, ← hsym 0 2, ← hsym 0 3]
    refine h4.trans ?_
    have k1 := mul_le_mul_of_nonneg_right r1 (pow_nonneg hB 3)
    have k2 := mul_le_mul_of_nonneg_right r2 (pow_nonneg hB 2)
    unfold kc₁ kc₂
    nlinarith
  have hp : ∀ i j, |∫ U, Z i U * Z j U ∂μ - G i j| ≤ kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := fun i j => by
    rw [← hsym]; exact d.pairZ z (hqs i) (hqs j) (as i) (as j)
  have hG : ∀ i, |G 0 i| ≤ B ^ 2 + kK₂ N B Cl V₁ Cr lam := fun i => by
    rw [← hsym]; exact d.cov_le z (hqs 0) (hqs i) (as 0) (as i)
  have hw := wick_combine hrec (hp 2 3) (hp 1 3) (hp 1 2) (hG 1) (hG 2) (hG 3)
  refine hw.trans ?_
  have hK2 : 0 ≤ kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := mul_nonneg d.kK₂_nonneg hsi
  unfold kK₄
  nlinarith

/-- **Part (ii) at one level** (13:297). -/
theorem LvlData.link (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) (z : Pt (Torus L))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    (hA : IsCentredGaussianField P A (scalarCov Cv)) {R : ℕ} (hR : 1 ≤ R) (hRs : R ≤ s) {e e' : Link ℤ}
    (a a' : LieIdx N) (he : InBox R e) (he' : InBox R e') :
    Integrable (fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
        inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a')) μ ∧
    Integrable (fun ω => inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
        inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a')) P ∧
    |∫ U, inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
          inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a') ∂μ -
        ∫ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
          inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') ∂P| ≤
      (2 * (Cr * (B + Cr)) + 32 * kK₂ N B Cl V₁ Cr lam) * (1 + (R : ℝ)) ^ 3 * α ^ (-theta0) := by
  haveI := d.h.hprob
  have hs := d.hs
  have hL := d.hL
  have hR4 : 4 * R < (L : ℕ) := by omega
  have hR20 : 20 * R < (L : ℕ) := by omega
  have hX : ∀ {e : Link ℤ} (b : LieIdx N), InBox R e →
      LpLe μ 3 (fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N b)) (B * R) := fun b he => by
    refine lpLe_exp_mono (by norm_num) (YMFlow.Lib.Misc.lpLe_of_le (d.h.hZe z R hR hR4 _ he)
      (continuous_rootedLink α z R _ _).aestronglyMeasurable fun U => ?_)
    rw [abs_norm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 b, mul_one]
  have hη0 : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [d.h.hα]) _
  have hB := d.h.hB
  have hCr := d.h.hCr
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hρ : 0 ≤ Cr * (R : ℝ) ^ 2 * α ^ (-(1 / 2 : ℝ)) := by positivity
  have hK := d.kK₂_nonneg
  have hε : 0 ≤ kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ := by positivity
  obtain ⟨i1, i2, hb⟩ := partII_bound he he' d.h.hT.2 (mul_nonneg hB (by positivity)) hρ hε (hX a he) (hX a' he')
    (d.h.hrc z R hR hR20 e he) (d.h.hrc z R hR hR20 e' he') fun q q' hq hq' =>
      d.pair z hA hR hR4 hq hq' (plaqWithin_mono hRs hq) (plaqWithin_mono hRs hq') a a'
  refine ⟨i1, i2, hb.trans ?_⟩
  -- the numbers: `Rη ≤ 1`, `η ≤ α^{-θ₀}`, `1/s ≤ 2α^{-θ₀}`
  set η := α ^ (-(1 / 2 : ℝ))
  set w := α ^ (-theta0)
  set t : ℝ := (R : ℝ) with ht_def
  have hts : t ≤ (s : ℝ) := Nat.cast_le.mpr hRs
  have hRη : t * η ≤ 1 := by
    have h18 : t ^ 18 * η ≤ 1 := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hts 18) hη0).trans d.hη
    exact pow_mul_le_one hRr hη0 h18 (k := 1) (by norm_num) |>.trans_eq' (by ring)
  have hηw : η ≤ w := rpow_half_le_theta0 d.h.hα
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by linarith [d.h.hα]) _
  have hinv := d.hinv
  have hR3 : t ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hR2 : t ^ 2 ≤ (1 + t) ^ 3 := by nlinarith
  have k1 : Cr * t ^ 2 * η * (B * t + Cr * t ^ 2 * η) ≤ Cr * (B + Cr) * ((1 + t) ^ 3 * w) := by
    have : Cr * t ^ 2 * η * (B * t + Cr * t ^ 2 * η) = Cr * (B * (t ^ 3 * η) + Cr * (t ^ 3 * η) * (t * η)) := by
      ring
    rw [this]
    have a1 : t ^ 3 * η ≤ (1 + t) ^ 3 * w := mul_le_mul hR3 hηw hη0 (by positivity)
    have a2 : Cr * (t ^ 3 * η) * (t * η) ≤ Cr * (t ^ 3 * η) := by
      have : 0 ≤ Cr * (t ^ 3 * η) := by positivity
      nlinarith
    have a3 : 0 ≤ t ^ 3 * η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 hB, mul_le_mul_of_nonneg_left a1 hCr]
  have k2 : 4 * t * (4 * t * (kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹)) ≤
      32 * kK₂ N B Cl V₁ Cr lam * ((1 + t) ^ 3 * w) := by
    have : 4 * t * (4 * t * (kK₂ N B Cl V₁ Cr lam * (s : ℝ)⁻¹)) =
        16 * kK₂ N B Cl V₁ Cr lam * (t ^ 2 * (s : ℝ)⁻¹) := by ring
    rw [this]
    have a1 : t ^ 2 * (s : ℝ)⁻¹ ≤ (1 + t) ^ 3 * (2 * w) :=
      mul_le_mul hR2 hinv (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a1 hK]
  have e2 : (2 * (Cr * (B + Cr)) + 32 * kK₂ N B Cl V₁ Cr lam) * (1 + t) ^ 3 * w =
      2 * (Cr * (B + Cr) * ((1 + t) ^ 3 * w)) + 32 * kK₂ N B Cl V₁ Cr lam * ((1 + t) ^ 3 * w) := by ring
  rw [e2]
  linarith

/-- **The conclusion of the statement at one level**, for every constant `C ≥ 2K₄, 2C_r(B + C_r) + 32K₂`. -/
theorem LvlData.concl (d : LvlData μ H Mq α Cv Kk B Cr V₁ s ft Cl Λ lam) {C : ℝ}
    (hC4 : 2 * kK₄ N B Cl V₁ Cr lam ≤ C) (hC2 : 2 * (Cr * (B + Cr)) + 32 * kK₂ N B Cl V₁ Cr lam ≤ C)
    (z : Pt (Torus L)) {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Ω₀ → Field ℤ (Lie N)} (hA : IsCentredGaussianField P A (scalarCov Cv)) (hW : Wick4 P A (scalarCov Cv)) :
    (∀ (l : ℕ), (l = 2 ∨ l = 4) → ∀ (r : ℕ) (qs : Fin l → Plaq ℤ) (as : Fin l → LieIdx N),
      1 ≤ r → 4 * r < (L : ℕ) → (∀ i, PlaqWithin (InCube 0 r) (qs i)) →
      (∀ i, PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) (qs i)) →
      Integrable (fun U => ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i))) μ ∧
      Integrable (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
      |∫ U, ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i)) ∂μ -
          ∫ ω, ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤
        C * α ^ (-theta0)) ∧
    ∀ (R : ℕ) (e e' : Link ℤ) (a a' : LieIdx N), 1 ≤ R → (R : ℝ) ≤ α ^ theta0 →
      InBox R e → InBox R e' →
      Integrable (fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
          inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a')) μ ∧
      Integrable (fun ω => inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
          inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a')) P ∧
      |∫ U, inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
            inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a') ∂μ -
          ∫ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
            inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') ∂P| ≤
        C * (1 + R) ^ 3 * α ^ (-theta0) := by
  have hw0 : 0 ≤ α ^ (-theta0) := Real.rpow_nonneg (by linarith [d.h.hα]) _
  have hK4 := d.kK₄_nonneg
  have hs4 : kK₄ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ ≤ C * α ^ (-theta0) := by
    calc kK₄ N B Cl V₁ Cr lam * (s : ℝ)⁻¹ ≤ kK₄ N B Cl V₁ Cr lam * (2 * α ^ (-theta0)) :=
          mul_le_mul_of_nonneg_left d.hinv hK4
      _ = (2 * kK₄ N B Cl V₁ Cr lam) * α ^ (-theta0) := by ring
      _ ≤ C * α ^ (-theta0) := mul_le_mul_of_nonneg_right hC4 hw0
  refine ⟨fun l hl r qs as hr hrL hq hqa => ?_, fun R e e' a a' hR hRα he he' => ?_⟩
  · have hqs : ∀ i, PlaqWithin (InCube 0 s) (qs i) := fun i => d.inCube_of_within (hqa i)
    rcases hl with rfl | rfl
    · have e1 : (fun U => ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i))) =
          fun U => inner ℝ (rootedPlaq α z r U (plaqAt z (qs 0))) (lieBasis N (as 0)) *
            inner ℝ (rootedPlaq α z r U (plaqAt z (qs 1))) (lieBasis N (as 1)) :=
        funext fun U => Fin.prod_univ_two _
      have e2 : (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) =
          fun ω => lieInner (testField (qs 0) (lieBasis N (as 0))) (A ω) *
            lieInner (testField (qs 1) (lieBasis N (as 1))) (A ω) :=
        funext fun ω => Fin.prod_univ_two _
      obtain ⟨i1, i2, hb⟩ := d.pair z hA hr hrL (hq 0) (hq 1) (hqs 0) (hqs 1) (as 0) (as 1)
      rw [e1, e2]
      refine ⟨i1, i2, hb.trans (le_trans ?_ hs4)⟩
      have : kK₂ N B Cl V₁ Cr lam ≤ kK₄ N B Cl V₁ Cr lam := by
        have h1 := d.kc₂_nonneg; have h2 := d.kK₂_nonneg; have h3 := d.h.hB
        have h4 : 0 ≤ kc₁ N Cl V₁ Cr lam * B ^ 3 := by unfold kc₁; positivity
        have h5 : 0 ≤ 3 * kc₂ Cl Cr lam * B ^ 2 := by positivity
        have h6 : 0 ≤ 3 * ((B ^ 2 + kK₂ N B Cl V₁ Cr lam) * kK₂ N B Cl V₁ Cr lam) := by positivity
        unfold kK₄; linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · obtain ⟨i1, i2, hb⟩ := d.four z hA hW hr hrL as hq hqs
      exact ⟨i1, i2, hb.trans hs4⟩
  · have hRs : R ≤ s := by
      have h1 : (R : ℝ) < (s : ℝ) + 1 := hRα.trans_lt d.hfl
      have h2 : R < s + 1 := by exact_mod_cast h1
      omega
    obtain ⟨i1, i2, hb⟩ := d.link z hA hR hRs a a' he he'
    refine ⟨i1, i2, hb.trans ?_⟩
    have h3 : 0 ≤ (1 + (R : ℝ)) ^ 3 * α ^ (-theta0) := by positivity
    calc (2 * (Cr * (B + Cr)) + 32 * kK₂ N B Cl V₁ Cr lam) * (1 + (R : ℝ)) ^ 3 * α ^ (-theta0)
        = (2 * (Cr * (B + Cr)) + 32 * kK₂ N B Cl V₁ Cr lam) * ((1 + (R : ℝ)) ^ 3 * α ^ (-theta0)) := by ring
      _ ≤ C * ((1 + (R : ℝ)) ^ 3 * α ^ (-theta0)) := mul_le_mul_of_nonneg_right hC2 h3
      _ = C * (1 + (R : ℝ)) ^ 3 * α ^ (-theta0) := by ring

end Data

end YMFlow.M456.Proofs.MovingMoments
