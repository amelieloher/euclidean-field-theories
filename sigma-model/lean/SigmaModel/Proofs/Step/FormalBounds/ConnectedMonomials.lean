module

public import SigmaModel.Proofs.Step.FormalBounds.GramCov
public import SigmaModel.Proofs.Step.FormalBounds.WickIndependence
public import SigmaModel.Proofs.Step.FormalBounds.WickRadius

/-!
# The joining covariance edge in a monomial pair (L1960, L1962, L2050–L2055)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type}

private theorem monomial_degree_add {m k : Monomial G G'} {D E : ℕ}
    (hm : m.sum (fun _ j => j) ≤ D) (hk : k.sum (fun _ j => j) ≤ E) :
    (m + k).sum (fun _ j => j) ≤ D + E := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact add_le_add hm hk

private theorem monomialCov_norm {ω : Leg G G' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : G → G → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D E : ℕ) {m k : Monomial G G'}
    (hm : m.sum (fun _ j => j) ≤ D) (hk : k.sum (fun _ j => j) ≤ E) :
    (monomialCov n C m k).NormLe ω
      ((wickConstant n (D + E) B + wickConstant n D B * wickConstant n E B) *
        monomialWeight ω m * monomialWeight ω k) := by
  unfold monomialCov
  have h1 := mean_monomial_bound hω hB hC n (D + E) (monomial_degree_add hm hk)
  have h2 := mean_monomial_bound hω hB hC n D hm
  have h3 := mean_monomial_bound hω hB hC n E hk
  convert normLe_sub h1 (normLe_mul h2 h3) using 1
  rw [monomialWeight_add]
  ring

private noncomputable def cutCov (C : G → G → ℝ) (A B : Set G) (x y : G) : ℝ := by
  classical
  exact if (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) then 0 else C x y

private theorem cutCov_cross (C : G → G → ℝ) (A B : Set G) (x : G) (hx : x ∈ A)
    (y : G) (hy : y ∈ B) : cutCov C A B x y = 0 ∧ cutCov C A B y x = 0 := by
  classical
  simp [cutCov, hx, hy]

private theorem cutCov_agree_left (C : G → G → ℝ) {A B : Set G} (h : Disjoint A B)
    (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) : C x y = cutCov C A B x y := by
  classical
  have hx' : x ∉ B := fun h' => Set.disjoint_left.mp h hx h'
  have hy' : y ∉ B := fun h' => Set.disjoint_left.mp h hy h'
  simp [cutCov, hx', hy']

private theorem cutCov_agree_right (C : G → G → ℝ) {A B : Set G} (h : Disjoint A B)
    (x : G) (hx : x ∈ B) (y : G) (hy : y ∈ B) : C x y = cutCov C A B x y := by
  classical
  have hx' : x ∉ A := fun h' => Set.disjoint_left.mp h h' hx
  have hy' : y ∉ A := fun h' => Set.disjoint_left.mp h h' hy
  simp [cutCov, hx', hy']

private theorem monomial_noiseIn (m : Monomial G G') :
    NoiseIn (monomialNoise m) (MvPolynomial.monomial m 1) := by
  intro s hs x hx
  rw [MvPolynomial.vars_monomial one_ne_zero] at hs
  exact ⟨s, hs, hx⟩

private theorem monomialCov_cut (C : G → G → ℝ) (n : ℕ) (m k : Monomial G G')
    (h : Disjoint (monomialNoise m) (monomialNoise k)) :
    monomialCov n C m k =
      (polyMean n C (MvPolynomial.monomial (m + k) 1) : Gram G G') -
      (polyMean n (cutCov C (monomialNoise m) (monomialNoise k))
        (MvPolynomial.monomial (m + k) 1) : Gram G G') := by
  let C' := cutCov C (monomialNoise m) (monomialNoise k)
  have hm := polyMean_noise_agree (cutCov_agree_left C h) n _
    (monomial_noiseIn m)
  have hk := polyMean_noise_agree (cutCov_agree_right C h) n _
    (monomial_noiseIn k)
  have hi := polyMean_independent C' (cutCov_cross C (monomialNoise m) (monomialNoise k))
    n (monomial_noiseIn m) (monomial_noiseIn k)
  rw [MvPolynomial.monomial_mul_monomial, mul_one] at hi
  unfold monomialCov
  rw [hm, hk, hi, MvPolynomial.coe_mul]

variable [AddCommGroup G] [AddCommGroup G']

private theorem covariance_entry_bound (T : Periods G) {c B : ℝ}
    {C : G → G → ℝ} (h : KernelLe T.dist c C B B) (x y : G) :
    |C x y| ≤ B * Real.exp (-c * T.dist x y) := by
  have h' := ((h.1 x).1.le_tsum y (fun z _ => by positivity)).trans (h.1 x).2
  rw [Real.norm_eq_abs] at h'
  have he : Real.exp (-c * T.dist x y) * Real.exp (c * T.dist x y) = 1 := by
    rw [← Real.exp_add, show -c * T.dist x y + c * T.dist x y = 0 by ring, Real.exp_zero]
  apply le_of_mul_le_mul_right ?_ (Real.exp_pos (c * T.dist x y))
  calc
    _ = Real.exp (c * T.dist x y) * |C x y| := mul_comm _ _
    _ ≤ _ := h'
    _ = _ := by rw [mul_assoc, he, mul_one]

theorem covariance_uniform_bound (T : Periods G) {c B : ℝ} (hc : 0 ≤ c)
    {C : G → G → ℝ} (h : KernelLe T.dist c C B B) (x y : G) : |C x y| ≤ B := by
  have hn : 0 ≤ ∑' z, Real.exp (c * T.dist x z) * ‖C x z‖ :=
    tsum_nonneg fun _ => by positivity
  have hB : 0 ≤ B := hn.trans (h.1 x).2
  exact (covariance_entry_bound T h x y).trans
    (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hc (dist_nonneg T x y)])))

private theorem cross_dist_bound (I : FormalInput G G') (Y Z : G') (m k : Monomial G G')
    (x : G) (hx : x ∈ monomialNoise m) (y : G) (hy : y ∈ monomialNoise k) :
    max 0 (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
        (I.fine.blockBase I.grid I.coarse Z) - monomialRadius I Y m - monomialRadius I Z k)
      ≤ I.fine.dist x y := by
  have h1 := noise_dist_le_radius I Y m x hx
  have h2 := noise_dist_le_radius I Z k y hy
  have ht1 := dist_triangle I.fine (I.fine.blockBase I.grid I.coarse Y) x
    (I.fine.blockBase I.grid I.coarse Z)
  have ht2 := dist_triangle I.fine x y (I.fine.blockBase I.grid I.coarse Z)
  rw [dist_symm I.fine y (I.fine.blockBase I.grid I.coarse Z)] at ht2
  exact max_le (dist_nonneg I.fine x y) (by linarith)

theorem connected_monomial_bound (I : FormalInput G G') {c B a : ℝ} (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hC : KernelLe I.fine.dist c I.ops.cov B B) (ha : 0 ≤ a)
    (D E : ℕ) (Y Z : G') {m k : Monomial G G'}
    (hm : m.sum (fun _ j => j) ≤ D) (hk : k.sum (fun _ j => j) ≤ E) :
    (monomialCov I.n I.ops.cov m k).NormLe (anchorWeight I.grid I.fine I.coarse a Y)
      ((wickConstant I.n (D + E) B + wickConstant I.n D B * wickConstant I.n E B +
        B * wickDiffConstant I.n (D + E) B) *
        monomialWeight (anchorWeight I.grid I.fine I.coarse a Y) m *
        monomialWeight (anchorWeight I.grid I.fine I.coarse a Y) k *
        Real.exp (-c * max 0 (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
          (I.fine.blockBase I.grid I.coarse Z) -
            monomialRadius I Y m - monomialRadius I Z k))) := by
  classical
  let R := max 0 (I.fine.dist (I.fine.blockBase I.grid I.coarse Y)
    (I.fine.blockBase I.grid I.coarse Z) - monomialRadius I Y m - monomialRadius I Z k)
  let ω := anchorWeight I.grid I.fine I.coarse a Y
  let K₁ := wickConstant I.n (D + E) B + wickConstant I.n D B * wickConstant I.n E B
  let K₂ := B * wickDiffConstant I.n (D + E) B
  have hω := anchorWeight_one_le I.grid I.fine I.coarse ha Y
  have hK₁ : 0 ≤ K₁ := add_nonneg (wickConstant_nonneg _ _ hB)
    (mul_nonneg (wickConstant_nonneg _ _ hB) (wickConstant_nonneg _ _ hB))
  have hK₂ : 0 ≤ K₂ := mul_nonneg hB (wickDiffConstant_nonneg _ _ hB)
  have hwm := zero_le_one.trans (monomialWeight_one_le hω m)
  have hwk := zero_le_one.trans (monomialWeight_one_le hω k)
  change (monomialCov I.n I.ops.cov m k).NormLe ω
    ((K₁ + K₂) * monomialWeight ω m * monomialWeight ω k * Real.exp (-c * R))
  have hC₀ := covariance_uniform_bound I.fine hc hC
  by_cases hdis : Disjoint (monomialNoise m) (monomialNoise k)
  · let C' := cutCov I.ops.cov (monomialNoise m) (monomialNoise k)
    have hC' (x y : G) : |C' x y| ≤ B := by
      dsimp [C', cutCov]
      split_ifs <;> simp [hB, hC₀]
    have hδ : 0 ≤ B * Real.exp (-c * R) := by positivity
    have hdiff (x y : G) : |I.ops.cov x y - C' x y| ≤ B * Real.exp (-c * R) := by
      dsimp [C', cutCov]
      split_ifs with hxy
      · rw [sub_zero]
        refine (covariance_entry_bound I.fine hC x y).trans ?_
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hc))) hB
        rcases hxy with hxy | hxy
        · exact cross_dist_bound I Y Z m k x hxy.1 y hxy.2
        · rw [dist_symm I.fine x y]
          exact cross_dist_bound I Y Z m k y hxy.2 x hxy.1
      · simpa only [sub_self, abs_zero, neg_mul] using hδ
    rw [monomialCov_cut I.ops.cov I.n m k hdis]
    have hd := (MvPolynomial.totalDegree_monomial_le (m + k) (1 : ℝ)).trans
      (monomial_degree_add hm hk)
    have h := polyMean_diff_norm hω hB hδ hC₀ hC' hdiff I.n
      (MvPolynomial.monomial (m + k) 1) hd
    apply normLe_mono h
    rw [polynomialMass_monomial, abs_one, one_mul, monomialWeight_add]
    change (B * Real.exp (-c * R)) * wickDiffConstant I.n (D + E) B *
      (monomialWeight ω m * monomialWeight ω k) ≤ _
    calc
      _ = K₂ * monomialWeight ω m * monomialWeight ω k * Real.exp (-c * R) := by
        dsimp [K₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) hwm) hwk) (Real.exp_nonneg _)
  · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hdis
    have hR := cross_dist_bound I Y Z m k x hx x hx'
    have hzero : I.fine.dist x x = 0 := le_antisymm
      ((ObsEnergy.dist_le I.fine (z := 0) (by simp)).trans (by simp [euclNorm]))
      (dist_nonneg I.fine _ _)
    rw [hzero] at hR
    have hR' : R = 0 := le_antisymm hR (le_max_left _ _)
    rw [hR', mul_zero, Real.exp_zero, mul_one]
    apply normLe_mono (monomialCov_norm hω hB hC₀ I.n D E hm hk)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hK₂) hwm) hwk

end SigmaModel.FormalBoundsEstimates
