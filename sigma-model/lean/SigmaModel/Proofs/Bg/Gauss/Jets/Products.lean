module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-!
# Bilinear products of factorial jets

The scalar product at L1370–L1376 and the products of smooth factors at L6976–L6982.
-/

public section

namespace SigmaModel.Bg

open Set Filter

private lemma sum_convolution_le_mul (r : ℕ) (a c : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (hc : ∀ m, 0 ≤ c m) :
    ∑ m ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (m + 1), a k * c (m - k) ≤
      (∑ i ∈ Finset.range (r + 1), a i) * ∑ i ∈ Finset.range (r + 1), c i := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
  refine (Finset.sum_nbij' (i := fun p => (p.2, p.1 - p.2)) (j := fun p => ⟨p.1 + p.2, p.1⟩)
    (t := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter fun p => p.1 + p.2 < r + 1)
    (g := fun p => a p.1 * c p.2) ?_ ?_ ?_ ?_ ?_).trans_le ?_
  · rintro ⟨m, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at h ⊢
    omega
  · rintro ⟨k, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at h ⊢
    omega
  · rintro ⟨m, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨k, l⟩ _
    simp
  · rintro ⟨m, k⟩ _
    rfl
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => mul_nonneg (ha _) (hc _)

theorem JetNormBilinear.proof : JetNormBilinear.Stmt := by
  intro V W₁ W₂ W _ _ _ _ _ _ _ _ B r f g x hf hg
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨u, hus, huo, hxu⟩ := mem_nhds_iff.1 (Filter.inter_mem hs ht)
  let a (m : ℕ) : ℝ := ((m.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ m f x‖
  let c (m : ℕ) : ℝ := ((m.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ m g x‖
  have h1 (m : ℕ) (hm : m ∈ Finset.range (r + 1)) :
      ((m.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ m (fun v => B (f v) (g v)) x‖ ≤
        ‖B‖ * ∑ k ∈ Finset.range (m + 1), a k * c (m - k) := by
    have hm' : (m : WithTop ℕ∞) ≤ r := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h := B.norm_iteratedFDerivWithin_le_of_bilinear (hfs.mono fun y hy => (hus hy).1)
      (hgt.mono fun y hy => (hus hy).2) huo.uniqueDiffOn hxu hm'
    rw [iteratedFDerivWithin_of_isOpen m huo hxu] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedFDerivWithin_of_isOpen k huo hxu, iteratedFDerivWithin_of_isOpen (m - k) huo hxu]
    have hch' : (m.choose k : ℝ) * k.factorial * (m - k).factorial = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    simp only [a, c]
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hmk0 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
    have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← hch']
    ring
  calc jetNorm r (fun v => B (f v) (g v)) x
      ≤ ∑ m ∈ Finset.range (r + 1), ‖B‖ * ∑ k ∈ Finset.range (m + 1), a k * c (m - k) :=
        Finset.sum_le_sum h1
    _ = ‖B‖ * ∑ m ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (m + 1), a k * c (m - k) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_convolution_le_mul r a c (fun _ => by positivity) fun _ => by positivity)
      (norm_nonneg B)

theorem JetNormMul.proof : JetNormMul.Stmt := by
  intro V A _ _ _ _ r f g x hf hg
  refine (JetNormBilinear.proof (ContinuousLinearMap.mul ℝ A) r f g x hf hg).trans ?_
  have h0 : 0 ≤ jetNorm r f x * jetNorm r g x :=
    mul_nonneg (JetNormNonneg.proof r f x) (JetNormNonneg.proof r g x)
  exact mul_le_of_le_one_left h0 (ContinuousLinearMap.opNorm_mul_le ℝ A)

end SigmaModel.Bg
