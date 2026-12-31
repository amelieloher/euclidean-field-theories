module

public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-! Local derivative estimates for `NormalizeVectorDerivative`, `SpinJetChartBound`,
`JetNormCompDifference` and `JetNormMatrixLogDet` at L1361–1368, L1826–1869, L7073–7078
and L1509–1514.
-/

public section

open Set Filter

namespace SigmaModel.Bg.ChartEstimates

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem normCompAt {n : ℕ} {g : U → V} {f : V → W} {x : U}
    (hg : ContDiffAt ℝ n g x) (hf : ContDiffAt ℝ n f (g x)) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, ht, hft⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s, hs, hgs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨t', ht't, ht'o, hxt'⟩ := mem_nhds_iff.1 ht
  have hs2 : s ∩ g ⁻¹' t' ∈ nhds x :=
    inter_mem hs (hg.continuousAt.preimage_mem_nhds (ht'o.mem_nhds hxt'))
  obtain ⟨s', hs's, hs'o, hxs'⟩ := mem_nhds_iff.1 hs2
  rw [← iteratedFDerivWithin_of_isOpen n hs'o hxs']
  refine norm_iteratedFDerivWithin_comp_le (N := n) (t := t') (hft.mono ht't)
    (hgs.mono fun y hy => (hs's hy).1) le_rfl ht'o.uniqueDiffOn hs'o.uniqueDiffOn
    (fun y hy => (hs's hy).2) hxs' ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ht'o hxt']
    exact hC i hi
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hs'o hxs']
    exact hD i h1 hi

theorem normBilinearAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) {f : U → V} {g : U → W} {x : U} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.1 (inter_mem hs ht)
  rw [← iteratedFDerivWithin_of_isOpen n huo hxu]
  simpa only [iteratedFDerivWithin_of_isOpen _ huo hxu] using
    B.norm_iteratedFDerivWithin_le_of_bilinear (N := n)
      (hfs.mono fun y hy => (hu hy).1) (hgt.mono fun y hy => (hu hy).2)
      huo.uniqueDiffOn hxu (n := n) le_rfl

theorem normLinearCompAt {f : V → W} {x : U} {n : ℕ} (L : U →L[ℝ] V)
    (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 hs
  have hpre := hto.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hpre (show x ∈ L ⁻¹' t from hxt),
    L.iteratedFDerivWithin_comp_right (hfs.mono ht) hto.uniqueDiffOn hpre.uniqueDiffOn
      hxt le_rfl, iteratedFDerivWithin_of_isOpen n hto hxt]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n f (L x)) (fun _ => L)

theorem normLinearHigher (L : U →L[ℝ] V) (x : U) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  rw [h]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k => simp [iteratedFDeriv_succ_const]

theorem derivativeLeJet {r j : ℕ} (hj : j ≤ r) (f : V → W) (x : V) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (r.factorial : ℝ) * jetNorm r f x := by
  have h : ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖ ≤ jetNorm r f x :=
    Finset.single_le_sum (f := fun i => ((i.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ i f x‖)
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have hpos : (0 : ℝ) < j.factorial := by positivity
  have hr : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
  calc
    _ = j.factorial * (((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖) := by field_simp
    _ ≤ _ := mul_le_mul hr h (by positivity) (by positivity)

theorem jetLeOfDerivatives {r : ℕ} {f : V → W} {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ≤ r, ‖iteratedFDeriv ℝ i f x‖ ≤ C) : jetNorm r f x ≤ (r + 1) * C := by
  change (∑ i ∈ Finset.range (r + 1), ((i.factorial : ℝ)⁻¹) *
    ‖iteratedFDeriv ℝ i f x‖) ≤ _
  calc
    _ ≤ ∑ _i ∈ Finset.range (r + 1), C := by
      refine Finset.sum_le_sum fun i hi => ?_
      have invLe : (i.factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos i)
      exact (mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (by positivity)).trans (mul_le_of_le_one_left hC invLe)
    _ = _ := by simp

theorem derivativeSubConstant {n : ℕ} (hn : n ≠ 0) {f : V → W} {x : V}
    (hf : ContDiffAt ℝ n f x) (c : W) :
    iteratedFDeriv ℝ n (fun v => f v - c) x = iteratedFDeriv ℝ n f x := by
  rw [show (fun v => f v - c) = f - fun _ => c from rfl,
    iteratedFDeriv_sub_apply hf contDiffAt_const, iteratedFDeriv_const_of_ne hn]
  simp

end SigmaModel.Bg.ChartEstimates
