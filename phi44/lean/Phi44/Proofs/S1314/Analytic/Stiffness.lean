module

public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The quadratic term of a lattice-symmetric analytic symbol

The limit in the stiffness definition (paper line 223) follows from the
quadratic Taylor term. Independent coordinate reflections remove the
mixed terms, and coordinate permutations equate the diagonal terms.
-/

public section

open scoped Topology
open Filter Asymptotics

namespace Phi44.Proofs

private abbrev Momentum := Fin 4 → ℝ

private noncomputable def signedPerm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) :
    Momentum →L[ℝ] Momentum :=
  ContinuousLinearMap.pi fun k =>
    s k • (ContinuousLinearMap.proj (σ k) : Momentum →L[ℝ] ℝ)

private theorem diagonal_taylor_invariant {f : Momentum → ℝ}
    {p : FormalMultilinearSeries ℝ Momentum ℝ} (hf : HasFPowerSeriesAt f p 0)
    (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ x : Momentum, f (fun k => s k * x (σ k)) = f x)
    (n : ℕ) (x : Momentum) :
    p n (fun _ => signedPerm σ s x) = p n (fun _ => x) := by
  let L := signedPerm σ s
  have hc : HasFPowerSeriesAt f p (L 0) := by simpa only [map_zero] using hf
  have hc' := hc.compContinuousLinearMap (u := L)
  have he : f ∘ L = f := funext hs
  rw [he] at hc'
  have hz : HasFPowerSeriesAt 0 (p.compContinuousLinearMap L - p) 0 := by
    simpa only [sub_self] using hc'.sub hf
  exact sub_eq_zero.mp (hz.apply_eq_zero n x)

private noncomputable def basisMomentum (i : Fin 4) : Momentum := Pi.single i 1

private noncomputable def quadraticBilin
    (p : FormalMultilinearSeries ℝ Momentum ℝ) : Momentum →L[ℝ] Momentum →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ Momentum ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Momentum) ℝ (p 2))

private theorem quadraticBilin_diag (p : FormalMultilinearSeries ℝ Momentum ℝ) (x : Momentum) :
    quadraticBilin p x x = p 2 (fun _ => x) := by
  unfold quadraticBilin
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryLeftEquiv_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem basisMomentum_sum (x : Momentum) : ∑ i, x i • basisMomentum i = x := by
  classical
  ext j
  simp [basisMomentum, Finset.sum_apply, Pi.single_apply, mul_ite]

private theorem quadraticBilin_expand (B : Momentum →L[ℝ] Momentum →L[ℝ] ℝ) (x : Momentum) :
    B x x = ∑ i, ∑ j, (x i * x j) * B (basisMomentum i) (basisMomentum j) := by
  conv_lhs => rw [← basisMomentum_sum x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadraticBilin_mixed_zero (p : FormalMultilinearSeries ℝ Momentum ℝ)
    (hinv : ∀ σ s, (∀ k, s k = 1 ∨ s k = -1) → ∀ x,
      p 2 (fun _ => signedPerm σ s x) = p 2 (fun _ => x))
    {i j : Fin 4} (hij : i ≠ j) :
    quadraticBilin p (basisMomentum i) (basisMomentum j) +
      quadraticBilin p (basisMomentum j) (basisMomentum i) = 0 := by
  let s : Fin 4 → ℝ := fun k => if i = k then -1 else 1
  have h := hinv (Equiv.refl _) s (fun k => by by_cases hk : i = k <;> simp [s, hk])
    (basisMomentum i + basisMomentum j)
  have hs : signedPerm (Equiv.refl _) s (basisMomentum i + basisMomentum j) =
      -basisMomentum i + basisMomentum j := by
    ext k
    by_cases hki : i = k <;> by_cases hkj : j = k
    · exact (hij (hki.trans hkj.symm)).elim
    all_goals simp [signedPerm, s, hki, hkj, basisMomentum]
  rw [hs, ← quadraticBilin_diag, ← quadraticBilin_diag] at h
  simp only [map_add, map_neg, add_apply, neg_apply, neg_add, neg_neg] at h
  linarith

private theorem quadraticBilin_diag_eq (p : FormalMultilinearSeries ℝ Momentum ℝ)
    (hinv : ∀ σ s, (∀ k, s k = 1 ∨ s k = -1) → ∀ x,
      p 2 (fun _ => signedPerm σ s x) = p 2 (fun _ => x))
    (i j : Fin 4) :
    quadraticBilin p (basisMomentum i) (basisMomentum i) =
      quadraticBilin p (basisMomentum j) (basisMomentum j) := by
  have h := hinv (Equiv.swap i j) 1 (fun _ => Or.inl rfl) (basisMomentum j)
  have hs : signedPerm (Equiv.swap i j) 1 (basisMomentum j) = basisMomentum i := by
    ext k
    have hh : Equiv.swap i j k = j ↔ k = i := by
      rw [← (Equiv.swap i j).injective.eq_iff (b := i), Equiv.swap_apply_left]
    simp [signedPerm, basisMomentum, Pi.single_apply, hh]
  rw [hs, ← quadraticBilin_diag, ← quadraticBilin_diag] at h
  exact h

private theorem quadratic_eq (p : FormalMultilinearSeries ℝ Momentum ℝ)
    (hinv : ∀ σ s, (∀ k, s k = 1 ∨ s k = -1) → ∀ x,
      p 2 (fun _ => signedPerm σ s x) = p 2 (fun _ => x)) (x : Momentum) :
    p 2 (fun _ => x) =
      quadraticBilin p (basisMomentum 0) (basisMomentum 0) * ∑ i, x i ^ 2 := by
  let B := quadraticBilin p
  let a := B (basisMomentum 0) (basisMomentum 0)
  have he : B x x = ∑ i, ∑ j, (x i * x j) * B (basisMomentum i) (basisMomentum j) :=
    quadraticBilin_expand B x
  have he' : B x x = ∑ i, ∑ j, (x i * x j) * B (basisMomentum j) (basisMomentum i) := by
    rw [Finset.sum_comm, he]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (x i) (x j)]
  have hs : B x x + B x x = ∑ i, ∑ j,
      (x i * x j) * (B (basisMomentum i) (basisMomentum j) + B (basisMomentum j) (basisMomentum i)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← he, ← he']
  have hterm (i j : Fin 4) : (x i * x j) *
      (B (basisMomentum i) (basisMomentum j) + B (basisMomentum j) (basisMomentum i)) =
      if j = i then (2 * a) * x i ^ 2 else 0 := by
    split_ifs with h
    · subst j
      dsimp [B, a]
      rw [quadraticBilin_diag_eq p hinv i 0]
      ring
    · change (x i * x j) * (quadraticBilin p (basisMomentum i) (basisMomentum j) +
          quadraticBilin p (basisMomentum j) (basisMomentum i)) = 0
      rw [quadraticBilin_mixed_zero p hinv (Ne.symm h), mul_zero]
  simp_rw [hterm] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at hs
  change B x x + B x x = (2 * a) * _ at hs
  rw [← quadraticBilin_diag]
  change B x x = a * _
  linarith

/-- An analytic function invariant under signed permutations has a
direction-independent stiffness quotient at the origin. -/
theorem exists_stiffness_limit_of_analytic_symmetry (f : (Fin 4 → ℝ) → ℝ)
    (hf : AnalyticAt ℝ f 0)
    (hinv : ∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
      (∀ k, s k = 1 ∨ s k = -1) → ∀ x, f (fun k => s k * x (σ k)) = f x) :
    ∃ a : ℝ, Tendsto (fun x => (f x - f 0) / euclidNorm x ^ 2)
      (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 a) := by
  obtain ⟨p, hp⟩ := hf
  let a := quadraticBilin p (basisMomentum 0) (basisMomentum 0)
  have hlin (x : Momentum) : p 1 (fun _ => x) = 0 := by
    have h := diagonal_taylor_invariant hp (Equiv.refl _) (fun _ => -1)
      (hinv _ _ fun _ => Or.inr rfl) 1 x
    have he : signedPerm (Equiv.refl (Fin 4)) (fun _ => -1) x = -x := by
      ext k
      simp [signedPerm]
    rw [he] at h
    let B := continuousMultilinearCurryFin1 ℝ Momentum ℝ (p 1)
    have hB (y : Momentum) : B y = p 1 (fun _ => y) := by
      unfold B
      rw [continuousMultilinearCurryFin1_apply]
      rfl
    rw [← hB, ← hB, map_neg] at h
    rw [← hB]
    linarith
  have hquad (x : Momentum) : p 2 (fun _ => x) = a * ∑ i, x i ^ 2 :=
    quadratic_eq p (fun σ s hs => diagonal_taylor_invariant hp σ s (hinv σ s hs) 2) x
  have hnorm (x : Momentum) : euclidNorm x ^ 2 = ∑ i, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have hpart (x : Momentum) : p.partialSum 3 x = f 0 + a * euclidNorm x ^ 2 := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, hp.coeff_zero, hlin, add_zero, hquad, hnorm]
  have hrem : (fun x => f x - (f 0 + a * euclidNorm x ^ 2)) =O[𝓝 (0 : Momentum)]
      (fun x => ‖x‖ ^ 3) := by
    simpa only [zero_add, hpart] using hp.isBigO_sub_partialSum_pow 3
  have hle (x : Momentum) : ‖x‖ ^ 2 ≤ euclidNorm x ^ 2 := by
    rw [hnorm]
    have hn : ‖x‖ ≤ √(∑ i, x i ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (sq_abs (x i) ▸
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    nlinarith only [hn, norm_nonneg x, Real.sqrt_nonneg (∑ i, x i ^ 2),
      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (x i))]
  have hsmall : (fun x => f x - (f 0 + a * euclidNorm x ^ 2)) =o[𝓝 (0 : Momentum)]
      (fun x => euclidNorm x ^ 2) :=
    (hrem.trans_isLittleO (isLittleO_norm_pow_norm_pow (by decide : 2 < 3))).trans_isBigO
      (isBigO_of_le _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖),
          abs_of_nonneg (sq_nonneg (euclidNorm x))]
        exact hle x)
  have hzero := hsmall.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : Momentum) ≤ 𝓝 0)
  refine ⟨a, ?_⟩
  have ht := hzero.const_add a
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : Momentum)) (s := ({0}ᶜ : Set Momentum))] with x hx
  have hx' : x ≠ 0 := hx
  have hd : euclidNorm x ^ 2 ≠ 0 := by
    have hn : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx') _
    exact (hn.trans_le (hle x)).ne'
  generalize euclidNorm x ^ 2 = d at hd ⊢
  field_simp [hd]
  ring

end Phi44.Proofs
