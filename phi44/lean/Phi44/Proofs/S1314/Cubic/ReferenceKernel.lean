module

public import Phi44.Proofs.S1314.Cubic.KernelPointwise
public import Phi44.Proofs.S1314.Cubic.KernelSymmetry
public import Phi44.Proofs.S1314.Cubic.ReferenceTranslation
public import Phi44.Statements.S7.GaussianReference

/-!
# The Gaussian reference resolvent kernel on the torus

The positive-rate solution is a cubic Wick polynomial whose kernel
has the translation, symmetry and exponential bounds in lines
4796–4800.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

@[expose] public noncomputable def cubicReferenceSource (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) : TorusSite N × TorusSite N × TorusSite N → ℝ :=
  let J := condMean b 0 m N ν t
  cubicSourceKernel J (fun x => ((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x)

@[expose] public noncomputable def cubicReferenceKernel (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t u : ℝ) : TorusSite N × TorusSite N × TorusSite N → ℝ :=
  (cubicTensorMatrix (refCov b m N ν t)⁻¹ u)⁻¹ *ᵥ cubicReferenceSource b m N ν t

@[expose] public noncomputable def cubicReferenceSolution (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t u : ℝ) : TorusField N → ℝ :=
  cubicWickTensor (refCov b m N ν t) (cubicReferenceKernel b m N ν t u)

private theorem cubic_referenceSource_translate (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (a i j k : TorusSite N) :
    cubicReferenceSource b m N ν t (i + a, j + a, k + a) = cubicReferenceSource b m N ν t (i, j, k) := by
  let J := condMean b 0 m N ν t
  let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
  let d : Equiv.Perm (TorusSite (b ^ m * N)) := Equiv.addRight (scaleSite (b ^ m) a)
  have he (x : TorusSite (b ^ m * N)) (y : TorusSite N) : J (d x) (e y) = J x y :=
    cubic_condMean_translate ha hb hodd hN m hν ht a y x
  have hh (x : TorusSite (b ^ m * N)) : (J *ᵥ fun _ => 1) (d x) = (J *ᵥ fun _ => 1) x := by
    change (∑ y, J (d x) y * 1) = ∑ y, J x y * 1
    calc
      _ = ∑ y, J (d x) (e y) * 1 := (Equiv.sum_comp e (fun y => J (d x) y * 1)).symm
      _ = _ := by simp only [he]
  exact cubic_sourceKernel_invariant J (fun x => ((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x) e d he
    (fun x => congrArg (((N : ℝ) ^ 2)⁻¹ * ·) (hh x)) i j k

public theorem cubic_referenceKernel_translate (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t u : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hC : (refCov b m N ν t).PosDef) (hu : 0 < u) (a i j k : TorusSite N) :
    cubicReferenceKernel b m N ν t u (i + a, j + a, k + a) = cubicReferenceKernel b m N ν t u (i, j, k) :=
  cubic_tensor_resolvent_invariant (refCov b m N ν t)⁻¹ (posDef_inv_iff.mpr hC).posSemidef hu (Equiv.addRight a)
    (fun x y => (cubic_refCov_translate ha hb hodd hN m hν ht a x y).2)
    (cubicReferenceSource b m N ν t) (fun x y z => cubic_referenceSource_translate ha hb hodd hN m hν ht a x y z)
    i j k

public theorem cubic_referenceKernel_symmetric {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t u : ℝ}
    (hC : (refCov b m N ν t).PosDef) (hu : 0 < u) :
    let F := cubicReferenceKernel b m N ν t u
    (∀ i j k, F (j, i, k) = F (i, j, k)) ∧ (∀ i j k, F (i, k, j) = F (i, j, k)) := by
  let J := condMean b 0 m N ν t
  have h := cubic_sourceKernel_symmetric J (fun x => ((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x)
  exact cubic_tensor_resolvent_symmetric (refCov b m N ν t)⁻¹ (posDef_inv_iff.mpr hC).posSemidef hu
    (cubicReferenceSource b m N ν t) h.1 h.2

/-- The reference solution satisfies the pointwise Gaussian
resolvent equation for the zero-momentum source. -/
public theorem cubic_referenceSolution_equation {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t u : ℝ}
    (hC : (refCov b m N ν t).PosDef) (hu : 0 < u) (φ : TorusField N) :
    let F := cubicReferenceSolution b m N ν t u
    (↑((∑ x, ((((refCov b m N ν t)⁻¹ *ᵥ φ) x) * sitePartial x F φ -
      sitePartial x (sitePartial x F) φ)) + u * F φ) : ℂ) = wickCube b m N ν t 0 φ := by
  let C := refCov b m N ν t
  have hCd : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hC.isUnit
  have hC' : C.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian.eq
  have hA := (posDef_inv_iff.mpr hC).posSemidef
  intro F
  have he := cubic_wickTensor_generator C C⁻¹ (cubicReferenceKernel b m N ν t u)
    hC' (nonsing_inv_mul _ hCd) hu hA φ
  rw [show (cubicTensorMatrix C⁻¹ u *ᵥ cubicReferenceKernel b m N ν t u) =
    cubicReferenceSource b m N ν t from cubic_tensor_resolvent_mulVec hA hu _] at he
  rw [cubic_zero_wave_source]
  exact congrArg Complex.ofReal he

/-- The exponential reference-kernel envelope for rates bounded
away from zero. The constants are chosen before the torus and level. -/
public theorem cubic_referenceKernel_localized (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {s₂ : ℝ} (hs₂ : 0 < s₂) :
    ∃ r > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ (m : ℕ) (ν t u : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc (0 : ℝ) 1 → s₂ ≤ u →
      ∀ p, |cubicReferenceKernel b m N ν t u p| ≤
        B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight p) := by
  obtain ⟨c, hc, K, hK, hG⟩ := hG
  let H := 6 * K * ((32 / c ^ 2) * coerciveExpMass (c / 4))
  have hH : 0 < H := by
    have := coerciveExpMass_pos (show 0 < c / 4 by positivity)
    dsimp [H]
    positivity
  let r := min (c / 16) (Real.sqrt (s₂ / H))
  have hr : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hrc : r ≤ c / 16 := min_le_left _ _
  have hsmall : r ^ 2 * H ≤ s₂ := by
    have hh := pow_le_pow_left₀ hr.le (min_le_right (c / 16) (Real.sqrt (s₂ / H))) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    exact (le_div_iff₀ hH).mp hh
  let D := K ^ 3 * (2 * (1 + 8 / c)) ^ 4
  let B := (2 / s₂) * (D * coerciveExpMass (2 * (c / 8 - r)))
  have hcr : 0 < 2 * (c / 8 - r) := by linarith only [hc, hrc]
  have hExp := coerciveExpMass_pos hcr
  refine ⟨r, hr, B, by dsimp [B, D]; positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν t u hν ht hu p
  have hu' := hs₂.trans_le hu
  obtain ⟨hC, _, _, _, _, hdec, hprof, _, hrow, _, _⟩ := (hG b hb hodd).1 N hN m ν hν t ht
  let J := condMean b 0 m N ν t
  let s := b ^ m
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hJs (x : TorusSite (s * N)) (y : TorusSite N) :
      |J x y| ≤ K / (s : ℝ) * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)) := by
    have h := hprof 0 (Nat.zero_le m) x y
    have hh := (le_add_of_nonneg_right (abs_nonneg _) : |J x y| ≤
      |J x y| + |deriv (fun ν' => condMean b 0 m N ν' t x y) ν|).trans
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _))).trans h)
    simpa only [s, Nat.cast_pow, Nat.sub_zero, div_eq_mul_inv] using hh
  let v (x : TorusSite (s * N)) := ((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x
  have hv (x : TorusSite (s * N)) : |v x| ≤ 1 / ((N : ℝ) ^ 2 * s) := by
    have h0 := congrFun hrow x
    have hτ : 0 ≤ tau b m := (tau_mem_Icc hb m).1
    have h1 : (1 + tau b m * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [mul_nonneg hτ ht.1.le])
    change |((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x| ≤ _
    have hpos : 0 ≤ 1 + tau b m * t := by linarith only [mul_nonneg hτ ht.1.le]
    rw [h0, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * (((b : ℝ) ^ m)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = _ := by simp only [s, Nat.cast_pow, mul_one, one_div, _root_.mul_inv_rev]; ring
  have hZ (q : TorusSite N × TorusSite N × TorusSite N) : |cubicReferenceSource b m N ν t q| ≤
      D / (N : ℝ) ^ 2 * Real.exp (-(c / 8) * cubicRelativeWeight q) := by
    change |cubicSourceKernel J v q| ≤ D / (N : ℝ) ^ 2 * Real.exp (-(c / 8) * cubicRelativeWeight q)
    simpa only [one_mul, D] using cubic_sourceKernel_localized hc hK.le zero_le_one J hJs v hv q
  have hAd (i j : TorusSite N) : |(refCov b m N ν t)⁻¹ i j| ≤ K * Real.exp (-c * torusDist i j) :=
    (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hdec i j)))
  have hPt := cubic_kernel_pointwise (refCov b m N ν t)⁻¹ (posDef_inv_iff.mpr hC).posSemidef
    hc hK.le hu' hAd hr.le (by linarith only [hc, hrc])
    (show 0 ≤ D by dsimp [D]; positivity) (by linarith only [hcr]) (hsmall.trans hu)
    _ hZ (fun x y z e => cubic_referenceKernel_translate ha hb hodd hN m hν ht hC hu' e x y z) p
  refine hPt.trans ?_
  dsimp only [B]
  gcongr

end Phi44.Proofs
