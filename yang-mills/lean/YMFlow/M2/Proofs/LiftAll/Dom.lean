module
public import YMFlow.M2.Statements.Linear
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc17
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Misc.Misc32
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Torus.Torus06

/-!
# LiftAll: the uniform bound of the right side of (e.longlift)

`longlift_dom`: there is `M` (depending on `j`, `B`, `C₀`) with `|C(k) T̂_j(k)* K̂(ℓk) B̂(ℓk)| ≤ M` on
`[-π,π]⁴ \ {0}` for every pair of forms with `C(k) = Π G Π`, `|G - |h|⁻²| ≤ C₀` and
`|K̂(q) - K̂₀(q)| ≤ C₀|q|⁴`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow Matrix

private theorem continuous_That (b r j : ℕ) :
    Continuous fun k : Dir → ℝ => (fun i i' => (That b r j (realK k))ᴴ i i' : Dir → Dir → ℂ) := by
  refine continuous_pi fun i => continuous_pi fun i' => ?_
  simp only [Matrix.conjTranspose_apply, That, Matrix.diagonal_apply]
  by_cases h : i' = i
  · simp only [h, if_true]
    unfold whatJ dirichletAvg realK
    fun_prop
  · simp only [h, if_false, star_zero]
    exact continuous_const

private theorem fourierField_eq (B : Link ℤ →₀ ℝ) (q : Dir → ℝ) (i : Dir) :
    fourierField (⇑B) q i = ∑ x ∈ B.support.image Prod.fst, (B (x, i) : ℂ) * star (ewave q x) := by
  unfold fourierField
  refine tsum_eq_sum fun x hx => ?_
  have : B (x, i) = 0 := by
    by_contra h
    exact hx (Finset.mem_image.2 ⟨(x, i), Finsupp.mem_support_iff.2 h, rfl⟩)
  simp [this]

private theorem continuous_fourier (B : Link ℤ →₀ ℝ) (ℓ : ℝ) :
    Continuous fun k : Dir → ℝ => fourierField (⇑B) (ℓ • k) := by
  refine continuous_pi fun i => ?_
  simp only [fourierField_eq]
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  have hc : Continuous fun a : Dir → ℝ => ewave (ℓ • a) x :=
    (continuous_ewave x).comp (continuous_const_smul ℓ)
  exact hc.star

private theorem kEuc_smul_pow (ℓ : ℝ) (k : Dir → ℝ) :
    kEuc (ℓ • k) ^ 4 = (ℓ ^ 2 * ∑ i, k i ^ 2) ^ 2 := by
  have h : ∑ i, (ℓ • k) i ^ 2 = ℓ ^ 2 * ∑ i, k i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  unfold kEuc
  have e : ∀ a : ℝ, Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 := fun a => by ring
  rw [e, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), h]

private theorem sumsq_smul (ℓ : ℝ) (k : Dir → ℝ) : ∑ i, (ℓ • k) i ^ 2 = ℓ ^ 2 * ∑ i, k i ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The bound of the transverse inverse: `|Π G Π| ≤ 16 (C₀ + |h|⁻²)`. -/
private theorem mnorm_trans_le {k : Dir → ℝ} (hk : 0 < hsq k) {G X : Matrix Dir Dir ℂ} {C₀ : ℝ}
    (hX : X = piK k * G * piK k) (hG : mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C₀) :
    mnorm X ≤ 64 * (C₀ + (hsq k)⁻¹) := by
  have hP := Lib.Misc.mnorm_piK_le k
  have hP0 := Lib.Torus.mnorm_nonneg (piK k)
  have hG' : mnorm G ≤ C₀ + (hsq k)⁻¹ := by
    have h1 := Lib.Misc.mnorm_add (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))
      (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))
    rw [sub_add_cancel] at h1
    have h2 := Lib.Misc.mnorm_smul_one_le ((hsq k : ℂ)⁻¹)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at h2
    linarith
  have hG0 := Lib.Torus.mnorm_nonneg G
  rw [hX]
  calc mnorm (piK k * G * piK k) ≤ 4 * mnorm (piK k * G) * mnorm (piK k) := Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * mnorm (piK k) * mnorm G) * mnorm (piK k) := by
        gcongr; exact Lib.Misc.mnorm_mul _ _
    _ = 16 * (mnorm (piK k) * mnorm (piK k)) * mnorm G := by ring
    _ ≤ 16 * (2 * 2) * (C₀ + (hsq k)⁻¹) := by gcongr
    _ = 64 * (C₀ + (hsq k)⁻¹) := by ring

/-- **The uniform bound** of the right side of (e.longlift) on `[-π,π]⁴ \ {0}`. -/
theorem longlift_dom (p : BlockParams) (j : ℕ) (B : Link ℤ →₀ ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ M : ℝ, ∀ (Km Kmj : Kern) (k : Dir → ℝ), k ∈ kbox → k ≠ 0 →
      (∃ G : Matrix Dir Dir ℂ, Km.transInv k = piK k * G * piK k ∧
        mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C₀) →
      mnorm (Kmj.symbolK (((p.b : ℝ) ^ j) • k) - symbolK0 (((p.b : ℝ) ^ j) • k)) ≤
        C₀ * kEuc (((p.b : ℝ) ^ j) • k) ^ 4 →
      ∀ i, ‖M2.LiftAll.longliftOf p Km Kmj j (⇑B) k i‖ ≤ M := by
  set ℓ : ℝ := (p.b : ℝ) ^ j with hℓ
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi)).exists_bound_of_continuousOn
    (continuous_That p.b p.r j).continuousOn
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi)).exists_bound_of_continuousOn
    (continuous_fourier B ℓ).continuousOn
  have hp := Real.pi_pos
  refine ⟨4096 * W * V * ((C₀ * (4 * Real.pi ^ 2) + Real.pi ^ 2 / 4) *
    (C₀ * ℓ ^ 4 * (4 * Real.pi ^ 2) + 3 * ℓ ^ 2)), fun Km Kmj k hk h0 ⟨G, hX, hG⟩ hK i => ?_⟩
  have hW' : mnorm (That p.b p.r j (realK k))ᴴ ≤ W := hW k hk
  have hV' : ‖fourierField (⇑B) (ℓ • k)‖ ≤ V := hV k hk
  have hW0 : 0 ≤ W := (Lib.Torus.mnorm_nonneg _).trans hW'
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hV'
  have hh := Lib.Misc.hsq_pos hk h0
  set s : ℝ := ∑ i, k i ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs1 : s ≤ 4 * Real.pi ^ 2 := Lib.Series.sumsq_le_box hk
  have hs2 : s * (hsq k)⁻¹ ≤ Real.pi ^ 2 / 4 := by
    rw [mul_inv_le_iff₀ hh]; exact Lib.Series.sumsq_le_hsq hk
  have hX' := mnorm_trans_le hh hX hG
  have hY : mnorm (Kmj.symbolK (ℓ • k)) ≤ C₀ * (ℓ ^ 2 * s) ^ 2 + 3 * (ℓ ^ 2 * s) := by
    have h1 := Lib.Misc.mnorm_add (Kmj.symbolK (ℓ • k) - symbolK0 (ℓ • k)) (symbolK0 (ℓ • k))
    rw [sub_add_cancel] at h1
    have h2 := Lib.Torus.mnorm_symbolK0_le (ℓ • k)
    have h3 := Lib.Torus.hsq_le (ℓ • k)
    rw [sumsq_smul] at h3
    rw [kEuc_smul_pow] at hK
    linarith
  have hX0 := Lib.Torus.mnorm_nonneg (Km.transInv k)
  have hY0 := Lib.Torus.mnorm_nonneg (Kmj.symbolK (ℓ • k))
  have hF : ‖M2.LiftAll.longliftOf p Km Kmj j (⇑B) k‖ ≤
      4 * mnorm (Km.transInv k) * (4 * W * (4 * mnorm (Kmj.symbolK (ℓ • k)) * V)) := by
    unfold M2.LiftAll.longliftOf
    refine (Lib.Misc.norm_mulVec_le_LiftAll _ _).trans ?_
    gcongr
    refine (Lib.Misc.norm_mulVec_le_LiftAll _ _).trans ?_
    gcongr
    refine (Lib.Misc.norm_mulVec_le_LiftAll _ _).trans ?_
    gcongr
  refine (norm_le_pi_norm _ i).trans (hF.trans ?_)
  have hA : (C₀ + (hsq k)⁻¹) * (C₀ * (ℓ ^ 2 * s) ^ 2 + 3 * (ℓ ^ 2 * s)) =
      (C₀ * s + s * (hsq k)⁻¹) * (C₀ * ℓ ^ 4 * s + 3 * ℓ ^ 2) := by ring
  have hB1 : C₀ * s + s * (hsq k)⁻¹ ≤ C₀ * (4 * Real.pi ^ 2) + Real.pi ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hs1 hC₀; linarith
  have hB2 : C₀ * ℓ ^ 4 * s + 3 * ℓ ^ 2 ≤ C₀ * ℓ ^ 4 * (4 * Real.pi ^ 2) + 3 * ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ C₀ * ℓ ^ 4); linarith
  have hhi : 0 ≤ (hsq k)⁻¹ := (inv_pos.2 hh).le
  calc 4 * mnorm (Km.transInv k) * (4 * W * (4 * mnorm (Kmj.symbolK (ℓ • k)) * V))
      ≤ 4 * (64 * (C₀ + (hsq k)⁻¹)) * (4 * W * (4 * (C₀ * (ℓ ^ 2 * s) ^ 2 + 3 * (ℓ ^ 2 * s)) * V)) := by
        gcongr
    _ = 4096 * W * V * ((C₀ * s + s * (hsq k)⁻¹) * (C₀ * ℓ ^ 4 * s + 3 * ℓ ^ 2)) := by
        rw [← hA]; ring
    _ ≤ _ := by gcongr

end YMFlow.M2.Proofs.LiftAll
