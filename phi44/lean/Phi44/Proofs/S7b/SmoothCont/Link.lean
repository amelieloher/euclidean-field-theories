module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S12.OneLink.Column
import Phi44.Proofs.S7b.SmoothCont.Tensor
import Phi44.Proofs.S7b.SmoothCont.Growth
import Phi44.Proofs.S7b.HsInv.Coercivity

/-! Uniform column and derivative bounds for the conditional transfer
matrix in paper lines 3904–3912. -/

open MeasureTheory
open scoped ContDiff Matrix

namespace Phi44.Proofs.SmoothCont

private theorem memLp_sum_sq {X I : Type*} [Fintype X] [Fintype I] {μ : Measure (X → ℝ)}
    {u : (X → ℝ) → I → ℝ} (hu : ∀ i, Continuous (fun z => u z i))
    (hexp : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) μ)
    (hg : ∀ i, ∃ B a : ℝ, ∀ z, ‖u z i‖ ≤ B * Real.exp (a * ‖z‖)) :
    MemLp (fun z => ∑ i, u z i ^ 2) 2 μ := by
  apply memLp_finsetSum
  intro i _
  obtain ⟨B, a, hb⟩ := hg i
  refine memLp_two_of_exp_bound (C := B ^ 2) (a := 2 * a) hexp
    ((hu i).pow 2).aestronglyMeasurable fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (u z i)]
  calc
    _ ≤ (B * Real.exp (a * ‖z‖)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hb z) 2
    _ = _ := by rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]; congr 2; ring

private theorem tensor_entry_bound {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    {W : (X → ℝ) → ℝ} {u F : (X → ℝ) → (Fin k → X) → ℝ} {c : ℝ}
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W) (hc : 0 < c) (hk : 0 < k)
    (hH : HessianGE c W)
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I))
    (hexp : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) (gibbsLaw W))
    (hg : ∀ I, ∃ B a : ℝ, ∀ z, ‖u z I‖ ≤ B * Real.exp (a * ‖z‖))
    (hEq : ∀ z I, hsOperator W u z I = F z I)
    {B : ℝ} (hF : ∀ z I, |F z I| ≤ B) :
    ∀ z I, |u z I| ≤ Real.sqrt (((k : ℝ) * c)⁻¹ ^ 2 * (Fintype.card (Fin k → X) * B ^ 2)) := by
  have hb (z : X → ℝ) : ∑ I, F z I ^ 2 ≤ Fintype.card (Fin k → X) * B ^ 2 := by
    calc
      _ ≤ ∑ _I : Fin k → X, B ^ 2 := Finset.sum_le_sum fun I _ => by
        rw [← sq_abs (F z I)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF z I) 2
      _ = _ := by simp
  have ht := tensor_sq_le hD hW hc hk hH hu (memLp_sum_sq (fun I => (hu I).continuous) hexp hg) hEq hb
  intro z I
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun J _ => sq_nonneg (u z J)) (Finset.mem_univ I)).trans (ht z))

private theorem slice_fderiv_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {f : (Y → ℝ) × (X → ℝ) → ℝ} (hf : Differentiable ℝ f) (s : Y → ℝ) (z : X → ℝ) :
    ‖fderiv ℝ (fun x => f (s, x)) z‖ ≤ ‖fderiv ℝ f (s, z)‖ := by
  let L : (X → ℝ) →L[ℝ] (Y → ℝ) × (X → ℝ) := ContinuousLinearMap.inr ℝ _ _
  have h : HasFDerivAt (fun x : X → ℝ => (s, x)) L z := by
    simpa [L, ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have he : fderiv ℝ (fun x => f (s, x)) z = (fderiv ℝ f (s, z)).comp L :=
    ((hf (s, z)).hasFDerivAt.comp z h).fderiv
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _))

private theorem third_bound {N : ℕ} [NeZero N] {V : TorusField N → ℝ}
    (hV : HasBoundedHigherDerivs V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z xs, |derivEntry 3 V z xs| ≤ B := by
  obtain ⟨B, hB⟩ := hV.bounded 3 (by decide)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun z xs => ?_⟩
  rw [← Real.norm_eq_abs, derivEntry]
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    ((iteratedFDeriv ℝ 3 V z).le_opNorm (fun i => Pi.single (xs i) 1)).trans
      (mul_le_mul_of_nonneg_right (hB z) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- Uniform in both the fine and coarse fields. The local exponential
envelope is used for square integrability in the maximum principle. -/
public theorem conditional_link_bounds (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    (hGibbs : GibbsLaw.ExpMoments.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {V : TorusField (b * N) → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : HasBoundedHigherDerivs V) (hH : ∀ s, HessianGE c (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : ∀ s, IsTransfer b V s (J s)) :
    (∀ s, HasGibbsDensity (conditionalPotential b V s)) ∧
    (∀ x y, ContDiff ℝ ∞ (fun q : TorusField N × TorusField (b * N) => J q.1 q.2 x y)) ∧
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ s z x y, |J s z x y| ≤ B) ∧
      ∀ s z x y p, |sitePartial p (fun t => J t z x y) s| ≤ D := by
  classical
  let X := TorusSite (b * N)
  let Y := TorusSite N
  let T := blockAvg b N
  have hW (s : Y → ℝ) := (oneLink_cond_bounded hV s).contDiff
  have hμ (s : Y → ℝ) := hGibbs X _ c hc ((hW s).of_le (by simp)) (hH s)
  have hD (s : Y → ℝ) := (hμ s).1
  have hsm (x : X) (y : Y) := oneLink_joint_smooth hSmooth hV hc hH hD hJ x y
  have hG (x : X) (y : Y) : ContDiff ℝ ∞ (oneLinkCol J y x) := (hsm x y).1
  refine ⟨hD, hG, ?_⟩
  let R : ℝ := ∑ x : X, ∑ y : Y, |Tᵀ x y|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT (x : X) (y : Y) : |Tᵀ x y| ≤ R :=
    (Finset.single_le_sum (fun y' _ => abs_nonneg (Tᵀ x y')) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => abs_nonneg (Tᵀ x' y')) (Finset.mem_univ x))
  let C (k : ℕ) (M : ℝ) :=
    Real.sqrt (((k : ℝ) * c)⁻¹ ^ 2 * (Fintype.card (Fin k → X) * M ^ 2))
  have hC (k : ℕ) (M : ℝ) : 0 ≤ C k M := Real.sqrt_nonneg _
  have hj (s : Y → ℝ) (z : X → ℝ) (x : X) (y : Y) : |J s z x y| ≤ C 1 R := by
    let u (z : X → ℝ) (I : Fin 1 → X) := J s z (I 0) y
    have hu (I : Fin 1 → X) := (hJ s).contDiff (I 0) y
    have hg (I : Fin 1 → X) : ∃ B a : ℝ, ∀ z, ‖u z I‖ ≤ B * Real.exp (a * ‖z‖) := by
      obtain ⟨K, a, hK⟩ := (hsm (I 0) y).2 s
      obtain ⟨B, b, _, _, hB⟩ := exp_value_bound ((hu I).differentiable (by simp))
        (fun z => (slice_fderiv_bound ((hG (I 0) y).differentiable (by simp)) s z).trans (hK z))
      exact ⟨B, b, hB⟩
    exact tensor_entry_bound (hD s) (hW s) hc (by decide) (hH s) hu (hμ s).2.2 hg
      ((hJ s).equation y) (fun _ I => hT (I 0) y) z (fun _ => x)
  obtain ⟨A, hA, hthird⟩ := third_bound hV
  let B₁ := C 1 R
  let B₂ := C 2 (Fintype.card X * (A * B₁))
  have hfine (s : Y → ℝ) (z : X → ℝ) (p x : X) (y : Y) :
      |sitePartial p (fun t => J s t x y) z| ≤ B₂ := by
    let u (z : X → ℝ) (I : Fin 2 → X) := sitePartial (I 0) (fun t => J s t (I 1) y) z
    have hu (I : Fin 2 → X) : ContDiff ℝ ∞ (fun z => u z I) :=
      contDiff_sitePartial _ ((hJ s).contDiff _ _)
    have hg (I : Fin 2 → X) : ∃ B a : ℝ, ∀ z, ‖u z I‖ ≤ B * Real.exp (a * ‖z‖) := by
      obtain ⟨K, a, hK⟩ := (hsm (I 1) y).2 s
      refine ⟨K, a, fun z => ?_⟩
      change ‖sitePartial (I 0) (fun t => oneLinkCol J y (I 1) (s, t)) z‖ ≤ _
      rw [sitePartial_slice ((hG (I 1) y).differentiable (by simp))]
      have hn : ‖oneLinkFieldDir (Y := Y) (I 0)‖ = 1 := by
        simp [oneLinkFieldDir, Prod.norm_def, Pi.norm_single]
      have hb := (fderiv ℝ (oneLinkCol J y (I 1)) (s, z)).le_opNorm (oneLinkFieldDir (I 0))
      rw [hn, mul_one] at hb
      exact hb.trans (hK z)
    refine tensor_entry_bound (hD s) (hW s) hc (by decide) (hH s) hu (hμ s).2.2 hg
      (oneLink_phi_eq hV.contDiff hG hJ y s) (B := Fintype.card X * (A * B₁)) ?_ z ![p, x]
    intro t I
    rw [abs_neg]
    calc
      _ ≤ ∑ q, |derivEntry 3 V t ![I 0, I 1, q] * J s t q y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : X, A * B₁ := Finset.sum_le_sum fun q _ => by
        rw [abs_mul]
        exact mul_le_mul (hthird t _) (hj s t q y) (abs_nonneg _) hA
      _ = _ := by simp
  let B₃ := C 1 (Fintype.card X * (R * B₂))
  refine ⟨B₁, B₃, hC _ _, hC _ _, hj, fun s z x y p => ?_⟩
  let u (z : X → ℝ) (I : Fin 1 → X) := sitePartial p (fun t => J t z (I 0) y) s
  have he (z : X → ℝ) (I : Fin 1 → X) :
      u z I = oneLinkDir (oneLinkCol J y (I 0)) (oneLinkCoarseDir p) (s, z) :=
    sitePartial_slice_coarse ((hG (I 0) y).differentiable (by simp)) z p s
  have hu (I : Fin 1 → X) : ContDiff ℝ ∞ (fun z => u z I) := by
    simp_rw [he]
    exact (oneLinkDir_contDiff (hG (I 0) y) _).comp (contDiff_const.prodMk contDiff_id)
  have hg (I : Fin 1 → X) : ∃ B a : ℝ, ∀ z, ‖u z I‖ ≤ B * Real.exp (a * ‖z‖) := by
    obtain ⟨K, a, hK⟩ := (hsm (I 0) y).2 s
    refine ⟨K, a, fun z => ?_⟩
    rw [he]
    have hn : ‖oneLinkCoarseDir (X := X) p‖ = 1 := by
      simp [oneLinkCoarseDir, Prod.norm_def, Pi.norm_single]
    have hb := (fderiv ℝ (oneLinkCol J y (I 0)) (s, z)).le_opNorm (oneLinkCoarseDir p)
    rw [hn, mul_one] at hb
    exact hb.trans (hK z)
  refine tensor_entry_bound (hD s) (hW s) hc (by decide) (hH s) hu (hμ s).2.2 hg
    (oneLink_coarse_eq hV.contDiff hG hJ y p s) (B := Fintype.card X * (R * B₂)) ?_ z (fun _ => x)
  intro t I
  calc
    _ ≤ ∑ q, |T p q * sitePartial q (fun v => J s v (I 0) y) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q : X, R * B₂ := Finset.sum_le_sum fun q _ => by
      rw [abs_mul]
      exact mul_le_mul (hT q p) (hfine s t q (I 0) y) (abs_nonneg _) hR
    _ = _ := by simp

end Phi44.Proofs.SmoothCont
