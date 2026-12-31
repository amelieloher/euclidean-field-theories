module

public import Phi44.Proofs.S7b.SmoothContCont.Variation
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform potential bounds and the exact affine operator identity for
the mixture in paper lines 1577 and 1597–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- The mixture potential, including its fixed part. -/
@[expose] public def affinePotential (W₀ : (X → ℝ) → ℝ) (W : I → (X → ℝ) → ℝ)
    (s : I → ℝ) (z : X → ℝ) : ℝ := W₀ z + ∑ i, s i * W i z

omit [DecidableEq X] in
public theorem affinePotential_smooth {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : ContDiff ℝ ∞ W₀) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (s : I → ℝ) :
    ContDiff ℝ ∞ (affinePotential W₀ W s) :=
  h₀.add (ContDiff.sum fun i _ => contDiff_const.mul (hW i))

private theorem partial_affine {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : ContDiff ℝ ∞ W₀) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (s : I → ℝ) (x : X) :
    sitePartial x (affinePotential W₀ W s) =
      affinePotential (sitePartial x W₀) (fun i => sitePartial x (W i)) s := by
  funext z
  have h (i : I) := (contDiff_const (c := s i)).mul (hW i)
  have he (i : I) : sitePartial x (fun y => s i * W i y) z = s i * sitePartial x (W i) z := by
    rw [hs_sitePartial_mul contDiff_const (hW i)]
    simp [sitePartial]
  change sitePartial x (fun t => W₀ t + ∑ i, s i * W i t) z = _
  unfold sitePartial
  rw [fderiv_fun_add (h₀.differentiable (by simp) z)
      ((ContDiff.sum fun i _ => h i).differentiable (by simp) z),
    fderiv_fun_sum (fun i _ => (h i).differentiable (by simp) z)]
  simp only [add_apply, sum_apply, affinePotential]
  congr 1
  exact Finset.sum_congr rfl fun i _ => he i

public theorem uniformPotential_affine {P : Type*} {W₀ : (X → ℝ) → ℝ}
    {W : I → (X → ℝ) → ℝ} (h₀ : HasBoundedHigherDerivs W₀)
    (hW : ∀ i, HasBoundedHigherDerivs (W i)) {s : P → I → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hMs : ∀ p i, |s p i| ≤ M) :
    UniformPotential (fun p => affinePotential W₀ W (s p)) := by
  refine ⟨fun p => affinePotential_smooth h₀.contDiff (fun i => (hW i).contDiff) (s p), ?_, ?_⟩
  · intro n hn
    obtain ⟨C₀, hC₀⟩ := h₀.bounded n hn
    choose C hC using fun i => (hW i).bounded n hn
    have hc₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
    have hc (i : I) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
    refine ⟨C₀ + ∑ i, M * C i, add_nonneg hc₀ (Finset.sum_nonneg fun i _ =>
      mul_nonneg hM (hc i)), fun p z => ?_⟩
    have hs (i : I) : ContDiff ℝ (n : ℕ) (fun t => s p i * W i t) :=
      contDiff_const.mul ((hW i).contDiff.of_le (by exact_mod_cast le_top))
    have h₀' : ContDiff ℝ (n : ℕ) W₀ := h₀.contDiff.of_le (by exact_mod_cast le_top)
    unfold affinePotential
    rw [fun_iteratedFDeriv_add_apply h₀'.contDiffAt
      (ContDiff.sum fun i _ => hs i).contDiffAt, iteratedFDeriv_sum (fun i _ => hs i)]
    simp only [Finset.sum_apply]
    refine (norm_add_le _ _).trans (add_le_add (hC₀ z)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    have he : iteratedFDeriv ℝ n (fun t => s p i * W i t) z =
        s p i • iteratedFDeriv ℝ n (W i) z :=
      by
        change iteratedFDeriv ℝ n (fun t => s p i • W i t) z = _
        have hd : ContDiff ℝ (n : ℕ) (W i) := (hW i).contDiff.of_le (by exact_mod_cast le_top)
        exact iteratedFDeriv_const_smul_apply' hd.contDiffAt
    rw [he, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hMs p i) (hC i z) (norm_nonneg _) hM
  · let D₀ := ∑ x, |sitePartial x W₀ 0|
    let D (i : I) := ∑ x, |sitePartial x (W i) 0|
    have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD (i) : 0 ≤ D i := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨D₀ + ∑ i, M * D i,
      add_nonneg hD₀ (Finset.sum_nonneg fun i _ => mul_nonneg hM (hD i)), fun p x => ?_⟩
    rw [partial_affine h₀.contDiff (fun i => (hW i).contDiff)]
    refine (abs_add_le ..).trans (add_le_add
      (Finset.single_le_sum (f := fun y => |sitePartial y W₀ 0|)
        (fun y _ => abs_nonneg _) (Finset.mem_univ x))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul]
    exact mul_le_mul (hMs p i)
      (Finset.single_le_sum (f := fun y => |sitePartial y (W i) 0|)
        (fun y _ => abs_nonneg _) (Finset.mem_univ x)) (abs_nonneg _) hM

/-- The Laplacian cancels in the difference of two mixture operators. -/
public theorem hsOperator_affine_difference {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : ContDiff ℝ ∞ W₀) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (s t : I → ℝ)
    {k : ℕ} (u : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) (J : Fin k → X) :
    hsOperator (affinePotential W₀ W t) u z J - hsOperator (affinePotential W₀ W s) u z J =
      ∑ i, (t i - s i) * hsVariation (W i) u z J := by
  have hp (r : I → ℝ) (x : X) :=
    partial_affine h₀ hW r x
  have hpp (r : I → ℝ) (x y : X) :
      sitePartial x (sitePartial y (affinePotential W₀ W r)) =
        affinePotential (sitePartial x (sitePartial y W₀))
          (fun i => sitePartial x (sitePartial y (W i))) r := by
    rw [hp r y, partial_affine (contDiff_sitePartial y h₀) (fun i => contDiff_sitePartial y (hW i))]
  simp only [hsOperator, hsVariation]
  simp only [hpp]
  simp only [hp, affinePotential, add_mul, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul, Finset.mul_sum, mul_add]
  have hswap (r : I → ℝ) :
      (∑ x, ∑ i, r i * sitePartial x (W i) z * sitePartial x (fun y => u y J) z) =
        ∑ i, ∑ x, r i * (sitePartial x (W i) z * sitePartial x (fun y => u y J) z) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hswap₂ (r : I → ℝ) :
      (∑ j, ∑ x, ∑ i, r i * sitePartial (J j) (sitePartial x (W i)) z *
        u z (Function.update J j x)) =
        ∑ i, ∑ j, ∑ x, r i *
          (sitePartial (J j) (sitePartial x (W i)) z * u z (Function.update J j x)) := by
    simp only [mul_assoc]
    let f (j : Fin k) (x : X) (i : I) := r i *
      (sitePartial (J j) (sitePartial x (W i)) z * u z (Function.update J j x))
    change (∑ j, ∑ x, ∑ i, f j x i) = ∑ i, ∑ j, ∑ x, f j x i
    calc
      _ = ∑ j, ∑ i, ∑ x, f j x i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [hswap, hswap₂]
  ring

end Phi44.Proofs.SmoothContCont
