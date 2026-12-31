module

public import SigmaModel.Statements.Bg.Gauss2.GaussianHomotopy
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# HasPolynomialJetsAlgebra

Polynomial jet bounds for the Gaussian homotopy and its coordinate divergence
(L3902, L3965–3973).
-/

public section

open Finset

namespace SigmaModel.Bg
namespace Homotopy

variable {ι : Type*} [Fintype ι]

theorem jets_add {f g : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (hg : HasPolynomialJets g) : HasPolynomialJets (f + g) := by
  refine ⟨hf.1.add hg.1, fun r => ?_⟩
  obtain ⟨C, k, hC, hfk⟩ := hf.2 r
  obtain ⟨D, l, hD, hgl⟩ := hg.2 r
  refine ⟨C + D, k + l, add_nonneg hC hD, fun z => ?_⟩
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hfk z).trans ?_) ((hgl z).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_right _ _)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_left _ _)) hD

theorem jets_mul {f g : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (hg : HasPolynomialJets g) : HasPolynomialJets (f * g) := by
  choose C k hC hfk using hf.2
  choose D l hD hgl using hg.2
  refine ⟨hf.1.mul hg.1, fun r => ?_⟩
  let s := range (r + 1)
  let K := ∑ i ∈ s, (k i + l (r - i))
  let A := fun i => (r.choose i : ℝ) * C i * D (r - i)
  have hA i : 0 ≤ A i := mul_nonneg (mul_nonneg (by positivity) (hC i)) (hD _)
  refine ⟨∑ i ∈ s, A i, K, sum_nonneg (fun i _ => hA i), fun z => ?_⟩
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 z (by simp)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ (r.choose i : ℝ) * (C i * (1 + ‖z‖) ^ k i) *
        (D (r - i) * (1 + ‖z‖) ^ l (r - i)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfk i z) (by positivity))
        (hgl (r - i) z) (norm_nonneg _) (by positivity [hC i])
    _ = A i * (1 + ‖z‖) ^ (k i + l (r - i)) := by rw [pow_add]; dsimp [A]; ring
    _ ≤ A i * (1 + ‖z‖) ^ K :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz (single_le_sum (f := fun j => k j + l (r - j))
          (fun _ _ => Nat.zero_le _) hi)) (hA i)

theorem jets_const (c : ℝ) : HasPolynomialJets (fun _ : ι → ℝ => c) := by
  refine ⟨contDiff_const, fun r => ⟨‖c‖, 0, norm_nonneg _, fun z => ?_⟩⟩
  cases r with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ r => simp [iteratedFDeriv_succ_const]

theorem jets_proj (i : ι) : HasPolynomialJets (fun z : ι → ℝ => z i) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change HasPolynomialJets (⇑L)
  refine ⟨L.contDiff, fun r => ?_⟩
  cases r with
  | zero =>
    refine ⟨1, 1, zero_le_one, fun z => ?_⟩
    rw [norm_iteratedFDeriv_zero, one_mul, pow_one]
    change ‖z i‖ ≤ _
    exact (norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)
  | succ r =>
    refine ⟨‖L‖, 0, norm_nonneg _, fun z => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑L) = fun _ => L from
      funext fun x => L.fderiv]
    cases r with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ r => simp [iteratedFDeriv_succ_const]

theorem jets_coordDeriv [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (i : ι) : HasPolynomialJets (coordDeriv i f) := by
  let e : ι → ℝ := Pi.single i 1
  have hd : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fderiv ℝ f) :=
    hf.1.fderiv_right (by simp)
  refine ⟨hd.clm_apply contDiff_const, fun r => ?_⟩
  obtain ⟨C, k, hC, hb⟩ := hf.2 (r + 1)
  refine ⟨‖e‖ * C, k, mul_nonneg (norm_nonneg _) hC, fun z => ?_⟩
  change ‖iteratedFDeriv ℝ r (fun x => fderiv ℝ f x e) z‖ ≤ _
  calc
    _ ≤ ‖e‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ f) z‖ :=
      norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by simp)
    _ ≤ _ := by
      rw [norm_iteratedFDeriv_fderiv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

theorem jets_sub {f g : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (hg : HasPolynomialJets g) : HasPolynomialJets (f - g) := by
  have h : f - g = f + ((fun _ => (-1 : ℝ)) * g) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h]
  exact jets_add hf (jets_mul (jets_const _) hg)

theorem jets_sum {α : Type*} (s : Finset α) {f : α → (ι → ℝ) → ℝ}
    (hf : ∀ i ∈ s, HasPolynomialJets (f i)) : HasPolynomialJets (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    change HasPolynomialJets (fun _ : ι → ℝ => 0)
    exact jets_const 0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact jets_add (hf a (mem_insert_self _ _)) (ih fun i hi => hf i (mem_insert_of_mem hi))

end Homotopy

theorem HasPolynomialJetsAlgebra.proof : HasPolynomialJetsAlgebra.Stmt := by
  intro ι _ _ f g hf hg
  exact ⟨Homotopy.jets_add hf hg, Homotopy.jets_mul hf hg,
    Homotopy.jets_const, Homotopy.jets_proj, Homotopy.jets_coordDeriv hf⟩

end SigmaModel.Bg
