module

public import YMFlow.M2.Proofs.HeatGauss.Compare
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.SUChart.SUChart04

/-!
# x.heatgauss, helper: the polynomials `u_{j,k}` of the heat recursion

`u_{j,k} = Σ_{d < D} poly(U_{j,k,d})` solves `(k+1) u_{j,k+1} = 𝓛 u_{j,k} - ½ Σ 𝔅(u_{i,a}, u_{j-i,k-a})` up to
constants (`PEq`), and `u_{j,0}` is the polynomial of the seed `Y_j` up to a constant. The degree invariant
(`DegInv`, `heatU_vanish`) is copied from the x.heatops proof (`Proofs/HeatOps/Deg.lean`, `deg_step`, `deg_clause`).
-/

public section

noncomputable section

open Finset MvPolynomial

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

section Deg

variable {N : ℕ}

/-- A kernel `U_{j,k,d}`, `j, d ≥ 1`, vanishes unless `DegInv j k d` (copied from x.heatops, `deg_clause`). -/
theorem heatU_vanish {Fi Co : Type} (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (hY : HeatSeedDeg Y) :
    ∀ j, 1 ≤ j → ∀ k d, 1 ≤ d → ¬ Lib.SUChart.DegInv j k d → heatU Γ Y j k d = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    intro hj k d hd hn
    rw [Lib.Gaussian.heatU_eq]
    exact Lib.SUChart.deg_step Γ Y hY j hj (fun i hi hi1 => IH i hi hi1) k d hd hn

end Deg

section Sums

theorem sum_cut {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (L : ℕ) (hf : ∀ m k, L ≤ m + k → f m k = 0)
    (T : ℕ → ℕ) (hT : ∀ m < L, L - m ≤ T m) (D : ℕ) (hD : L ≤ D) :
    ∑ m ∈ range D, ∑ k ∈ range (T m), f m k = ∑ m ∈ range L, ∑ k ∈ range (L - m), f m k := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hD) fun m _ hm => Finset.sum_eq_zero fun k _ =>
    hf m k (by simp only [mem_range, not_lt] at hm; omega)]
  refine Finset.sum_congr rfl fun m hm => ?_
  exact (Finset.sum_subset (Finset.range_subset_range.2 (hT m (mem_range.1 hm))) fun k _ hk =>
    hf m k (by simp only [mem_range, not_lt] at hk; omega)).symm

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bilP_sum_left (G : σ → σ → ℝ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (g : MvPolynomial σ ℝ) : Lib.Gaussian.bilP G (∑ i ∈ s, f i) g = ∑ i ∈ s, Lib.Gaussian.bilP G (f i) g := by
  simp only [Lib.Gaussian.bilP, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem bilP_sum_right (G : σ → σ → ℝ) {ι : Type*} (s : Finset ι) (f : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) : Lib.Gaussian.bilP G f (∑ i ∈ s, g i) = ∑ i ∈ s, Lib.Gaussian.bilP G f (g i) := by
  simp only [Lib.Gaussian.bilP, map_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem bil_tri (G : σ → σ → ℝ) (A B : ℕ → MvPolynomial σ ℝ) (hA : A 0 = 0) (hB : B 0 = 0) (L D : ℕ)
    (hLD : L + 1 ≤ D) (hv : ∀ p p', L ≤ p + p' → Lib.Gaussian.bilP G (A (p + 1)) (B (p' + 1)) = 0) :
    ∑ d ∈ range D, ∑ p : Fin (d + 1), Lib.Gaussian.bilP G (A (p + 1)) (B (d - p + 1)) =
      Lib.Gaussian.bilP G (∑ d ∈ range D, A d) (∑ d ∈ range D, B d) := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hR : Lib.Gaussian.bilP G (∑ d ∈ range (D' + 1), A d) (∑ d ∈ range (D' + 1), B d) =
      ∑ p ∈ range D', ∑ p' ∈ range D', Lib.Gaussian.bilP G (A (p + 1)) (B (p' + 1)) := by
    rw [Finset.sum_range_succ' A, Finset.sum_range_succ' B, hA, hB, add_zero, add_zero, bilP_sum_left]
    simp only [bilP_sum_right]
  have hL : ∀ d, ∑ p : Fin (d + 1), Lib.Gaussian.bilP G (A (p + 1)) (B (d - p + 1)) =
      ∑ p ∈ range (d + 1), Lib.Gaussian.bilP G (A (p + 1)) (B (d - p + 1)) := fun d =>
    Fin.sum_univ_eq_sum_range (fun p => Lib.Gaussian.bilP G (A (p + 1)) (B (d - p + 1))) (d + 1)
  rw [hR, Finset.sum_congr rfl fun d _ => hL d,
    Finset.sum_range_diag_flip (D' + 1) (fun p p' => Lib.Gaussian.bilP G (A (p + 1)) (B (p' + 1))),
    sum_cut _ L hv _ (fun m _ => by omega) _ (by omega)]
  exact (sum_cut (fun p p' => Lib.Gaussian.bilP G (A (p + 1)) (B (p' + 1))) L hv (fun _ => D') (fun m _ => by omega) D'
    (by omega)).symm

end Sums

end YMFlow.M2.Proofs.HeatGauss
