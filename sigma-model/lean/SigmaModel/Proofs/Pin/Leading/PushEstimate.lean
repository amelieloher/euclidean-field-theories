module

public import SigmaModel.Proofs.Pin.Leading.Frame
public import SigmaModel.Proofs.Pin.Leading.Decay

/-! PinTensorLeading, L4485–L4487 and L4514–L4515. The sitewise differential
preserves the leading coefficient's diameter and gains two noise factors. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftVelocity LiftFlatScore
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem columns_bound (e : Sph n) (p : D.CommonCoords) (M R : ℝ)
    (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → ∀ τ j,
      LiftFlatScore.JetAt 2 (fun t => chartColumn t τ j) (e,u,v) M)
    (hg : 0 ≤ spinNoise D.strength) (hsmall : spinNoise D.strength * n * R ≤ 1/2)
    (hp : ‖p‖ ≤ R) (x : LiftLabel ((liftAux L D.strength).Grp 0) n) (j : Fin n) :
    |columnFun D e x j p| ≤ M ∧ |columnConst e x.2 j| ≤ M ∧
      |columnFun D e x j p - columnConst e x.2 j| ≤ 2 * M * n * spinNoise D.strength * R := by
  obtain ⟨hf,hc,hl,hr⟩ := column_taylor D e x j M R hM hR
    (fun u v hu hv => hjet u v hu hv x.2 j) hg hsmall p hp
  have hval := hf.norm_le 0 (by decide)
  have hcval := hc.norm_le 0 (by decide)
  have hlval := hl.norm_le 0 (by decide)
  have hrval := hr.norm_le 0 (by decide)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hval hcval hlval hrval
  refine ⟨hval,hcval,?_⟩
  let g := spinNoise D.strength
  let l := D.evalCommon (columnLin D e x j) p
  have h₁ : M * n ^ 2 * g ^ 2 * R ^ 2 ≤ M * n * g * R := by
    have h : g * n * R ≤ 1 := hsmall.trans (by norm_num)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ M*n*g*R by positivity)
    nlinarith only [h']
  calc
    _ = |columnFun D e x j p - columnConst e x.2 j - g*l + g*l| := by ring_nf
    _ ≤ |columnFun D e x j p - columnConst e x.2 j - g*l| + |g*l| := abs_add_le _ _
    _ ≤ M*n*g*R + g*(M*n*R) := by
      rw [abs_mul, abs_of_nonneg hg]
      exact add_le_add (hrval.trans h₁) (mul_le_mul_of_nonneg_left hlval hg)
    _ = _ := by ring

/-- Entrywise bounds for the frozen tensor after the two local column maps. -/
theorem frozen_decay (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (T : Matrix D.InputCoord D.InputCoord ℝ) (a K M : ℝ)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hT : ∀ i j, |T i j| ≤ K * Real.exp (-a * D.pinDiameter S i.1 j.1))
    (hcol : ∀ τ j, |columnConst e τ j| ≤ M)
    (x y : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    |(frozenColumns D e * T * (frozenColumns D e)ᵀ) x y| ≤
      (n : ℝ)^2 * M^2 * K * Real.exp (-a * D.pinDiameter S x.1 y.1) := by
  rw [frozen_product]
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, |columnConst e x.2 j * T (x.1,j) (y.1,k) *
        columnConst e y.2 k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, M * (K * Real.exp (-a * D.pinDiameter S x.1 y.1)) * M :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hcol _ _) (hT _ _) (abs_nonneg _) hM)
          (hcol _ _) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

/-- Perturbing both bounded column maps and the central wedge retains one small
factor in the tensor error. -/
theorem push_error (e : Sph n) (p : D.CommonCoords)
    (T T₀ : Matrix D.InputCoord D.InputCoord ℝ) (M K Ecol Eten : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hEcol : 0 ≤ Ecol) (hEten : 0 ≤ Eten)
    (hT : ∀ i j, |T₀ i j| ≤ K) (hTd : ∀ i j, |T i j - T₀ i j| ≤ Eten)
    (hcol : ∀ x j, |columnFun D e x j p| ≤ M ∧ |columnConst e x.2 j| ≤ M ∧
      |columnFun D e x j p - columnConst e x.2 j| ≤ Ecol)
    (x y : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    |(columnMatrix D e p * T * (columnMatrix D e p)ᵀ) x y -
      (frozenColumns D e * T₀ * (frozenColumns D e)ᵀ) x y| ≤
      (n : ℝ)^2 * (M^2 * Eten + 2 * M * K * Ecol) := by
  rw [column_product, frozen_product, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, |columnFun D e x j p * T (x.1,j) (y.1,k) *
      columnFun D e y k p - columnConst e x.2 j * T₀ (x.1,j) (y.1,k) *
        columnConst e y.2 k| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, (M^2 * Eten + 2*M*K*Ecol) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      let a := columnFun D e x j p
      let b := columnFun D e y k p
      let a₀ := columnConst e x.2 j
      let b₀ := columnConst e y.2 k
      let t := T (x.1,j) (y.1,k)
      let t₀ := T₀ (x.1,j) (y.1,k)
      change |a*t*b - a₀*t₀*b₀| ≤ _
      rw [show a*t*b-a₀*t₀*b₀ = a*(t-t₀)*b + (a-a₀)*t₀*b + a₀*t₀*(b-b₀) by ring]
      have h₁ : |a*(t-t₀)*b| ≤ M*Eten*M := by
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcol x j).1 (hTd _ _) (abs_nonneg _) hM)
          (hcol y k).1 (abs_nonneg _) (by positivity)
      have h₂ : |(a-a₀)*t₀*b| ≤ Ecol*K*M := by
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcol x j).2.2 (hT _ _) (abs_nonneg _) hEcol)
          (hcol y k).1 (abs_nonneg _) (by positivity)
      have h₃ : |a₀*t₀*(b-b₀)| ≤ M*K*Ecol := by
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcol x j).2.1 (hT _ _) (abs_nonneg _) hM)
          (hcol y k).2.2 (abs_nonneg _) (by positivity)
      linarith [abs_add_le (a*(t-t₀)*b + (a-a₀)*t₀*b) (a₀*t₀*(b-b₀)),
        abs_add_le (a*(t-t₀)*b) ((a-a₀)*t₀*b)]
    _ = _ := by simp; ring

end

end SigmaModel.PinLeading
