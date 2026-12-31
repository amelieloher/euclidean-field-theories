module

public import SigmaModel.Proofs.Obs.Isometry.Fourier
public import SigmaModel.Proofs.Obs.Isometry.Algebra
public import SigmaModel.Statements.Count.Families
public import SigmaModel.Proofs.Obs.EdgeLift.Symmetry
import Mathlib.Tactic.Ring

/-!
# Convolution and Fourier symbols on edges (Isometry, L988–L1006)
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift ObsFold Complex
open scoped Matrix

noncomputable section

def coefMul (β γ : EdgeCoef) : EdgeCoef :=
  fun z i j => cellProduct (fun i k z => β z i k) (fun k j z => γ z k j) i j z

theorem edgeKer_mul (β γ : EdgeCoef) :
    edgeKer (coefMul β γ) = kerMul (edgeKer β) (edgeKer γ) := by
  funext e f
  let E : Fin 2 × Lattice ≃ EdgeOf Lattice :=
    (Equiv.prodComm _ _).trans ((Equiv.addLeft e.1).prodCongr (Equiv.refl _))
  unfold edgeKer coefMul cellProduct kerMul
  rw [← E.tsum_eq]
  apply tsum_congr
  rintro ⟨i, z⟩
  change β z e.2 i * γ (f.1 - e.1 - z) i f.2 =
    β (e.1 + z - e.1) e.2 i * γ (f.1 - (e.1 + z)) i f.2
  rw [show e.1 + z - e.1 = z by abel,
    show f.1 - e.1 - z = f.1 - (e.1 + z) by abel]

theorem edgeKer_injective : Function.Injective edgeKer := by
  intro β γ h
  funext z i j
  simpa only [edgeKer, sub_zero] using congrFun (congrFun h (0, i)) (z, j)

theorem edgeKer_scalar (t : ℝ) :
    edgeKer (edgeScalar t) = t • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) := by
  classical
  funext e f
  have he : f.1 - e.1 = 0 ∧ e.2 = f.2 ↔ e = f := by
    rw [Prod.ext_iff, sub_eq_zero, eq_comm (a := f.1)]
  simp only [edgeKer, edgeScalar, he, kerOne, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem kernel_bound {β : EdgeCoef} {a B : ℝ} (h : β.DistLe 0 a B) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) a (edgeKer β) B B := by
  have hh := edgeKer_kernelLe h
  simp only [edgeKer, Pi.zero_apply, sub_zero] at hh ⊢
  exact hh

theorem kernel_abs {β : EdgeCoef} {a B : ℝ} (ha : 0 ≤ a) (h : β.DistLe 0 a B) :
    AbsBound (edgeKer β) :=
  AbsBound.of_weighted ha (fun _ _ => Real.sqrt_nonneg _) (kernel_bound h)

/-- Row estimates for a translation invariant edge kernel control its coefficient budget. -/
theorem coef_bound_of_kernel {β γ : EdgeCoef} {a B C : ℝ}
    (h : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) a
      (fun e f => edgeKer β e f - edgeKer γ e f) B C) :
    β.DistLe γ a (2 * B) := by
  classical
  intro S
  have hb (i : Fin 2) : ∑ z ∈ S, ∑ j : Fin 2,
      Real.exp (a * euclNorm z) * |β z i j - γ z i j| ≤ B := by
    have hh := h.1 (0, i)
    have hs := hh.1.sum_le_tsum (S ×ˢ (Finset.univ : Finset (Fin 2))) (fun _ _ => by positivity)
    rw [Finset.sum_product] at hs
    simp only [edgeKer, zero_sub, ObsEdgeLift.euclNorm_neg, sub_zero, Real.norm_eq_abs] at hs
    exact hs.trans (by simpa only [edgeKer, zero_sub, ObsEdgeLift.euclNorm_neg,
      sub_zero, Real.norm_eq_abs] using hh.2)
  simp only [Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]
  have h₀ := hb 0
  have h₁ := hb 1
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib] at h₀ h₁
  linarith

theorem coefMul_bound {β γ : EdgeCoef} {a B C : ℝ} (ha : 0 ≤ a)
    (hB : β.DistLe 0 a B) (hC : γ.DistLe 0 a C) :
    (coefMul β γ).DistLe 0 a (2 * B * C) := by
  have hb : 0 ≤ B := by simpa using hB ∅
  have hc : 0 ≤ C := by simpa using hC ∅
  have htri (e f k : EdgeOf Lattice) :
      euclNorm (e.1 - k.1) ≤ euclNorm (e.1 - f.1) + euclNorm (f.1 - k.1) := by
    rw [show e.1 - k.1 = (e.1 - f.1) + (f.1 - k.1) by abel]
    exact euclNorm_triangle _ _
  have h := (KernelProduct.proof (EdgeOf Lattice) (EdgeOf Lattice) (EdgeOf Lattice)
    ℝ _ _ _ a (edgeKer β) (edgeKer γ) B B C C ha hb hb hc hc
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) htri
    (kernel_bound hB) (kernel_bound hC)).2
  change KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) a
    (kerMul (edgeKer β) (edgeKer γ)) (B * C) (B * C) at h
  rw [← edgeKer_mul] at h
  have he : (fun e f => edgeKer (coefMul β γ) e f - edgeKer 0 e f) =
      edgeKer (coefMul β γ) := by
    funext e f; simp [edgeKer]
  rw [← he] at h
  simpa only [mul_assoc] using coef_bound_of_kernel h

theorem edgeSymbol_mul {β γ : EdgeCoef} {a B C : ℝ} (ha : 0 < a)
    (hB : β.DistLe 0 a B) (hC : γ.DistLe 0 a C)
    (p : Momentum) (hp : p ∈ momentumStrip (a / 2)) :
    edgeSymbol (coefMul β γ) p = edgeSymbol β p * edgeSymbol γ p := by
  ext i j
  have h (i j : Fin 2) := (waveSymbol_weighted ha (entry_dist hB i j)).2.1 p hp
  have h' (i j : Fin 2) := (waveSymbol_weighted ha (entry_dist hC i j)).2.1 p hp
  have hm := CellProductSymbol.proof (Fin 2) (Fin 2) (Fin 2)
    (fun i j z => (β z i j : ℂ)) (fun i j z => (γ z i j : ℂ)) p h h' i j
  simp only [edgeSymbol, Matrix.of_apply, Matrix.mul_apply, waveSymbol]
  simpa only [coefMul, cellProduct, Complex.ofReal_tsum, Complex.ofReal_mul] using hm

theorem edgeSymbol_scalar (t : ℝ) (p : Momentum) :
    edgeSymbol (edgeScalar t) p = (t : ℂ) • (1 : EdgeMatrix) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp only [edgeSymbol, Matrix.of_apply, edgeScalar, and_true, waveSymbol,
      Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
    rw [tsum_eq_single 0]
    · simp
    · intro z hz; simp [hz]
  · simp [edgeSymbol, edgeScalar, waveSymbol, h]

/-- Reality of the symbol of a real kernel. -/
theorem edgeSymbol_reality (β : EdgeCoef) (p : Fin 2 → ℝ) (i j : Fin 2) :
    edgeSymbol β (realMomentum (-p)) i j = star (edgeSymbol β (realMomentum p) i j) := by
  simp only [edgeSymbol, Matrix.of_apply, waveSymbol]
  rw [show realMomentum (-p) = -realMomentum p by funext i; simp [realMomentum]]
  change _ = (starRingEnd ℂ) _
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro z
  simp only [map_mul, Complex.conj_ofReal, wave_neg, ← wave_real_star]
  rfl

theorem edgeSymbol_adjoint (β : EdgeCoef) (p : Fin 2 → ℝ) :
    edgeSymbol (adjoint β) (realMomentum p) = (edgeSymbol β (realMomentum p))ᴴ := by
  ext i j
  simp only [edgeSymbol, Matrix.of_apply, Matrix.conjTranspose_apply, waveSymbol, adjoint]
  rw [← (Equiv.neg Lattice).tsum_eq]
  change (∑' z, (β (-(-z)) j i : ℂ) * latticeWave (realMomentum p) (-z)) =
    (starRingEnd ℂ) _
  rw [Complex.conj_tsum]
  simp only [neg_neg, map_mul, Complex.conj_ofReal, ← wave_real_star]
  rfl

theorem edgeSymbol_hermitian {β : EdgeCoef}
    (h : ∀ z i j, β (-z) j i = β z i j) (p : Fin 2 → ℝ) :
    (edgeSymbol β (realMomentum p)).IsHermitian := by
  have he : adjoint β = β := funext fun z => funext fun i => funext fun j => h z i j
  rw [Matrix.IsHermitian, ← edgeSymbol_adjoint, he]

end

end SigmaModel.ObsIsometry
