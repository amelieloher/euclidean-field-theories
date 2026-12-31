module

public import Phi44.Proofs.S7.Capacity.GridEvaluation
public import Phi44.Proofs.S7.Capacity.GridPhase
public import Phi44.Proofs.S7.Capacity.SymbolDecay
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sampled symbol is the extension matrix

Paper lines 1058–1062. Identify the convolution eigenvalue on each fine
wave, solve the aliases of a coarse wave, then invert the finite transform.
-/

open Matrix Complex Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The extension matrix used in paper line 1047. -/
@[expose] public noncomputable def capacityExtensionMatrix {b N : ℕ} [NeZero b] [NeZero N]
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) :
    Matrix (TorusSite (b * N)) (TorusSite N) ℝ :=
  (S + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ * (blockAvg b N)ᵀ

/-- The periodic reference symbol is the Fourier transform of the reference precision row. -/
public theorem capacity_precision_row (hAlias : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb₃ : 3 ≤ b) (hb : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hA : (refCov b m N ν t).PosDef) (j : TorusSite N) :
    ∑ y, (((refCov b m N ν t)⁻¹ 0 y : ℝ) : ℂ) * ∏ i, ZMod.stdAddChar (j i * y i) =
      periodicRefPrecision (b ^ m) (tau b m) ν t (fun i => (torusMomentum j i : ℂ)) := by
  let A := refCov b m N ν t
  let w (x : TorusSite N) := exp (wavePhase j x * I)
  let eval : ℝ := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have hw : w 0 = 1 := by simp [w, wavePhase]
  have hA' : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have he : A.map ofRealHom *ᵥ w = (eval : ℂ) • w := funext (hAlias b hb₃ hb N hN m ν hν t ht j)
  have he' := congrArg (fun u => A⁻¹.map ofRealHom *ᵥ u) he
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := ofRealHom), Matrix.nonsing_inv_mul _ hA',
    Matrix.map_one ofRealHom (map_zero ofRealHom) (map_one ofRealHom),
    Matrix.one_mulVec, Matrix.mulVec_smul] at he'
  have he0 := congrFun he' 0
  rw [hw, Pi.smul_apply, smul_eq_mul] at he0
  have heval : (eval : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he0
    exact one_ne_zero he0
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  rw [periodicRefPrecision_ofReal hb.pow _ _ _ hν' ht]
  change _ = ((eval⁻¹ : ℝ) : ℂ)
  have hir : (eval : ℂ)⁻¹ = (A⁻¹.map ofRealHom *ᵥ w) 0 := by
    calc
      _ = (eval : ℂ)⁻¹ * 1 := (mul_one _).symm
      _ = _ := by rw [he0, ← mul_assoc, inv_mul_cancel₀ heval, one_mul]
  rw [ofReal_inv, hir]
  simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe, w, capacity_wave_char]


private theorem capacity_scaled_alias_eigen (hAlias : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb₃ : 3 ≤ b) (hb : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hA : (refCov b m (b * N) ν t).PosDef)
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (hS : IsConvolution S)
    (j : TorusSite N) (k : Fin 4 → Fin b) :
    let F := S - (refCov b m (b * N) ν t)⁻¹
    let q : Fin 4 → ℂ := fun i => (torusMomentum j i : ℂ)
    S.map ofRealHom *ᵥ capacityAliasWave j k =
      (capacityScaledAlias b (b ^ m) (tau b m) ν t F q (capacityUnsignedAlias k) / (b : ℂ) ^ 2) •
        capacityAliasWave j k := by
  intro F q
  rw [capacity_alias_convolution hS, capacityScaledAlias, capacity_alias_momentum_grid]
  have hb₀ : (b : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  rw [mul_div_cancel_left₀ _ hb₀, capacityPerturbationSymbol_grid]
  rw [← capacity_precision_row hAlias hb₃ hb (hN.mul_left _) m hν ht hA, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [capacity_alias_wave_standard, capacity_wave_char, ← add_mul]
  simp only [F, Matrix.sub_apply, ofReal_sub]
  ring

private theorem capacity_eval_row_fourier {b N : ℕ} [NeZero b] [NeZero N]
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (H : (Fin 4 → ℂ) → ℂ) (z : TorusSite (b * N)) (x : TorusSite N)
    (hJ : ∀ j : TorusSite N,
      (b : ℂ) * (J.map ofRealHom *ᵥ fun o => exp (wavePhase j o * I)) z =
        exp (wavePhase j x * I) * H (fun i => (torusMomentum j i : ℂ))) (y : TorusSite N) :
    (b : ℂ) * (J z y : ℂ) = capacitySymbolKernel H x y := by
  let f (o : TorusSite N) := (J z o : ℂ)
  have horth (o : TorusSite N) :
      ∑ j : TorusSite N, exp (wavePhase j o * I) * exp (-(wavePhase j y * I)) =
        if o = y then (N : ℂ) ^ 4 else 0 := by
    have hw (j o : TorusSite N) : wavePhase j o = wavePhase o j := by
      unfold wavePhase
      apply congrArg (fun a : ℝ => 2 * Real.pi * a / N)
      exact sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
    calc
      _ = ∑ j : TorusSite N, exp (wavePhase o j * I) * exp (-(wavePhase y j * I)) :=
        sum_congr rfl fun j _ => by rw [hw j o, hw j y]
      _ = _ := (torusFourier N).1 o y
  have he :
      ∑ j : TorusSite N, (∑ o, f o * exp (wavePhase j o * I)) * exp (-(wavePhase j y * I)) =
        ∑ o, f o * ∑ j : TorusSite N, exp (wavePhase j o * I) * exp (-(wavePhase j y * I)) := by
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have hrow :
      f y = ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
        (∑ o, f o * exp (wavePhase j o * I)) * exp (-(wavePhase j y * I)) := by
    rw [he]
    simp only [horth, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hN : (N : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
    rw [mul_left_comm, inv_mul_cancel₀ hN, mul_one]
  change (b : ℂ) * f y = _
  rw [hrow, capacitySymbolKernel, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (H _) (exp (wavePhase j x * I)), ← hJ j]
  rfl

/-- The sampled offset multiplier equals the corresponding row of the
extension, multiplied by the block side. -/
public theorem capacity_extension_grid_kernel_of (hAlias : GaussianReference.alias.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hTT : BlockAverage.adjointPlaneWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb₃ : 3 ≤ b) (hb : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hRef : (refCov b m (b * N) ν t).PosDef)
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (hS : IsConvolution S)
    (hInv : IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det) :
    let F := S - (refCov b m (b * N) ν t)⁻¹
    (∀ x : Fin 4 → ℝ, (∀ j, |x j| ≤ Real.pi) →
      (∀ k ∈ (centredBlock b).erase 0,
        capacityScaledAlias b (b ^ m) (tau b m) ν t F (fun j => (x j : ℂ)) k ≠ 0) ∧
      capacityExtensionDenominator ((centredBlock b).erase 0) 0
        (complexAliasWeight b (fun j => (x j : ℂ)))
        (capacityScaledAlias b (b ^ m) (tau b m) ν t F (fun j => (x j : ℂ))) ≠ 0) →
    ∀ x y : TorusSite N, ∀ v : Site,
      (b : ℂ) * (capacityExtensionMatrix S (capacityOffsetSite b x v) y : ℂ) =
        capacitySymbolKernel (capacityExtensionSymbol b (b ^ m) (tau b m) ν t F (capacityFineWave v)) x y := by
  intro F hden x y v
  apply capacity_eval_row_fourier
  intro j
  let q : Fin 4 → ℂ := fun i => (torusMomentum j i : ℂ)
  let L := fun k : Fin 4 → Fin b => capacityScaledAlias b (b ^ m) (tau b m) ν t F q (capacityUnsignedAlias k)
  let f := fun k : Fin 4 → Fin b => complexAliasWeight b q (capacityUnsignedAlias k)
  let u := fun k : Fin 4 → Fin b => capacityFineWave v (complexAliasMomentum b q (capacityUnsignedAlias k))
  obtain ⟨n, x₀, hx₀, hn⟩ := capacity_center_momentum q
  have he : capacityMomentumShift q n = fun i => (x₀ i : ℂ) := by
    funext j
    have hh := hn j
    simp only [q, ofReal_im, abs_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp hh)
  obtain ⟨k₀, hL, hD⟩ := capacity_grid_anchor hb (tau b m) ν t F q n
    (by rw [he]; exact (hden x₀ hx₀).1) (by rw [he]; exact (hden x₀ hx₀).2)
  rw [capacityExtensionSymbol_eq_unsigned (tau b m) ν t F (capacityFineWave v) (capacityFineWave_translate v)]
  exact capacity_alias_grid_eval_of hT hTT hb j k₀ S L f u
    (capacity_scaled_alias_eigen hAlias hb₃ hb hN m hν ht hRef S hS j) hL hInv
    (capacity_alias_factor_grid hb j) hD (capacityOffsetSite b x v) _ (fun k => capacity_alias_wave_offset j x k v)

end Phi44.Proofs
