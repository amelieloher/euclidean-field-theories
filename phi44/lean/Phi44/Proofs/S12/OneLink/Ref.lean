module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Proofs.S12.OneLink.Kernel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# The Gaussian link `J = Γ T*` (Lemma 12.1, paper lines 3875, 3903–3907)

`oneLink_refJ_eq`: `(C_m⁻¹ + T*T) J_m = T*` (`Γ_m = (C_m⁻¹ + T*T)⁻¹`, `C_m` positive definite).
`oneLink_refJ_decay`: the decay `|J_m(x, y)| ≤ C b⁻¹ e^{-c|x - by|/b}`: it is (e.profile) with `m - i = 1`, after the composition
`J_m = J_{m,m+1}` of the chain of mass `b²t` at level `m + 1` (`ReferenceChain.compose.Stmt`), which moves the sites by `siteCast`.
-/

open scoped Matrix

namespace Phi44.Proofs

/-- A cast of the side does not change the distance. -/
theorem oneLink_dist_cast {P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) (x y : TorusSite P) :
    torusDist (siteCast h x) (siteCast h y) = torusDist x y := by
  subst h
  rfl

/-- A cast of the side moves the coarse site `s y` to `s' y` if `s = s'`. -/
theorem oneLink_cast_scale {s s' N : ℕ} (hs : s = s') (h : s * N = s' * N) (y : TorusSite N) :
    siteCast h (scaleSite s y) = scaleSite s' y := by
  subst hs
  rfl

/-- `(C_m⁻¹ + T*T) J_m = T*`. -/
public theorem oneLink_refJ_eq {b N' : ℕ} [NeZero b] [NeZero N'] (m : ℕ) (ν t : ℝ)
    (hpd : (refCov b m (b * N') ν t).PosDef) (u : TorusSite (b * N')) (y : TorusSite N') :
    ∑ z, ((refCov b m (b * N') ν t)⁻¹ u z + ((blockAvg b N')ᵀ * blockAvg b N') u z) * refJ b m N' ν t z y =
      (blockAvg b N')ᵀ u y := by
  set T := blockAvg b N' with hT
  have hTT : (Tᵀ * T).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self T
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hA : ((refCov b m (b * N') ν t)⁻¹ + Tᵀ * T).PosDef := hpd.inv.add_posSemidef hTT
  have hU := hA.isUnit
  have h1 : ((refCov b m (b * N') ν t)⁻¹ + Tᵀ * T) * ((refCov b m (b * N') ν t)⁻¹ + Tᵀ * T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU)
  have h2 : ((refCov b m (b * N') ν t)⁻¹ + Tᵀ * T) * refJ b m N' ν t = Tᵀ := by
    unfold refJ refGamma
    rw [← hT, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have := congrFun (congrFun h2 u) y
  simpa [Matrix.mul_apply, Matrix.add_apply] using this

/-- **The decay of the Gaussian link**: `(e.profile)` with `m - i = 1`. -/
public theorem oneLink_refJ_decay (h6 : Phi44.GaussianReference.Stmt) (hcomp : Phi44.ReferenceChain.compose.Stmt) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' →
      ∀ (m : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 < t → (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (x : TorusSite (b * N')) (y : TorusSite N'),
        |refJ b m N' ν t x y| ≤ C / b * Real.exp (-(c / b) * torusDist x (scaleSite b y)) := by
  obtain ⟨c, hc, C, hC, h⟩ := h6
  refine ⟨c, hc, C, hC, fun b _ hb3 hodd N' _ hN' m ν t hν ht ht1 x y => ?_⟩
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb0 : (0 : ℝ) < (b : ℝ) ^ 2 * t := by positivity
  obtain ⟨-, -, -, -, -, -, hprof, -⟩ := (h b hb3 hodd).1 N' hN' (m + 1) ν hν ((b : ℝ) ^ 2 * t) ⟨hb0, ht1⟩
  have hcast : b * N' = b ^ (m + 1 - m) * N' := by simp
  have hp := hprof m (Nat.le_succ m) (siteCast hcast x) y
  have e1 : m + 1 - m = 1 := by omega
  have hbm : (b : ℝ) ^ (m + 1 - m) = b := by rw [e1, pow_one]
  rw [hbm] at hp
  have hd : torusDist (siteCast hcast x) (scaleSite (b ^ (m + 1 - m)) y) = torusDist x (scaleSite b y) := by
    have := oneLink_cast_scale (N := N') (s := b) (s' := b ^ (m + 1 - m)) (by rw [e1, pow_one]) hcast y
    rw [← this, oneLink_dist_cast]
  have hcm := (hcomp b hodd N' ν t (by linarith [hν.1]) ht).2.2 m x y
  rw [hd] at hp
  have hle : |condMean b m (m + 1) N' ν ((b : ℝ) ^ 2 * t) (siteCast hcast x) y| ≤
      C * ((b : ℝ))⁻¹ * Real.exp (-c * torusDist x (scaleSite b y) / b) :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))).trans hp
  rw [hcm]
  refine hle.trans (le_of_eq ?_)
  rw [show -c * torusDist x (scaleSite b y) / b = -(c / b) * torusDist x (scaleSite b y) by ring]
  ring

end Phi44.Proofs
