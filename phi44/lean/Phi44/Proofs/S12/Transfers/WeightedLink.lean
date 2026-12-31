module

public import Phi44.Proofs.S12.Transfers.WeightedKernel
public import Phi44.Proofs.S12.Transfers.WeightGeometry
import Phi44.Proofs.S12.Transfers.NativeUnweighted

/-!
# Weighted links on the observation chain

The spin link commutes with the weight. On every other link the
conjugation error is bounded by the current scale divided by the
terminal scale, as in paper lines 4076–4078.
-/

open Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

/-- A row of the weight at extended level e. -/
@[expose] public def rowWeight (Ch : ObservationChain)
    (w : TorusSite (Ch.side 0) → ℝ) (e : ℕ) (u : TorusSite (Ch.extSide e)) : ℝ :=
  w (levelEmbed (Ch.extEllNat e) u)

/-- The weighted link, written with the same orientation as the original link. -/
@[expose] public noncomputable def weightedLink (Ch : ObservationChain)
    (w : TorusSite (Ch.side 0) → ℝ) (J : Ch.LinkFamily) : Ch.LinkFamily :=
  fun i z x => Matrix.of fun u y =>
    (rowWeight Ch w (i + 1) y / rowWeight Ch w i u) * J i z x u y

private theorem scale_mono (Ch : ObservationChain) {e m : ℕ} (h : e ≤ m) :
    Ch.extEll e ≤ Ch.extEll m := by
  have hb : (1 : ℝ) ≤ Ch.b := by exact_mod_cast Ch.b_pos
  cases m with
  | zero => obtain rfl : e = 0 := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ m =>
    cases e with
    | zero => exact one_le_pow₀ hb
    | succ i => exact pow_le_pow_right₀ hb (Nat.le_of_succ_le_succ h)

private theorem transpose_mulVec_cast {N N' K : ℕ} [NeZero N] [NeZero N']
    (h : N = N') (A : Matrix (TorusSite N) (TorusSite K) ℝ) (f : TorusSite N → ℂ) :
    act ((Matrix.of fun u y => A (castSite h.symm u) y :
      Matrix (TorusSite N') (TorusSite K) ℝ)ᵀ) (fun u => f (castSite h.symm u)) = act Aᵀ f := by
  subst N'
  rfl

private theorem vectorSq_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N') (f : TorusSite N → ℂ) :
    vectorSq (fun u => f (castSite h.symm u)) = vectorSq f := by
  subst N'
  rfl

/-- Diagonal spin links commute with every weight on the original torus. -/
public theorem weightedLink_spin (Ch : ObservationChain) (J : Ch.LinkFamily)
    (w : TorusSite (Ch.side 0) → ℝ) (hw : ∀ u, 0 < w u)
    (hdiag : ∀ z x u v, u ≠ v → J 0 z x u v = 0) :
    weightedLink Ch w J 0 = J 0 := by
  funext z x u v
  change (rowWeight Ch w 1 v / rowWeight Ch w 0 u) * J 0 z x u v = J 0 z x u v
  by_cases h : u = v
  · subst v
    have hh : rowWeight Ch w 1 u = rowWeight Ch w 0 u := rfl
    have hpos : 0 < rowWeight Ch w 0 u := hw _
    rw [hh, div_self hpos.ne', one_mul]
  · rw [hdiag z x u v h, mul_zero]

/-- At every field on an observed link, the squared conjugation error
is bounded by the squared scale ratio. -/
public theorem weightedLink_sq (Ch : ObservationChain) (J : Ch.LinkFamily) (hSchur : SchurTest.Stmt)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (m j : ℕ) (hj : j < Ch.M) (hjm : j + 1 ≤ m)
    (z : TorusField (Ch.extSide (j + 2))) (x : TorusField (Ch.extSide (j + 1)))
    (hJ : ∀ u v, |J (j + 1) z x u v| ≤ C * Real.exp
      (-r * torusDist (castSite (Ch.side_step j hj) u) (scaleSite Ch.b v)))
    (w : TorusSite (Ch.side 0) → ℝ) (hw : ∀ u, 0 < w u)
    (hLog : ∀ u v, |Real.log (w u) - Real.log (w v)| ≤ (r / 4) * torusDist u v / Ch.extEll m)
    (f : TorusSite (Ch.extSide (j + 1)) → ℂ) :
    vectorSq (act (weightedLink Ch w J (j + 1) z x - J (j + 1) z x)ᵀ f) ≤
      ENNReal.ofReal ((2 * C * coerciveExpMass (r / 4)) ^ 2 *
        (Ch.extEll (j + 1) / Ch.extEll m) ^ 2) * vectorSq f := by
  let s := Ch.extEll (j + 1) / Ch.extEll m
  have hs : 0 ≤ s := (div_pos (extEll_pos Ch _) (extEll_pos Ch _)).le
  have hs' : s ≤ 1 := (div_le_one (extEll_pos Ch _)).mpr (scale_mono Ch hjm)
  let h := Ch.side_step j hj
  change TorusSite (Ch.side j) → ℂ at f
  let E : Matrix (TorusSite (Ch.side j)) (TorusSite (Ch.side (j + 1))) ℝ :=
    weightedLink Ch w J (j + 1) z x - J (j + 1) z x
  let B : Matrix (TorusSite (Ch.b * Ch.side (j + 1))) (TorusSite (Ch.side (j + 1))) ℝ :=
    Matrix.of fun u v => E (castSite h.symm u) v
  have hB (u : TorusSite (Ch.b * Ch.side (j + 1))) (v : TorusSite (Ch.side (j + 1))) :
      |B u v| ≤ ((2 * C) * s) * Real.exp (-(r / 4) * torusDist u (scaleSite Ch.b v)) := by
    let u' := castSite h.symm u
    let t := Real.log (rowWeight Ch w (j + 2) v) - Real.log (rowWeight Ch w (j + 1) u')
    have hu : castSite h u' = u := by
      have hh {a b : ℕ} (e : a = b) (x : TorusSite b) :
          castSite e (castSite e.symm x) = x := by subst b; rfl
      exact hh h u
    have ht : |t| ≤ (r / 2) * s * torusDist u (scaleSite Ch.b v) := by
      have hGeo := adjacent_weight_distance Ch j hj u' v
      rw [hu] at hGeo
      rw [torusDist_comm] at hGeo
      refine (hLog _ _).trans ?_
      calc
        _ ≤ (r / 4) * (2 * Ch.extEll (j + 1) * torusDist u (scaleSite Ch.b v)) / Ch.extEll m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGeo (by positivity)) (extEll_pos Ch _).le
        _ = _ := by dsimp only [s]; ring
    have hj' := hJ u' v
    rw [hu] at hj'
    have hEntry : B u v = Real.exp t * J (j + 1) z x u' v - J (j + 1) z x u' v := by
      change rowWeight Ch w (j + 2) v / rowWeight Ch w (j + 1) u' * J (j + 1) z x u' v -
        J (j + 1) z x u' v = _
      have hv : 0 < rowWeight Ch w (j + 2) v := hw _
      have hpu : 0 < rowWeight Ch w (j + 1) u' := hw _
      rw [show t = _ from rfl, Real.exp_sub, Real.exp_log hv, Real.exp_log hpu]
    rw [hEntry]
    exact weight_kernel_difference hr hC hs hs' (coercive_dist_nonneg _ _) ht hj'
  have ht := exponential_kernel_complex_sq hSchur (scaleSite Ch.b)
    scaleSite_injective (show 0 < r / 4 by positivity) (show 0 ≤ (2 * C) * s by positivity)
    B hB (fun u => f (castSite h.symm u))
  rw [show act Bᵀ (fun u => f (castSite h.symm u)) = act Eᵀ f from transpose_mulVec_cast h E f,
    vectorSq_cast h f] at ht
  rw [show (2 * C * s * coerciveExpMass (r / 4)) ^ 2 =
    (2 * C * coerciveExpMass (r / 4)) ^ 2 * s ^ 2 by ring] at ht
  exact ht

end Phi44.Proofs.Transfers
