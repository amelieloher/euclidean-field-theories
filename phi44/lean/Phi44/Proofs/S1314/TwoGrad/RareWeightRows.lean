module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.RowSupport
import Phi44.Proofs.S1314.TwoGrad.WeightedRows
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.BlockContraction

/-!
# Weighted rows in the rare-event estimate

The Gram bound controls the squared row norm. The graph distance
support estimate controls its inverse weight as in line 5264.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs.TwoGrad

/-- A row of a matrix with Gram bounded by the identity has
squared norm at most one. -/
public theorem row_sq_le_of_gram {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (B : Matrix Y X ℝ) (hB : B * Bᵀ ≤ 1) (y : Y) :
    ∑ x, B y x ^ 2 ≤ 1 := by
  have hp := Matrix.le_iff.mp hB
  have hh := hp.diag_nonneg (i := y)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at hh
  exact sub_nonneg.mp hh

/-- The exponential weight on a row is uniformly bounded
below when expressed in block-width units. -/
public theorem block_weight_lower {L : ℕ} [NeZero L] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (x y : TorusSite L) (hd : (torusDist1 x y : ℝ) ≤ 3 * s) :
    Real.exp (-(3 * c / 2)) ≤ Real.exp (-(c / 2) * (torusDist1 x y : ℝ) / s) := by
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ hs]
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ c / 2 by positivity)
  linarith only [hh]

private theorem cast_ae_level (C : ObservationChain) {e n : ℕ} (h : e = n)
    (P : TorusField (C.extSide e) → Prop) (hP : ∀ᵐ x ∂C.extLaw e, P x) :
    ∀ᵐ x ∂C.extLaw n, P (castField (congrArg C.extSide h.symm) x) := by
  subst n
  exact hP

/-- An upper bound for the weighted square can be inserted into
the posterior row estimate before averaging. -/
public theorem backward_row_posterior_majorant (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e d : ℕ) (hd : e + d ≤ M + 1)
    {X : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (u : TorusField (C.extSide e) → X → ℂ) (B w : X → ℝ)
      (F : TorusField (C.extSide e) → ℝ≥0∞),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw e)) →
      ∀ m : ℝ, 0 < m → (∑ x, B x ^ 2 ≤ 1) → (∀ x, B x ≠ 0 → m ≤ w x) →
      (∀ φ, ∑ x, ‖(w x : ℂ) * u φ x‖ₑ ^ 2 ≤ F φ) →
      ∀ᵐ ψ ∂C.extLaw (e + d),
        ‖C.condExpUp e d hd (fun φ => ∑ x, (B x : ℂ) * u φ x) ψ‖ₑ ^ 2 ≤
          ENNReal.ofReal (m⁻¹ ^ 2) * ∫⁻ φ, F φ ∂C.stepLawUp e d hd ψ := by
  intro C u B w F hu m hm hB hw h
  let V (φ : TorusField (C.extSide e)) := ∑ x, (B x : ℂ) * u φ x
  have hV : MemLp V 2 (C.extLaw e) := memLp_finsetSum _ fun x _ => (hu x).const_mul _
  have hU := ae_all_iff.mpr (fun x =>
    (condExpUp_ae_posterior hD hCons b Q M mass g hg e d hd _ (hu x)).mono
      fun _ hh => hh.1.aestronglyMeasurable.aemeasurable)
  have hP := (backwardLaw_marginal hD hCons b Q M mass g hg e d hd).2.1
  filter_upwards [hU, condExpUp_ae_posterior hD hCons b Q M mass g hg e d hd V hV]
    with ψ hu hV'
  have := hP ψ
  let K := C.stepLawUp e d hd ψ
  have hh := conditional_weighted_row_sq_le K B w u hm hB hw hu
  have hEq : C.condExpUp e d hd V ψ = ∫ φ, V φ ∂K := hV'.2
  change ‖C.condExpUp e d hd V ψ‖ₑ ^ 2 ≤ _
  rw [hEq]
  exact hh.trans (mul_le_mul' le_rfl (lintegral_mono h))

private theorem weighted_graph_majorant {L : ℕ} [NeZero L] {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) (x p : TorusSite L) (z : ℂ) :
    ‖(Real.exp (-(c/2) * (torusDist1 x p : ℝ) / s) : ℂ) * z‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (-(c * torusDist x p / s))) * ‖z‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
  have hweight := block_weight_le_euclidean p x hc hs
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
    simpa only [show (2 * (c/2)) = c by ring] using hweight)) le_rfl

/-- The weighted conditional moment controls the spin-row term
of (5184) at any block center. -/
public theorem spin_row_rare_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    1 < C.side j →
    ∀ (GF : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      (∀ x, MemLp (fun φ => GF φ x) 2 (C.extLaw 0)) →
    ∀ (c : ℝ), 0 ≤ c → ∀ y : TorusSite (C.side j),
      let s := (b : ℝ)^j
      let p := levelEmbed (N := C.side 0) (b ^ j) y
      let F (φ : TorusField (C.side 0)) :=
        ∑ x, ENNReal.ofReal (Real.exp (-(c * torusDist x p / s))) * ‖GF φ x‖ₑ ^ 2
      ∀ᵐ ψ ∂C.extLaw (j + 1),
        ‖C.spinsTo j hj (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * GF φ x) ψ‖ₑ ^ 2 ≤
          ENNReal.ofReal ((Real.exp (-(3 * c / 2)))⁻¹ ^ 2) *
            ∫⁻ φ, F φ ∂C.spinsLawGiven j hj ψ := by
  intro C hN GF hGF c hc y s p F
  let B := C.spinBlockSum j hj y
  let w (x : TorusSite (C.side 0)) := Real.exp (-(c/2) * (torusDist1 x p : ℝ) / s)
  let m := Real.exp (-(3 * c/2))
  have hs : 0 < s := pow_pos (by exact_mod_cast NeZero.pos b) _
  have hm : 0 < m := Real.exp_pos _
  have hB := row_sq_le_of_gram (C.spinBlockSum j hj) (spinBlockSum_gram_le C hb j hj hN) y
  have hBw (x : TorusSite (C.side 0)) (hx : B x ≠ 0) : m ≤ w x :=
    block_weight_lower hc hs x p (spinBlockSum_support C hb j hj y x hx)
  let h0 : 0 + (j + 1) ≤ M + 1 := by omega
  have hh (φ : TorusField (C.side 0)) : (∑ x, ‖(w x : ℂ) * GF φ x‖ₑ ^ 2) ≤ F φ :=
    Finset.sum_le_sum fun x _ => weighted_graph_majorant hc hs x p (GF φ x)
  let P (ψ : TorusField (C.extSide (0 + (j + 1)))) : Prop :=
    ‖C.condExpUp 0 (j + 1) h0 (fun φ => ∑ x, (B x : ℂ) * GF φ x) ψ‖ₑ ^ 2 ≤
      ENNReal.ofReal (m⁻¹ ^ 2) * ∫⁻ φ, F φ ∂C.stepLawUp 0 (j + 1) h0 ψ
  have h' : ∀ᵐ ψ ∂C.extLaw (0 + (j + 1)), P ψ :=
    backward_row_posterior_majorant hD hCons b Q M mass g hg 0 (j + 1) h0 GF B w F hGF m hm hB hBw hh
  have hA := cast_ae_level C (Nat.zero_add (j + 1)) P h'
  exact hA

end Phi44.Proofs.TwoGrad
