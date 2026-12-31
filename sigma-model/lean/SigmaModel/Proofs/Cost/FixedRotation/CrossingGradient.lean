module

public import SigmaModel.Proofs.Cost.FixedPrediction.SpatialSum
public import SigmaModel.Proofs.Lift.Lag.Correction
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Lift.Preliminary.EdgeSums

/-! Boundary-crossing estimate for the correction in L4978–L4982. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel.CostFixedRotation

open Bg.MixedNorm CostFixedPrediction
open Classical

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- The counting norm of the spatial gradient of a copied random array
is proportional to the square root of the boundary count. -/
theorem copied_gradient {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (hL : 0 < L) (hX : (X).IsCompatible g J)
    (i h : ℕ) (hk : i+h ≤ J) (μ : Measure Ω) (p : ℝ) (hp : 1 ≤ p)
    (F : (X).Grp (i+h) → Ω → E) (hF : ∀ y, MemLp (F y) (ENNReal.ofReal p) μ) :
    squareNorm μ p (liftSpatialGrad ((X).per i).step
      (fun x => F ((X).liftAncestor g i h x))) ≤
      Real.sqrt 32 * (L : ℝ) ^ ((h : ℝ)/2) * squareNorm μ p F := by
  let A := fun y => lpNorm (F y) (ENNReal.ofReal p) μ
  let E' := (X).liftAncestor g i h
  let T := (X).per i
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hpoint (x : (X).Grp i) (a : Fin 2) :
      lpNorm (liftSpatialGrad T.step (fun x => F (E' x)) (x,a))
        (ENNReal.ofReal p) μ ≤
        if E' x ≠ E' (x+T.step a) then A (E' x) + A (E' (x+T.step a)) else 0 := by
    change lpNorm (F (E' (x+T.step a)) - F (E' x)) _ μ ≤ _
    by_cases he : E' x = E' (x+T.step a)
    · simp [he]
    · rw [ite_eq_left he]
      exact (lpNorm_sub_le (hF (E' (x+T.step a))) hp').trans_eq (by simp [A, add_comm])
  have hsum (a : Fin 2) :
      ∑ x, (if E' x ≠ E' (x+T.step a) then A (E' x) + A (E' (x+T.step a))
        else 0)^2 ≤ 16 * (L : ℝ)^h * ∑ y, A y ^ 2 := by
    have hd : T.graphDist 0 (T.step a) ≤ 1 := by
      simpa using Tools.graphDist_step_le T 0 a
    have hc (y : (X).Grp (i+h)) := ancestor_crossings hL hX i h hk y (T.step a)
    have hN (y : (X).Grp (i+h)) :
        (((Finset.univ.filter fun x => E' x = y ∧ E' (x+T.step a) ≠ y).card : ℕ) : ℝ) ≤
          4*(L : ℝ)^h := by
      have hh := (hc y).1.trans (Nat.mul_le_mul_left _ hd)
      exact_mod_cast (by simpa using hh)
    have hM (y : (X).Grp (i+h)) :
        (((Finset.univ.filter fun x => E' x = y ∧ E' (x-T.step a) ≠ y).card : ℕ) : ℝ) ≤
          4*(L : ℝ)^h := by
      have hh := (hc y).2.trans (Nat.mul_le_mul_left _ hd)
      exact_mod_cast (by simpa using hh)
    exact (crossing_square_sum E' A (T.step a) _ hN hM).trans_eq (by ring)
  have hsq : (∑ e : EdgeOf ((X).Grp i),
      lpNorm (liftSpatialGrad T.step (fun x => F (E' x)) e) (ENNReal.ofReal p) μ ^ 2) ≤
      32*(L : ℝ)^h * ∑ y, A y^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ ≤ ∑ a : Fin 2, ∑ x, (if E' x ≠ E' (x+T.step a) then
            A (E' x) + A (E' (x+T.step a)) else 0)^2 := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro x _
          exact pow_le_pow_left₀ lpNorm_nonneg (hpoint x a) 2
      _ ≤ ∑ _a : Fin 2, 16*(L : ℝ)^h * ∑ y, A y^2 :=
        Finset.sum_le_sum fun a _ => hsum a
      _ = _ := by simp; ring
  unfold squareNorm
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 32 * (L : ℝ)^h),
    Real.sqrt_mul (by norm_num : 0 ≤ (32 : ℝ))]
  rw [Real.sqrt_eq_rpow ((L : ℝ)^h), ← Real.rpow_natCast_mul (by positivity)]
  norm_num [div_eq_mul_inv, mul_assoc, A]

/-- An edge majorant with a uniform chord moment has a bounded Schur factor,
including the square-root number of children. -/
theorem weighted_correction {Ω E F G H : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    {μ : Measure Ω} {p K R Z : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (hR : 0 < R)
    (hZ : 0 ≤ Z) {grid : StepGrid} {T : Periods G} {U : Periods H}
    (hg : grid.IsLawful) (hT : T.IsCoarse grid U)
    (hMass : ∀ y : H, ∑ z : H, (1+U.dist y z)⁻¹^10 ≤ R)
    (f : EdgeOf H → Ω → E) (v : G → Ω → F) (z : G → Ω → ℝ)
    (hf : ∀ e, MemLp (f e) (ENNReal.ofReal (2*p)) μ)
    (hv : ∀ x, AEStronglyMeasurable (v x) μ)
    (hz : ∀ x, MemLp (z x) (ENNReal.ofReal (2*p)) μ)
    (hzB : ∀ x, lpNorm (z x) (ENNReal.ofReal (2*p)) μ ≤ Z)
    (hpt : ∀ x ω, ‖v x ω‖ ≤ K*z x ω * ∑ e : EdgeOf H,
      (1+U.dist (T.blockOf grid U x) e.1)⁻¹^10 * ‖f e ω‖) :
    squareNorm μ p v ≤ K * Real.sqrt (2 * R * (grid.block.card * R)) *
      Z * squareNorm μ (2*p) f := by
  let W (x : G) (e : EdgeOf H) : ℝ≥0 :=
    ⟨(1+U.dist (T.blockOf grid U x) e.1)⁻¹^10,
      pow_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one
        (Tools.dist_nonneg U (T.blockOf grid U x) e.1))) _⟩
  obtain ⟨hr, hc⟩ := LiftPreliminary.edge_mass hg hT R hMass
  have hprod (x : G) (e : EdgeOf H) := Bg.LpTools.memLp_mul_and_lpNorm_le
    (show 0 < p by linarith) (show 0 < 2*p by linarith) (show 0 < 2*p by linarith)
    (by field_simp; ring) (hz x) (hf e).norm
  have hn (x : G) (e : EdgeOf H) :
      lpNorm (fun ω => z x ω * ‖f e ω‖) (ENNReal.ofReal p) μ ≤
        0 * lpNorm (f e) (ENNReal.ofReal p) μ + Z * lpNorm (f e) (ENNReal.ofReal (2*p)) μ := by
    rw [zero_mul, zero_add]
    refine (hprod x e).2.trans ?_
    rw [lpNorm_norm (hf e).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_right (hzB x) lpNorm_nonneg
  have h := LiftLag.weighted_edge_bound hp W f v z
    (by positivity : 0 ≤ 2*R) (le_refl (0 : ℝ)) hZ hK hr hc hv
    (fun x e => (hprod x e).1) hn hpt
  simpa only [zero_mul, zero_add, mul_assoc] using h

end SigmaModel.CostFixedRotation
