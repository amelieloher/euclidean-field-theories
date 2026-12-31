module

public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Drift.Ward.Jets
public import SigmaModel.Defs.Stiff.Locality

/-! # Quadratic comparison for RegularSizeEstimate (P2:L2643–2666)

Keeping the incoming matrix and replacing the incoming energy by its quadratic
part isolates the contribution that uses the incoming remainder bounds.
-/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff CompactQuartic

/-- A symmetric kernel with zero row sums is the scalar Hessian of its spin energy. -/
theorem spinQuadratic_scalarHessian {R n : ℕ} [NeZero R]
    (K : Matrix (Site R R) (Site R R) ℝ) (hK : K.transpose = K)
    (hrow : ∀ i, ∑ j, K i j = 0) : IsScalarHessian (n := n) (spinQuadratic K) K := by
  have hsym (i j) : K i j = K j i := congrFun (congrFun hK j) i
  intro e i j v w
  by_cases hij : i = j
  · subst j
    rw [quadratic_jet_sum]
    let a : Field R n := Pi.single i (v : Amb n)
    let b : Field R n := Pi.single i (w : Amb n)
    let δ (x : Site R R) : ℝ := if x = i then 1 else 0
    let H := inner ℝ (v : Amb n) (w : Amb n)
    have he : (e : Amb n) ≠ 0 := fun h => by
      have hn : ‖(e : Amb n)‖ = 1 := by simp
      simp [h] at hn
    have hp (x y : Site R R) :
        iteratedFDeriv ℝ 2 pairFunction ((e : Amb n), (e : Amb n))
          (fun k => pairProjection x y (Pi.single (![i,i] k) (![↑v,↑w] k : Amb n))) =
        H * (2*δ x*δ y-δ x-δ y) := by
      have h := pair_hessian (e := e) x y a b
      rw [DriftWard.iterated_linear_precomp (pairProjection x y)
        (f := pairFunction) (x := aligned e) ((pair_smooth he he).of_le (by simp)),
        ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
      have ha (x : Site R R) : tangentProjection e (a x) = a x := by
        by_cases hx : x = i <;> simp [a, hx, tangentProjection_tangent]
      have hb (x : Site R R) : tangentProjection e (b x) = b x := by
        by_cases hx : x = i <;> simp [b, hx, tangentProjection_tangent]
      rw [map_sub, map_sub, ha, ha, hb, hb] at h
      have hargs : (fun k => pairProjection x y (![a,b] k)) =
          fun k => pairProjection x y (Pi.single (![i,i] k) (![↑v,↑w] k : Amb n)) := by
        funext k
        fin_cases k <;> rfl
      rw [hargs, show pairProjection x y (aligned e) = ((e : Amb n), (e : Amb n)) from rfl] at h
      rw [h]
      by_cases hx : x = i <;> by_cases hy : y = i <;>
        norm_num [a, b, δ, H, hx, hy, inner_neg_left, inner_neg_right]
    simp only [hp]
    have hxy : ∑ x, ∑ y, K x y * (δ x * δ y) = K i i := by
      simp [δ, mul_ite]
    have hrow' : ∑ x, ∑ y, K x y * δ x = 0 := by
      simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
    have hcol' : ∑ x, ∑ y, K x y * δ y = 0 := by
      rw [Finset.sum_comm]
      simpa only [hsym] using hrow'
    have hex (x y : Site R R) :
        K x y / 2 * (H * (2*δ x*δ y-δ x-δ y)) =
          H * (K x y * (δ x * δ y)) -
          (H/2) * (K x y * δ x) - (H/2) * (K x y * δ y) := by ring
    simp only [hex, Finset.sum_sub_distrib, ← Finset.mul_sum, hxy, hrow', hcol', mul_zero, sub_zero]
    exact mul_comm _ _
  · rw [quadratic_hessian_offdiag K e i j hij v w, hsym j i]
    ring

/-- The quadratic energy satisfies every remainder bound with a nonnegative prefactor. -/
theorem quadratic_stepRegular {R n : ℕ} [NeZero R]
    {τ rate b M' p : ℝ} {M : ℕ → ℝ} (hb : 0 ≤ b) (hM : ∀ k, 0 ≤ M k) (hM' : 0 ≤ M')
    (K : Matrix (Site R R) (Site R R) ℝ) (hK : K.transpose = K)
    (hrow : ∀ i, ∑ j, K i j = 0) :
    Pred.StepRegular (n := n) τ rate b M M' p (spinQuadratic K) K := by
  refine ⟨quadratic_smooth K, fun a q _ => quadratic_invariant K a q,
    spinQuadratic_scalarHessian K hK hrow, ?_⟩
  have hr : remainder (n := n) K (spinQuadratic K) = fun _ => 0 := by
    funext q
    exact sub_self _
  have hj {k : ℕ} (I : Fin k → Site R R) (v : Fin k → Amb n) (q : Config (Site R R) n) :
      jet (fun _ : Config (Site R R) n => (0 : ℝ)) q I v = 0 := by
    unfold jet
    rw [show normalizedExtension (fun _ : Config (Site R R) n => (0 : ℝ)) = 0 by
      funext u
      rw [normalizedExtension]
      split <;> rfl, iteratedFDeriv_zero]
    rfl
  intro k _ _ I v _ q _
  rw [hr, hj, abs_zero]
  refine ⟨mul_nonneg (hM _) (Real.exp_nonneg _), ?_⟩
  intro q' _ j l _
  rw [hj, sub_self, abs_zero]
  exact mul_nonneg (Real.exp_nonneg _) (by split <;> positivity)

/-- Replace only the energetic input by its spin quadratic. -/
@[expose] noncomputable def withQuadratic {g : Grid} {d : ℕ} (D : ConditionalData g d) :
    ConditionalData g d :=
  { D with incoming := ⟨spinQuadratic D.incoming.K, D.incoming.K⟩ }

/-- The prediction and geometric correction are independent of the nonlinear energy. -/
theorem family_sub_quadratic {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (V' : Config g.Y (d+1))
    (z : EuclidCoords g.X d) :
    D.family V E none V' z - (withQuadratic D).family V E none V' z =
      D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1) V' z := by
  let F := D.localFrame V E V'
  let u := D.q V' F z
  change normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V') u +
      D.quad F (euclidSite z) - D.quad F
        (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) + _ -
      (normalizedExtension (fun q => spinQuadratic D.incoming.K q + g.Wzero D.φ q V') u +
        D.quad F (euclidSite z) - D.quad F
          (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) + _) =
    normalizedExtension (remainder D.incoming.K D.incoming.U) u
  unfold normalizedExtension
  by_cases h : ∀ x, u x ≠ 0
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
    dsimp only [withQuadratic]
    unfold remainder
    ring
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
    dsimp only [withQuadratic]
    ring

/-- For a comparison potential the cutoff scale can be fixed independently
of the radius used in the target estimate. -/
@[expose] noncomputable def quadraticAtRadius {g : Grid} {d : ℕ}
    (D : ConditionalData g d) (τ₁ : ℝ) : ConditionalData g d :=
  { withQuadratic D with tests := { D.tests with τ := τ₁ } }

/-- The uncut quadratic agrees with the one in the radius-adjusted comparison. -/
theorem quadraticAtRadius_quad {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (τ₁ : ℝ) (V : Config g.Y (d+1)) (E : Frame d g.X) :
    (fun V' (z : EuclidCoords g.X d) =>
      (quadraticAtRadius D τ₁).quad ((quadraticAtRadius D τ₁).localFrame V E V') (euclidSite z)) =
    (fun V' z => D.quad (D.localFrame V E V') (euclidSite z)) := by
  unfold quadraticAtRadius withQuadratic ConditionalData.quad ConditionalData.localFrame
    ConditionalData.pred
  rfl

/-- The quadratic comparison uses constant incoming bounds at every radius. -/
theorem quadraticAtRadius_stepRegular {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (τ₁ : ℝ) {c B r : ℝ} (hb : 0 ≤ D.b) (hK : IsQuadratic c B r D.incoming.K) :
    Pred.StepRegular τ₁ r D.b (fun _ => 1) 1 1
      (quadraticAtRadius D τ₁).incoming.U (quadraticAtRadius D τ₁).incoming.K :=
  quadratic_stepRegular hb (fun _ => zero_le_one) zero_le_one _ hK.1 hK.2.1

end SigmaModel.RegularSizeEstimate
