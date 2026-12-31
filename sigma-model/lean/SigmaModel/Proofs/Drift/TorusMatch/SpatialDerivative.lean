module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterFold
public import SigmaModel.Proofs.Drift.TorusMatch.OuterPolynomial
public import SigmaModel.Proofs.Drift.TorusMatch.SpatialMatch

/-!
# Uniform entry and derivative estimates for the spatial error, L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates

variable {X Y A B : Type} [Fintype B] {d k : ℕ}

/-- The folded evaluation of an absolutely summable outer series is smooth
and has degree at most twice its Gram degree on every affine line. -/
theorem projected_outer_smooth (p : Y → B) {F : Gram X Y} (hF : F.IsOuterLe k)
    (hs : Summable (fun m => |MvPowerSeries.coeff m F|)) :
    let f := fun v : B → Amb d => driftEvalFormalOuter F (v ∘ p)
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ x v, ParameterCurve (2*k) (fun t : ℝ => f (x+t • v)) := by
  let G := pushOuter Unit p F
  have hG := pushOuter_degree (A := Unit) p hF
  have he (v : B → Amb d) :
      driftEvalFormalOuter F (v ∘ p) = driftEvalFormalOuter G v := by
    let e : Amb (d+1) := EuclideanSpace.single 0 1
    let w (b : B) : Amb (d+1) := WithLp.toLp 2 (Fin.cons 0 (fun i => v b i))
    let R := max 1 (max ‖e‖ (∑ b, ‖w b‖))
    have hR : 1 ≤ R := le_max_left _ _
    have he : ‖e‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hw (b : B) : ‖w b‖ ≤ R :=
      (Finset.single_le_sum (fun i _ => norm_nonneg (w i)) (Finset.mem_univ b)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exact (pushOuter_eval (A := Unit) p hF hs e w hR he hw).symm
  dsimp only
  constructor
  · rw [funext he]
    exact outer_eval_smooth hG
  · intro x v
    simp_rw [he]
    exact outer_eval_curve hG x v

/-- A uniform bound on the value of the projected outer error gives a
uniform first derivative bound, independently of the number of sites. -/
theorem projected_outer_error_derivative (p : Y → B) {F : Gram X Y} {G : Gram A B}
    (hF : F.IsOuterLe k) (hG : G.IsOuterLe k)
    (hs : Summable (fun m => |MvPowerSeries.coeff m F|))
    {E : ℝ} (hE : ∀ v : B → Amb d, ‖v‖ ≤ 1 →
      |driftEvalFormalOuter F (v ∘ p)-driftEvalFormalOuter G v| ≤ E)
    (x w : B → Amb d) (hx : ‖x‖ ≤ 1/2) (hw : ‖w‖ ≤ 1) :
    |fderiv ℝ (fun v => driftEvalFormalOuter F (v ∘ p)-driftEvalFormalOuter G v) x w| ≤
      (derivativeConstant (2*k) * (4*(k+1))) * E := by
  let f := fun v : B → Amb d => driftEvalFormalOuter F (v ∘ p)-driftEvalFormalOuter G v
  obtain ⟨hf,hc⟩ := projected_outer_smooth (d := d) p hF hs
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.sub (outer_eval_smooth hG)
  have hc' (x v : B → Amb d) : ParameterCurve (2*k) (fun t : ℝ => f (x+t • v)) :=
    curve_sub (hc x v) (outer_eval_curve hG x v)
  let δ : ℝ := (4*((k:ℝ)+1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hb : ‖x‖+(1:ℝ)*δ*(↑(2*k):ℝ) ≤ 1 := by
    have hδ' : δ*(↑(2*k):ℝ) ≤ 1/2 := by
      dsimp [δ]
      push_cast
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h := polynomial_derivative_bound hf' hc' hδ hE x (fun _ : Fin 1 => w)
    (fun _ => hw) (by simpa using hb)
  simpa only [iteratedFDeriv_one_apply,pow_one,δ,div_inv_eq_mul,Nat.cast_add,Nat.cast_one]
    using h

end SigmaModel.DriftTorusMatch

