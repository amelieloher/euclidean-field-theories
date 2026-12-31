module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementPaths
public import SigmaModel.Proofs.Step.PolynomialSums.PolynomialSums

/-!
# Polynomial dependence of the assembled exponent and energy (L1914–L1934, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates.ReplacementLine

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ} (L : ReplacementLine I c σ)

private theorem relative_curve :
    VectorCurve 72 (fun t (p : G × Site 0 0) => (L.input t).relative p.1 p.2) := by
  have h₁ := vectorCurve_reindex L.fineSpin_curve (Prod.fst : G × Site 0 0 → G)
  have h₂ := vectorCurve_reindex L.fineSpin_curve
    (fun p : G × Site 0 0 => p.1 + I.fine.proj (toLattice p.2))
  exact vectorCurve_tang h₁ h₂

private theorem relativeDot_curve (o : G) (r s : Site 0 0) :
    FormalCurve 144 (fun t => formalDot ((L.input t).relative o r) ((L.input t).relative o s)) :=
  vectorCurve_dot (vectorCurve_reindex L.relative_curve (fun _ : Unit => (o, r)))
    (vectorCurve_reindex L.relative_curve (fun _ : Unit => (o, s))) ()

private theorem square_curve : ScalarCurve 144 (fun t => (L.input t).square) := by
  intro o
  have hs : FormalCurve 144 (fun t => ∑ i : Fin 2,
      (formalDot ((L.input t).relative o (step 0 0 i)) ((L.input t).relative o (step 0 0 i)) +
        formalDot ((L.input t).relative o (-step 0 0 i)) ((L.input t).relative o (-step 0 0 i)))) :=
    formalCurve_sum Finset.univ (fun i _ => formalCurve_add
      (L.relativeDot_curve o (step 0 0 i) (step 0 0 i))
      (L.relativeDot_curve o (-step 0 0 i) (-step 0 0 i)))
  exact formalCurve_smul (curve_const (1 / 4) 0) hs

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem product_curve {ι : Type} {D : ℕ} {F : ℝ → ι → Formal G G'}
    (S : Finset ι) (hF : ∀ i ∈ S, FormalCurve D (fun t => F t i)) :
    FormalCurve (D * S.card) (fun t => ∏ i ∈ S, F t i) :=
  scalarCurve_finite_prod (ι := Unit) (F := fun t _ i => F t i) S
    (fun i hi _ => hF i hi) ()

private theorem polyAt_curve (h : ℕ) (o : G) (r : Fin h → Site 0 0 × Site 0 0) :
    FormalCurve (max (144 * h) 144) (fun t => (L.input t).polyAt o r) := by
  have hprod (γ : Bool × Bool × Bool) :
      FormalCurve (144 * h) (fun t =>
        ∏ i, formalDot ((L.input t).relative o (sqMap γ (r i).1))
          ((L.input t).relative o (sqMap γ (r i).2))) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      product_curve (Finset.univ : Finset (Fin h)) (fun i _ =>
        L.relativeDot_curve o (sqMap γ (r i).1) (sqMap γ (r i).2))
  have hmean := formalCurve_smul (curve_const ((I.sym.card : ℝ)⁻¹) 0)
    (formalCurve_sum I.sym (fun γ _ => hprod γ))
  have hcomp : FormalCurve 144 (fun t =>
      if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • (L.input t).square o else 0) := by
    by_cases hh : h = 1
    · simp only [hh, ite_true]
      exact formalCurve_smul (curve_const (∑ i, dispInner (r i).1 (r i).2) 0)
        (L.square_curve o)
    · simp only [hh, ite_false]
      exact formalCurve_const 0 144
  have hm : FormalCurve (max (144 * h) 144) (fun t =>
      ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
        formalDot ((L.input t).relative o (sqMap γ (r i).1))
          ((L.input t).relative o (sqMap γ (r i).2)))) :=
    formalCurve_mono hmean (by omega)
  exact formalCurve_sub hm (formalCurve_mono hcomp (le_max_right _ _))

private theorem polyFamily_curve (k : ℕ × ℕ) (hk : k ∈ polyOrders) :
    ScalarCurve 433 (fun t o => formalSum fun r : Fin k.2 → Site 0 0 × Site 0 0 =>
      (L.poly t) k.1 k.2 r • (L.input t).polyAt o r) := by
  intro o
  have hh : k.2 ≤ 3 := by
    simp [polyOrders] at hk
    rcases hk with h | h | h | h | h <;> simp_all
  apply formalCurve_formalSum
  · intro r
    exact formalCurve_mono (formalCurve_smul (L.poly_curve k.1 k.2 r)
      (L.polyAt_curve k.2 o r)) (by omega)
  · intro t
    exact FormalPolynomialSums.proof G G' (L.input t) c (L.B t) σ L.rate_pos L.poly_pos
      L.lawful L.coarse (L.bounded_ops t) (L.bounded_poly t) o k hk

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem gather_curve {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal G G'} {w : G' → ι → ℝ}
    (hF : ScalarCurve D F) (hs : ∀ t Y, Formal.SummableThrough 7 (fun i => w Y i • F t i)) :
    ScalarCurve D (fun t Y => formalSum fun i => w Y i • F t i) := by
  intro Y
  apply formalCurve_formalSum
  · intro i
    simpa only [Nat.zero_add] using formalCurve_smul (curve_const (w Y i) 0) (hF i)
  · exact fun t => hs t Y

private theorem polyOrigin_curve :
    ScalarCurve 433 (fun t Y => ∑ k ∈ polyOrders, formalG ^ (2 + 2 * k.1 - 2 * k.2) *
      formalSum (fun o => I.siteWeight Y o • formalSum fun r : Fin k.2 → Site 0 0 × Site 0 0 =>
        (L.poly t) k.1 k.2 r • (L.input t).polyAt o r)) := by
  intro Y
  apply formalCurve_sum
  intro k hk
  have h := gather_curve (w := I.siteWeight) (L.polyFamily_curve k hk) (fun t Y =>
    gather_summable (uniform_polyFamily (p := L.params t) L.rate_pos L.lawful.side_pos
      (L.bound_nonneg t) L.poly_pos k hk) uniform_siteWeight (L.data t) Y) Y
  exact formalCurve_mul (formalCurve_const (formalG ^ (2 + 2 * k.1 - 2 * k.2)) 0) h

private theorem areaOrigin_curve :
    ScalarCurve 24 (fun t Y => formalG ^ 2 * formalSum (fun x => I.siteWeight Y x •
      formalHalfLog (formalDot ((L.input t).chart x) ((L.input t).chart x)))) := by
  intro Y
  have h := gather_curve (w := I.siteWeight) L.area_curve (fun t Y =>
    gather_summable (uniform_area (p := L.params t) L.rate_pos L.lawful.side_pos
      (L.bound_nonneg t)) uniform_siteWeight (L.data t) Y) Y
  exact formalCurve_mul (formalCurve_const (formalG ^ 2) 0) h

private theorem crossOrigin_curve :
    ScalarCurve 177 (fun t Y => formalSum (fun f => I.bondWeight Y f •
      ((L.input t).crossTerm f + (L.input t).defectTerm f))) :=
  gather_curve (w := I.bondWeight) (scalarCurve_add L.crossTerm_curve L.defectTerm_curve)
    (fun t Y => gather_summable (uniform_scalar_add
      (uniform_crossTerm (p := L.params t) L.rate_pos L.lawful.side_pos (L.bound_nonneg t))
      (uniform_defectTerm (p := L.params t) L.rate_pos L.lawful.side_pos (L.bound_nonneg t)))
      uniform_bondWeight (L.data t) Y)

private theorem normalOrigin_curve :
    ScalarCurve 4 (fun t Y => formalSum (fun h => I.normalWeight Y h • (L.input t).normalTerm h)) :=
  gather_curve (w := I.normalWeight) L.normalTerm_curve (fun t Y =>
    gather_summable (uniform_normalTerm (p := L.params t) L.rate_pos L.lawful.side_pos
      (L.bound_nonneg t)) uniform_normalWeight (L.data t) Y)

private theorem squaresOrigin_curve :
    ScalarCurve 350 (fun t Y => (1 / 2 : ℝ) • formalSum (fun h => I.rowWeight Y h •
      (formalDot ((L.input t).physical h) ((L.input t).physical h) -
        formalDot (kerVec (L.input t).full (L.input t).chart h + (L.input t).offset h)
          (kerVec (L.input t).full (L.input t).chart h + (L.input t).offset h) +
        formalDot ((L.input t).residual h) ((L.input t).residual h)))) := by
  intro Y
  have h := gather_curve (w := I.rowWeight) L.squares_curve (fun t Y =>
    gather_summable (uniform_squares (p := L.params t) L.rate_pos L.lawful.side_pos
      (L.bound_nonneg t)) uniform_rowWeight (L.data t) Y) Y
  exact formalCurve_smul (curve_const (1 / 2) 0) h

private theorem determinantOrigin_curve :
    ScalarCurve 6 (fun t Y => (1 / 2 : ℝ) • (formalG ^ 2 * formalSum (fun x => I.siteWeight Y x •
      ((L.input t).covRadial x x -
        (1 / 2 : ℝ) • formalSum fun z =>
          (L.input t).covRadial x z * (L.input t).covRadial z x)))) := by
  intro Y
  have h := gather_curve (w := I.siteWeight) L.determinant_curve (fun t Y =>
    gather_summable (uniform_determinant (p := L.params t) L.rate_pos (L.bound_nonneg t))
      uniform_siteWeight (L.data t) Y) Y
  exact formalCurve_smul (curve_const (1 / 2) 0)
    (formalCurve_mul (formalCurve_const (formalG ^ 2) 0) h)

private theorem tangentOrigin_curve :
    ScalarCurve 16 (fun t Y => (1 / 2 : ℝ) • formalSum (fun y => I.siteWeight Y y •
      ((L.input t).tangentForm (L.input t).chart y -
        (L.input t).tangentForm (L.input t).mean y))) := by
  intro Y
  have h := gather_curve (w := I.siteWeight)
    (scalarCurve_sub L.chartTangent_curve L.meanTangent_curve)
    (fun t Y => gather_summable (uniform_scalar_sub
      (uniform_tangentForm (p := L.params t) L.rate_pos (L.bound_nonneg t)
        (uniform_chart L.rate_pos L.lawful.side_pos (L.bound_nonneg t)))
      (uniform_tangentForm (p := L.params t) L.rate_pos (L.bound_nonneg t)
        (uniform_mean L.rate_pos L.lawful.side_pos (L.bound_nonneg t))))
      uniform_siteWeight (L.data t) Y) Y
  exact formalCurve_smul (curve_const (1 / 2) 0) h

theorem exponent_curve : ScalarCurve 433 (fun t => (L.input t).exponentAt) := by
  intro Y
  have h₁ := formalCurve_mono (L.areaOrigin_curve Y) (show 24 ≤ 433 by decide)
  have h₂ := formalCurve_mono (L.crossOrigin_curve Y) (show 177 ≤ 433 by decide)
  have h₃ := formalCurve_mono (L.normalOrigin_curve Y) (show 4 ≤ 433 by decide)
  have h₄ := L.polyOrigin_curve Y
  have h₅ := formalCurve_mono (L.squaresOrigin_curve Y) (show 350 ≤ 433 by decide)
  have h₆ := formalCurve_mono (L.determinantOrigin_curve Y) (show 6 ≤ 433 by decide)
  have h₇ := formalCurve_mono (L.tangentOrigin_curve Y) (show 16 ≤ 433 by decide)
  exact formalCurve_sub (formalCurve_add (formalCurve_sub (formalCurve_sub
    (formalCurve_sub (formalCurve_sub h₁ h₂) h₃) h₄) h₅) h₆) h₇

theorem energy_curve : ScalarCurve 2 (fun t => (L.input t).energyAt) := by
  intro Y
  have h := gather_curve (w := I.bondWeight) (vectorCurve_dot L.dual_curve L.dual_curve)
    (fun t Y => gather_summable
      (uniform_dot (uniform_dual (p := L.params t) L.rate_pos L.lawful.side_pos (L.bound_nonneg t))
        (uniform_dual L.rate_pos L.lawful.side_pos (L.bound_nonneg t)))
      uniform_bondWeight (L.data t) Y) Y
  exact formalCurve_smul (curve_const (1 / 2) 0) h

end SigmaModel.FormalBoundsEstimates.ReplacementLine
