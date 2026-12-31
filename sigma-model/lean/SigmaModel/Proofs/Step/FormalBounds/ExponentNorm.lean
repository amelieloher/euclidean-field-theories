module

public import SigmaModel.Proofs.Step.FormalBounds.PolynomialNorm
public import SigmaModel.Proofs.Step.FormalBounds.PathFields

/-!
# Uniform bounds on the unaveraged exponent and energy
(L1914–L1926, L1934, L1943, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {p : BoundParams}

private theorem uniform_origin_zero :
    UniformOrigin (p := p) (fun _ _ => 0) :=
  ⟨0, 1, le_rfl, zero_lt_one, fun d _ ha _ Y => trunc_zero
    (fun l => zero_le_one.trans (anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha Y l))⟩

private theorem uniform_origin_sum {ι : Type*} (S : Finset ι)
    {F : ι → ∀ d : BoundData p, d.X' → Formal d.X d.X'}
    (hF : ∀ i ∈ S, UniformOrigin (F i)) :
    UniformOrigin (fun d Y => ∑ i ∈ S, F i d Y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (uniform_origin_zero (p := p))
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    exact uniform_origin_add (hF x (Finset.mem_insert_self _ _))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem uniform_origin_poly (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) :
    UniformOrigin (p := p) (fun d Y => ∑ k ∈ polyOrders,
      formalG ^ (2 + 2 * k.1 - 2 * k.2) * formalSum (fun o => d.I.siteWeight Y o •
        formalSum fun r : Fin k.2 → Site 0 0 × Site 0 0 => d.I.poly k.1 k.2 r • d.I.polyAt o r)) :=
  uniform_origin_sum polyOrders (fun k hk =>
    uniform_origin_gpow (uniform_gather (uniform_polyFamily hc hl hB hσ k hk)
      uniform_siteWeight) (2 + 2 * k.1 - 2 * k.2))

private theorem uniform_origin_determinant (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformOrigin (p := p) (fun d Y => (1 / 2 : ℝ) • (formalG ^ 2 *
      formalSum (fun x => d.I.siteWeight Y x •
        (d.I.covRadial x x -
          (1 / 2 : ℝ) • formalSum fun z => d.I.covRadial x z * d.I.covRadial z x)))) :=
  uniform_origin_smul (uniform_origin_gpow (uniform_gather (uniform_determinant hc hB)
    uniform_siteWeight) 2) (1 / 2)

private theorem uniform_origin_tangent (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformOrigin (p := p) (fun d Y => (1 / 2 : ℝ) • formalSum (fun y => d.I.siteWeight Y y •
      (d.I.tangentForm d.I.chart y - d.I.tangentForm d.I.mean y))) :=
  uniform_origin_smul (uniform_gather (uniform_scalar_sub
    (uniform_tangentForm hc hB (uniform_chart hc hl hB))
    (uniform_tangentForm hc hB (uniform_mean hc hl hB))) uniform_siteWeight) (1 / 2)

private theorem uniform_origin_main (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) :
    UniformOrigin (p := p) (fun d Y =>
      formalG ^ 2 * formalSum (fun x => d.I.siteWeight Y x •
        formalHalfLog (formalDot (d.I.chart x) (d.I.chart x))) -
      formalSum (fun f => d.I.bondWeight Y f • (d.I.crossTerm f + d.I.defectTerm f)) -
      formalSum (fun h => d.I.normalWeight Y h • d.I.normalTerm h) -
      (∑ k ∈ polyOrders, formalG ^ (2 + 2 * k.1 - 2 * k.2) *
        formalSum (fun o => d.I.siteWeight Y o • formalSum
          fun r : Fin k.2 → Site 0 0 × Site 0 0 => d.I.poly k.1 k.2 r • d.I.polyAt o r)) -
      (1 / 2 : ℝ) • formalSum (fun h => d.I.rowWeight Y h •
        (formalDot (d.I.physical h) (d.I.physical h) -
          formalDot (kerVec d.I.full d.I.chart h + d.I.offset h)
            (kerVec d.I.full d.I.chart h + d.I.offset h) +
          formalDot (d.I.residual h) (d.I.residual h)))) := by
  have h1 := uniform_origin_gpow (uniform_gather (uniform_area hc hl hB) uniform_siteWeight) 2
  have h2 := uniform_gather (uniform_scalar_add (uniform_crossTerm hc hl hB)
    (uniform_defectTerm hc hl hB)) uniform_bondWeight
  have h3 := uniform_gather (uniform_normalTerm hc hl hB) uniform_normalWeight
  have h4 := uniform_origin_poly hc hl hB hσ
  have h5 := uniform_origin_smul (uniform_gather (uniform_squares hc hl hB) uniform_rowWeight)
    (1 / 2)
  exact uniform_origin_sub (uniform_origin_sub (uniform_origin_sub (uniform_origin_sub h1 h2)
    h3) h4) h5

theorem uniform_exponent (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) :
    UniformOrigin (p := p) (fun d => d.I.exponentAt) :=
  uniform_origin_sub (uniform_origin_add (uniform_origin_main hc hl hB hσ)
    (uniform_origin_determinant hc hB)) (uniform_origin_tangent hc hl hB)

theorem uniform_energy (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformOrigin (p := p) (fun d => d.I.energyAt) := by
  have h := uniform_dual hc hl hB
  exact uniform_origin_smul (uniform_gather (uniform_dot h h) uniform_bondWeight) (1 / 2)

end SigmaModel.FormalBoundsEstimates
