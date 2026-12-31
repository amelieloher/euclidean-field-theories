module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Statements.Geom.Profile
public import SigmaModel.Statements.Geom.HalfInteger

/-!
# u.del.insertionEnergy, u.del.insertionImage
P2:L3960–3995, L4509–4515. The flat-field increment is read first
on a constant extension, then restored to the actual exterior.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del Hist MeasureTheory
open scoped ENNReal ContDiff

/-- The microscopic growth from zero keeps the radius fixed, at a face.
The half-integer lattice estimate is applicable for every intermediate scale. -/
def DelMicroscopicProfileEnergy.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ C : ℝ, 0 < C ∧
      ∀ D s : ℝ, 1 ≤ D → 1 ≤ s →
      ∀ R : ℕ, 100000*(D*s+1) < R → ∀ [NeZero R],
      ∀ (p : Site R R) (b : Sph 3) (phase : Sph 2) (sign : Fin 2),
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        torusEnergy 1 (exactInsert ψ (D*s) t frame p 0 b phase sign (fun _ => b)) ≤
          4*Real.pi+C/D^2

/-- P2:L3980, including nonconstant exterior outside the flat disk, and
arbitrary centre (offset bounded by one grid unit). -/
def DelCompactProfileEnergy.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ C : ℝ, 0 < C ∧ ∀ ratio : ℝ, 1 ≤ ratio →
    ∃ C_D smin H₀ : ℝ, 0 < C_D ∧ 1 ≤ smin ∧ 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H →
    ∀ hs : (r.schedule H β R).Valid, ∀ D : Chain (r.schedule H β R) hs,
      r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ scale ≥ smin,
      100000*(ratio*scale+r.s₀+1) < (r.schedule H β R).sideAt false i →
      ∀ (p : (r.schedule H β R).LevelSite false i) (offset : E2), ‖offset‖ ≤ 1 →
      ∀ (q : Config ((r.schedule H β R).LevelSite false i) 3) (b : Sph 3),
      q ∈ chart r.t.τ → Ecut r.t.rate q < 3*r.t.T →
      (∀ x, ‖faceOffset p x-offset‖ ≤ 4*ratio*scale → q x = b) →
      ∀ phase sign,
      let v := exactInsert ψ (ratio*scale) scale frame p offset b phase sign q
      let E := spinEnergy r.t ((D.laws false).U i)
      |E v-E q-4*Real.pi| ≤ C/ratio^2+C_D/scale+C_D/D.b i.val

/-- P2:L3992–3995. For a fixed phase relative to the unchanged base,
conditional product area is preserved. Uniformity allows subsequent
averaging in phase and sign. -/
def DelInsertionImage.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ eps : ℝ, 0 < eps →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ H₀ : ℝ, scale^2 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H →
    ∀ hs : (r.schedule H β R).Valid, ∀ D : Chain (r.schedule H β R) hs,
      r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      100000*(ratio*scale+r.s₀+1) < (r.schedule H β R).sideAt false i →
      ∀ (p : (r.schedule H β R).LevelSite false i) phase sign,
      let μ := (D.laws false).LevelLaw r.t D.b i
      let T := insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) phase sign
      Measurable T ∧ (μ.restrict (insertionEvent ratio scale p)).map T ≤
        ENNReal.ofReal (Real.exp ((4*Real.pi+eps)*D.b i.val)) • μ

/-- P2:L3900–3906, L3939, L3992–3994, L3999. The fixed-phase rotations preserve product
area by conditioning on the unchanged base, at every scale t between zero and s with the
same cutoff radius D*s: this is the microscopic path of P2:L3960. The full function of
spin, phase and sign is measurable. -/
def DelInsertionGeometry.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ D s : ℝ, 1 ≤ D → 1 ≤ s → 4 ≤ D*s →
    ∀ R : ℕ, 100000*(D*s+1) < R → ∀ [NeZero R],
    BaseSites D s (baseSite (R := R) D s) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ s → ∀ p : Site R R,
      let T := insertionMap ψ (D*s) t frame p (baseSite D s p)
      Measurable (fun z : Spins R 3 × Sph 2 × Fin 2 => T z.2.1 z.2.2 z.1) ∧
      (∀ v sign q x, 2*D*s ≤ ‖faceOffset p x‖ → T v sign q x = q x) ∧
      ∀ v sign, (productUnif (Site R R) 3).map (T v sign) =
        productUnif (Site R R) 3

/-- P2:L3960–3978, L3985–3990, L3999–4001. The insertion cost of one face under the
microscopic law: the scale increases from zero to s with fixed cutoff radius, no site is
the centre, and the energy along the path exceeds the one at the start by at most
4π+eps on the event. The constant depends on the ratio and the scale. -/
def DelMicroscopicInsertion.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ eps : ℝ, 0 < eps →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, 100000*(ratio*scale+1) < R → ∀ [NeZero R], ∀ β : ℝ, 1 ≤ β →
    ∀ f : Spins R 3 → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ p : Site R R,
      insertionCostOn ψ ratio scale frame (baseSite ratio scale) (torusLaw β R R 3) f {p} ≤
        ENNReal.ofReal (C*Real.exp ((4*Real.pi+eps)*β)) *
          ∫⁻ q, ENNReal.ofReal (∑ x ∈ testSquare ratio scale p, Grad.complexSiteSq f q x)
            ∂torusLaw β R R 3

/-- Finiteness of the insertion cost before normalization in P2:L6268. -/
def DelInsertionFinite.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ D s : ℝ, 1 ≤ D → 1 ≤ s →
    ∀ R : ℕ, 100000*(D*s+1) < R → ∀ [NeZero R],
    ∀ (μ : Measure (Spins R 3)) [IsFiniteMeasure μ],
    ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
    ∀ faces, insertionCostOn ψ D s frame (baseSite D s) μ f faces < ⊤

end SigmaModel
