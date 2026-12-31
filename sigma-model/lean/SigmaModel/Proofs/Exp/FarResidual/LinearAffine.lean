module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Exp.FarResidual.Smooth

/-!
# Linear affine field for FarResidual (L1324, L1386–L1389)

Away from marks the affine offset is exactly a linear expression in ambient output spins.
-/

public section

namespace SigmaModel.FarResidual

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A gradient of a field of vectors, with no spin constraint. -/
@[expose] def vectorDiff {I : Type} [AddCommGroup I] (T : Periods I)
    (v : I → E) (e : EdgeOf I) : E :=
  v (T.tip e) - v e.1

@[expose] def parentField (v : G' → E) (x : G) : E := v (X.T.blockOf X.g X.T' x)

/-- Fine row restricted to the region, evaluated at the parent field. -/
@[expose] noncomputable def fineLinear (v : G' → E) : RowOf G ⊕ G' → E
  | Sum.inl (i,e) =>
    if i = 0 then √X.S.c₀ • vectorDiff X.T (parentField X v) e
    else ∑ f ∈ X.edges s.B, X.ker.root e f • vectorDiff X.T (parentField X v) f
  | Sum.inr _ => 0

/-- Coarse row restricted to the region. -/
@[expose] noncomputable def coarseLinear (v : G' → E) (r : RowOf G') : E :=
  if r.1 = 0 then √X.S.c₀ • vectorDiff X.T' v r.2
  else ∑ f ∈ X.T'.bondsIn s.B, X.ker.root' r.2 f • vectorDiff X.T' v f

/-- The affine offset without fixed-site terms. -/
@[expose] noncomputable def affineLinear (v : G' → E) (h : RowOf G ⊕ G') : E :=
  fineLinear X s v h -
    ∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
      coarseLinear X s v (r.1,r.2)

private theorem coarseLinear_eq (V : Config G' n) (r : Fin 2 × X.T'.bondsIn s.B) :
    (X.quad s.B (X.parent V) V).ζ r = coarseLinear X s (fun Y => (V Y : Amb n)) (r.1,r.2) := by
  classical
  by_cases hi : r.1 = 0
  · simp [EnergyData.ζ, EnergyData.Long, coarseLinear, vectorDiff, Periods.diff,
      StepOn.quad, StepOn.energyIn, hi]
  · simp [EnergyData.ζ, EnergyData.X', coarseLinear, vectorDiff, Periods.diff,
      StepOn.quad, StepOn.energyIn, hi]
    exact Finset.sum_attach (X.T'.bondsIn s.B)
      (fun f => X.ker.root' r.2 f • X.T'.diff V f)

theorem affineLinear_eq {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (hf : ∀ x ∈ X.fixed s.B s.m, X.rowK h x = 0) (V : Config G' n) :
    X.affine {s with V := V} h = affineLinear X s (fun Y => (V Y : Amb n)) h := by
  classical
  have hfixed :
      ∑ x ∈ X.fixed s.B s.m, (X.rowK h x * X.cutA (X.turnSq V s.q x)) • X.coord V s.q x =
        0 := Finset.sum_eq_zero fun x hx => by simp [hf x hx]
  have hmem := (Finset.mem_filter.mp hh).1
  simp only [StepOn.affine, hfixed, add_zero]
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    have he : e ∈ X.edges s.B := by simpa using hmem
    simp only [StepOn.phys, he, dite_true, affineLinear, fineLinear]
    congr 1
    · by_cases hi : i = 0
      · simp [EnergyData.X, StepOn.quad, StepOn.energyIn, hi,
          vectorDiff, parentField, StepOn.parent, Periods.diff]
      · simp [EnergyData.X, StepOn.quad, StepOn.energyIn, hi,
          vectorDiff, parentField, StepOn.parent, Periods.diff]
        exact Finset.sum_attach (X.edges s.B)
          (fun f => X.ker.root e f • X.T.diff (X.parent V) f)
    · unfold EnergyData.zw
      exact Finset.sum_congr rfl fun r _ => by rw [coarseLinear_eq]; rfl
  | inr Y =>
    have hY : Y ∈ s.B := by simpa using hmem
    simp only [StepOn.phys, hY, dite_true, affineLinear, fineLinear]
    congr 1
    · change (V Y : Amb n) - X.chosen (fun _ => none) (X.parent V) Y = 0
      rw [chosen_parent hc hg, sub_self]
    · unfold EnergyData.zw
      exact Finset.sum_congr rfl fun r _ => by rw [coarseLinear_eq]; rfl

end SigmaModel.FarResidual
