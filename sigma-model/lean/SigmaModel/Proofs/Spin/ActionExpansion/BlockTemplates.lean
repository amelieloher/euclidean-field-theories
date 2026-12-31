module

public import SigmaModel.Proofs.Spin.ActionExpansion.Geometry
public import SigmaModel.Proofs.Spin.ActionExpansion.Observation
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Observation block templates for SpinActionExpansion

L3322–L3325 and L3477 place the output coordinate at the origin of its block.
The fine points of the template are the offsets used by `blockKernel`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.SpinActionExpansion

noncomputable section

open ObsTorus

abbrev BlockLeg (g : StepGrid) := (g.block : Type) ⊕ Unit

/-- The output leg does not carry a weight in the input block mean. -/
def templateWeight (g : StepGrid) : BlockLeg g → ℝ :=
  Sum.elim (fun k => g.weight k.1) (fun _ => 0)

theorem templateWeight_sum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ j, templateWeight g j = 1 := by
  simp only [Fintype.sum_sum_type, templateWeight, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const_zero,
    add_zero, ← Finset.sum_subtype _ (fun _ => Iff.rfl)]
  exact weight_sum hg

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}

/-- Attach the local input and output coordinates to their actual torus sites. -/
def blockSelect (g : StepGrid) (T : Periods G) (U : Periods H) (Y : H) :
    BlockLeg g × Fin n → (G × Fin n) ⊕ (H × Fin n) :=
  fun i => Sum.elim (fun k => .inl (T.siteOf g U Y k.1, i.2)) (fun _ => .inr (Y, i.2)) i.1

def jointSite (g : StepGrid) (T : Periods G) (U : Periods H) :
    (G × Fin n) ⊕ (H × Fin n) → G :=
  Sum.elim Prod.fst (fun j => projectedBlockOrigin g T U j.1)

theorem blockSelect_injective {g : StepGrid} {T : Periods G} {U : Periods H}
    (hg : g.IsLawful) (hTU : T.IsCoarse g U) (j : BlockLeg g × Fin n) :
    Function.Injective (fun Y => blockSelect g T U Y j) := by
  rintro Y Z h
  rcases j with ⟨k | u, i⟩
  · have he : T.siteOf g U Y k.1 = T.siteOf g U Z k.1 :=
      congrArg Prod.fst (Sum.inl.inj h)
    apply projectedBlockOrigin_injective hg hTU
    simpa only [Periods.siteOf, map_add, add_left_inj, projectedBlockOrigin] using he
  · exact congrArg Prod.fst (Sum.inr.inj h)

private def blockOffset (g : StepGrid) : BlockLeg g → Lattice :=
  Sum.elim Subtype.val (fun _ => 0)

/-- The diameter bound depends only on the grid, including after folding. -/
theorem blockSelect_diameter (g : StepGrid) :
    ∃ D ≥ 0, ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H]
      (T : Periods G) (U : Periods H) (Y : H) (i j : BlockLeg g × Fin n),
      T.dist (jointSite g T U (blockSelect g T U Y i))
        (jointSite g T U (blockSelect g T U Y j)) ≤ D := by
  let B : ℝ := ∑ v : BlockLeg g, euclNorm (blockOffset g v)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => euclNorm_nonneg _
  refine ⟨2 * B, by positivity, ?_⟩
  intro G' H' _ _ T U Y i j
  have he (i : BlockLeg g × Fin n) :
      jointSite g T U (blockSelect g T U Y i) =
        projectedBlockOrigin g T U Y + T.proj (blockOffset g i.1) := by
    rcases i with ⟨h | h, j⟩ <;>
      simp [jointSite, blockSelect, blockOffset, Periods.siteOf, projectedBlockOrigin, map_add]
  rw [he i, he j]
  refine (dist_le_offset_sub T _ _ _).trans ?_
  have hb (v : BlockLeg g) : euclNorm (blockOffset g v) ≤ B :=
    Finset.single_le_sum (fun v _ => euclNorm_nonneg (blockOffset g v)) (Finset.mem_univ v)
  have hs := euclNorm_add_le (blockOffset g j.1) (-blockOffset g i.1)
  rw [← sub_eq_add_neg, euclNorm_neg] at hs
  linarith only [hs, hb i.1, hb j.1]

end

end SigmaModel.SpinActionExpansion
