module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Proofs.Cost.Tuples.Geometry
import Mathlib.Tactic.Abel

/-! L6288–L6292: support and torus embedding of the translated angle tests. -/

public section

namespace SigmaModel.MassAngleMoments

open CostTuples

variable {n R ℓ : ℕ}

theorem mobSite_mem_square (o : Site R R) (d : MobOffset ℓ) :
    mobSite o d ∈ square o ℓ :=
  mem_square_coords.mpr ⟨_, d.1.isLt, _, d.2.isLt, rfl⟩

theorem centred_dependsOn {μ : MeasureTheory.Measure (Config (Site R R) n)}
    (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ) (o v : Site R R) :
    DependsOn (massAngleCentred μ y α o v ∘ ambient) (massAngleSupport o v ℓ) := by
  intro q q' h
  have h₁ : (fun d : MobOffset ℓ => ambient q (mobSite o d)) =
      (fun d : MobOffset ℓ => ambient q' (mobSite o d)) := by
    funext d
    exact congrArg Subtype.val (h _ (Finset.mem_union_left _ (mobSite_mem_square o d)))
  have h₂ : (fun d : MobOffset ℓ => ambient q (mobSite (o + v) d)) =
      (fun d : MobOffset ℓ => ambient q' (mobSite (o + v) d)) := by
    funext d
    exact congrArg Subtype.val (h _ (Finset.mem_union_right _ (mobSite_mem_square (o + v) d)))
  simp only [Function.comp_apply, massAngleCentred, massAngleRaw, h₁, h₂]

private theorem transverse_offset {o v x : Site R R} (hv : v.2 = 0)
    (hx : x ∈ massAngleSupport o v ℓ) :
    ∃ i : ℕ, i < ℓ ∧ x.2 = o.2 + (i : ZMod R) := by
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨_, _, i, hi, h⟩ := mem_square_coords.mp hx
    exact ⟨i, hi, congrArg Prod.snd h⟩
  · obtain ⟨_, _, i, hi, h⟩ := mem_square_coords.mp hx
    refine ⟨i, hi, ?_⟩
    simpa [squareCorner, hv] using congrArg Prod.snd h

theorem support_separated (o v : Site R R) (hv : v.2 = 0) (hR : 6 * ℓ ≤ R)
    {x y : Site R R} (hx : x ∈ massAngleSupport o v ℓ)
    (hy : y ∈ massAngleSupport (o + massAngleAcross ℓ) v ℓ) :
    ℓ ≤ (x.2 - y.2).valMinAbs.natAbs := by
  obtain ⟨i, hi, hxi⟩ := transverse_offset hv hx
  obtain ⟨k, hk, hyk⟩ := transverse_offset hv hy
  let d : ℤ := (i : ℤ) - 2 * (ℓ : ℤ) - (k : ℤ)
  have hd : d ≤ 0 := by dsimp [d]; omega
  have hda : d.natAbs = 2 * ℓ + k - i := by omega
  have hdR : d.natAbs ≤ R / 2 := by omega
  have hdcast : (d : ZMod R) = x.2 - y.2 := by
    rw [hxi, hyk]
    simp [d, massAngleAcross, Nat.cast_mul]
    abel
  have hm := ZMod.natAbs_min_of_le_div_two R d (x.2 - y.2).valMinAbs
    (hdcast.trans (ZMod.coe_valMinAbs _).symm) hdR
  omega

end SigmaModel.MassAngleMoments
