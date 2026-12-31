module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import SigmaModel.Proofs.FieldLimit.Patch.Geometry
public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! Local smooth direction tests and their transfer between periods, L7909 and L7954. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- The ambient direction map gives a continuous cell observable. -/
theorem direction_continuous {n L R k : ℕ} [NeZero L]
    {ρ : ℝ → ℝ} {c : ℝ} {S : ℕ → ℝ}
    (hs : Continuous (mobDirection (L := L) (n := n) ρ c S k))
    (z : Lattice) :
    Continuous (fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k z) := by
  unfold fieldDirection
  apply hs.comp
  exact continuous_pi fun x => continuous_subtype_val.comp (continuous_apply _)

/-- A common finite array is read before period reduction. -/
theorem read_direction {n L T k : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (z : Lattice)
    (a : Site 0 0) (d : ℕ)
    (hz : square (fieldCorner 0 0 (L ^ k) z) (L ^ k) ⊆ square a d)
    (q : Config (Site T T) n) :
    let e (x : MobOffset (L ^ k)) : square a d :=
      ⟨mobSite (fieldCorner 0 0 (L ^ k) z) x,
        hz (CostTuples.mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩)⟩
    mobDirection (L := L) ρ c S k (ambient (fun x =>
      q (toTorus T (e x).val))) = fieldDirection (L := L) ρ c S k z q := by
  intro e
  unfold fieldDirection
  congr 1
  have he : (fun x => q (toTorus T (e x).val)) = mobCellSpins (fieldCorner T T (L ^ k) z) q := by
    funext x
    unfold mobCellSpins
    congr 1
    apply Prod.ext
    · change ((((L ^ k : ℕ) : ℤ) * z 0 + ↑x.1.val : ℤ) : ZMod T) = _
      simp [mobSite, fieldCorner, Bg.reduceSite]
    · change ((((L ^ k : ℕ) : ℤ) * z 1 + ↑x.2.val : ℤ) : ZMod T) = _
      simp [mobSite, fieldCorner, Bg.reduceSite]
  rw [he]

/-- Transfer a two-cell chord as a common measurable scalar test. -/
theorem transfer_chord {n L R P k : ℕ} [NeZero L] [NeZero R] [NeZero P]
    {ρ : ℝ → ℝ} {c : ℝ} {S : ℕ → ℝ} {β p K D : ℝ}
    (hs : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    (hK : 0 ≤ K) (a : Site 0 0) (d : ℕ) (z z' : Lattice)
    (hz : square (fieldCorner 0 0 (L ^ k) z) (L ^ k) ⊆ square a d)
    (hz' : square (fieldCorner 0 0 (L ^ k) z') (L ^ k) ⊆ square a d)
    (hside : ∀ F : Config (square a d) n → ℝ, Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4*p))
        (torusLaw β P P n))
    (hc : eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k z' q) (ENNReal.ofReal (4*p))
      (torusLaw β P P n) ≤ ENNReal.ofReal D) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k z' q) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal (K*D) := by
  let e (w : Lattice) (hw : square (fieldCorner 0 0 (L ^ k) w) (L ^ k) ⊆ square a d)
      (x : MobOffset (L ^ k)) : square a d :=
    ⟨mobSite (fieldCorner 0 0 (L ^ k) w) x,
      hw (CostTuples.mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩)⟩
  let U (w : Lattice) (hw : square (fieldCorner 0 0 (L ^ k) w) (L ^ k) ⊆ square a d)
      (q : Config (square a d) n) :=
    mobDirection (L := L) ρ c S k (ambient (fun x => q (e w hw x)))
  let F (q : Config (square a d) n) := ‖U z hz q - U z' hz' q‖
  have hU (w) (hw) : Continuous (U w hw) :=
    hs.comp (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply _))
  have hF : Measurable F := ((hU z hz).sub (hU z' hz')).norm.measurable
  have hread (T : ℕ) [NeZero T] (pexp : ℝ) :
      eLpNorm (massRead (t := T) (w := T) Subtype.val F) (ENNReal.ofReal pexp)
        (torusLaw β T T n) =
      eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
        fieldDirection (L := L) ρ c S k z' q) (ENNReal.ofReal pexp)
        (torusLaw β T T n) := by
    change _ = eLpNorm (fieldDirection (L := L) ρ c S k z -
      fieldDirection (L := L) ρ c S k z') _ _
    rw [← eLpNorm_norm _ ((direction_continuous (R := T) hs z).sub
      (direction_continuous hs z')).aestronglyMeasurable]
    congr 1
    funext q
    unfold massRead F U
    have h₁ := read_direction ρ c S z a d hz q
    have h₂ := read_direction ρ c S z' a d hz' q
    change mobDirection (L := L) ρ c S k (ambient (fun x => q (toTorus T (e z hz x)))) = _ at h₁
    change mobDirection (L := L) ρ c S k (ambient (fun x => q (toTorus T (e z' hz' x)))) = _ at h₂
    change ‖mobDirection (L := L) ρ c S k (ambient (fun x => q (toTorus T (e z hz x)))) -
      mobDirection (L := L) ρ c S k (ambient (fun x => q (toTorus T (e z' hz' x))))‖ = _
    rw [h₁, h₂]
    rfl
  have h := hside F hF
  rw [hread R p, hread P (4*p)] at h
  exact h.trans (by rw [ENNReal.ofReal_mul hK]; gcongr)

/-- Translating both cells preserves the distribution of their chord. -/
theorem chord_translate {n L R k : ℕ} [NeZero L] [NeZero R]
    {ρ : ℝ → ℝ} {c : ℝ} {S : ℕ → ℝ} {β : ℝ} (hn : 3 ≤ n)
    (hs : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    (p : ℝ≥0∞) (z z' o : Lattice) :
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k (o+z) q -
      fieldDirection (L := L) ρ c S k (o+z') q) p (torusLaw β R R n) =
    eLpNorm (fun q => fieldDirection (L := L) ρ c S k z q -
      fieldDirection (L := L) ρ c S k z' q) p (torusLaw β R R n) := by
  let T (q : Config (Site R R) n) := q ∘ Equiv.addLeft (fieldCorner R R (L ^ k) o)
  have hT := MobRadialBounds.torusLaw_translate (n := n) (by omega) β
    (fieldCorner R R (L ^ k) o)
  have he (z : Lattice) (q : Config (Site R R) n) :
      fieldDirection (L := L) ρ c S k (o+z) q =
        fieldDirection (L := L) ρ c S k z (T q) := by
    unfold fieldDirection
    congr 1
    have hread : mobCellSpins (s := L ^ k) (fieldCorner R R (L ^ k) (o+z)) q =
        mobCellSpins (fieldCorner R R (L ^ k) z) (T q) := by
      funext x
      unfold mobCellSpins T
      simp only [Function.comp_apply, Equiv.coe_addLeft, mobSite]
      congr 1
      ext <;> simp [fieldCorner, Bg.reduceSite] <;> ring
    rw [hread]
  simp_rw [he]
  change eLpNorm ((fieldDirection (L := L) ρ c S k z -
    fieldDirection (L := L) ρ c S k z') ∘ T) _ _ = _
  rw [← eLpNorm_map_measure ((direction_continuous hs z).sub
    (direction_continuous hs z')).aestronglyMeasurable hT.measurable.aemeasurable, hT.map_eq]
  rfl

end SigmaModel.FieldValueAnchor
