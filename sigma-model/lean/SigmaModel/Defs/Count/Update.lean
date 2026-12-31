module

public import SigmaModel.Defs.Count.Remainder
public import SigmaModel.Defs.Count.Tower
public import SigmaModel.Defs.Step.Restore

/-!
# The normalized step of x.s16.remainders and l.count.contract
(L6961–L6976, L7005–L7040)

Only the old observation strength is passed to the sampling law. The complex output strength
enters through the kinetic term and the integer powers of the next polynomial prefactors.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- The three outputs of restoration in L7005–L7028. The volume is measured per output site
with incoming volume zero. -/
structure CountStepResult (n : ℕ) (G : Type) where
  strength : ℂ
  volume : ℂ
  remainder : CountRemainder n G

/-- One rule for coefficient lists, at the real data and grids of `StepData`. -/
abbrev CountUpdate (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] :=
  StepData → Periods G → Periods G' → CountRemainder n G → CountStepResult n G'

/-- The restored density with the shared complex strength form (L7017–L7028). -/
noncomputable def CountStepResult.density {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (o : CountStepResult n G) (T : Periods G) (X : StepData) (a : PolyCoef)
    (q : Config G n) : ℂ :=
  T.strengthForm X.S (X.lvl + 1) X.sym o.strength X.u' a o.volume
    o.remainder.smooth o.remainder.cover q

/-- The specialization of the common scales and formal data to an exponential step. -/
noncomputable def CountTower.stepData {n : ℕ} (T : CountTower) (𝒞 : StepClass)
    (s : StepScales n) (i : ℕ) (b W Kc : ℝ) : StepData :=
  T.formal.stepData 𝒞.d 𝒞.R T.root W Kc s i b

/-- A single rule for all finite quotients at the same real step data. -/
abbrev CountUpdateAll (n : ℕ) :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'], CountUpdate n G G'

/-- Restore the coefficients by the literal Step formulas. The rule supplies a split of
the torus families into folded and period lists. Every scalar, the bulk lists, and the
sums of the torus lists are determined by `restoration` and `nextBulk` (L7005–L7028). -/
def CountUpdateAll.UsesRestoration {n : ℕ} (A : CountUpdateAll n) {e v : Amb n}
    (h : IsFrame e v) : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (X : StepData)
    (U : Periods G) (U' : Periods G') (a : CountRemainder n G),
    let Y := X.onTorus U U' a.smooth a.cover
    let R := X.restoration a.bulk h
    let D := X.nextBulk a.bulk h
    let out := A G G' X U U' a
    out.strength = R.strength ∧ out.volume = D.vol ∧
      out.remainder.bulkSmooth = D.smooth ∧ out.remainder.bulkCover = D.cover ∧
      out.remainder.smooth = R.smoothOn U' Y.smoothOut ∧
      out.remainder.cover = R.coverOn U' Y.smoothOut Y.coverOut

/-- The strength and volume depend only on the plane lists (L6944). -/
theorem CountUpdateAll.UsesRestoration.bulk_eq {n : ℕ} {A : CountUpdateAll n} {e v : Amb n}
    {h : IsFrame e v} (hA : A.UsesRestoration h)
    {G G' J J' : Type} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup J] [AddCommGroup J']
    (X : StepData) (U : Periods G) (U' : Periods G') (V : Periods J) (V' : Periods J')
    (a : CountRemainder n G) (b : CountRemainder n J) (hab : a.bulk = b.bulk) :
    let p := A G G' X U U' a
    let q := A J J' X V V' b
    p.strength = q.strength ∧ p.volume = q.volume ∧
      p.remainder.bulkSmooth = q.remainder.bulkSmooth ∧
      p.remainder.bulkCover = q.remainder.bulkCover := by
  obtain ⟨hp, hpvol, hps, hpc, _, _⟩ := hA G G' X U U' a
  obtain ⟨hq, hqvol, hqs, hqc, _, _⟩ := hA J J' X V V' b
  dsimp only
  rw [hp, hpvol, hps, hpc, hab, hq, hqvol, hqs, hqc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The paper separates folded terms and discrepancies (L6957); here the distance is the
maximum of the bulk norm and the norm of the whole torus list, with folded lists zero.
The linear contraction is used for the whole torus list, since `Contract` holds on the
plane and on all tori. -/
noncomputable def countRule {n : ℕ} {e v : Amb n} (h : IsFrame e v) : CountUpdateAll n :=
  fun _ _ _ _ X U U' a =>
    let Y := X.onTorus U U' a.smooth a.cover
    let R := X.restoration a.bulk h
    let D := X.nextBulk a.bulk h
    ⟨R.strength, D.vol, ⟨D.smooth, D.cover, 0, 0, R.smoothOn U' Y.smoothOut,
      R.coverOn U' Y.smoothOut Y.coverOut⟩⟩

theorem countRule_usesRestoration {n : ℕ} {e v : Amb n} (h : IsFrame e v) :
    (countRule h).UsesRestoration h :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, zero_add _, zero_add _⟩

end SigmaModel
