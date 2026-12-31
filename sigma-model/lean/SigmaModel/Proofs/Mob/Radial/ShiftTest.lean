module

public import SigmaModel.Proofs.Mob.Radial.Centered
public import SigmaModel.Proofs.Mob.Radial.Translation

/-!
# Translation of stable local tests
L5243–L5248. The original spin seminorm is preserved by translating the
centre and all labels together.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds MobRadialTranslation
open scoped ENNReal

/-- Reindex the ambient product along a translation of the lifted window. -/
@[expose] noncomputable def shiftRead {n : ℕ} (o z : Lattice) (r : ℕ) :
    (spinWindow (o+z) r → Amb n) →L[ℝ] (spinWindow o r → Amb n) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (windowShift o z r y)

private theorem shiftGood {n : ℕ} (o z : Lattice) (r : ℕ) {b a : ℝ}
    (q : Config (spinWindow (o+z) r) n) (hq : spinGood b a q) :
    spinGood b a (fun y => q (windowShift o z r y)) := by
  intro e he
  exact hq (windowShift o z r e.1, windowShift o z r e.2) ((bonds_up o z r e).2 he)

private theorem shiftVelocity {n : ℕ} (o z : Lattice) (r : ℕ) {b : ℝ}
    (Y : spinWindow o r) (q : Config (spinWindow (o+z) r) n)
    (u : spinWindow (o+z) r → Amb n)
    (hu : SpinVelocity (windowShift o z r Y) b q u) :
    SpinVelocity Y b (fun y => q (windowShift o z r y)) (shiftRead o z r u) := by
  intro y
  obtain ⟨h₁,h₂⟩ := hu (windowShift o z r y)
  exact ⟨h₁, by simpa [shiftRead, windowShift] using h₂⟩

private theorem shiftSize {n : ℕ} (o z : Lattice) (r : ℕ) (b J : ℝ)
    (Y : spinWindow o r) (q : Config (spinWindow (o+z) r) n) :
    spinSize Y b J (fun y => q (windowShift o z r y)) =
      spinSize (windowShift o z r Y) b J q := by
  unfold spinSize
  congr 1
  let e : {y : spinWindow o r // y ≠ Y} ≃
      {y : spinWindow (o+z) r // y ≠ windowShift o z r Y} :=
    (windowShift o z r).subtypeEquiv fun _ => by simp
  rw [← e.iSup_comp]
  congr 1
  funext y
  have he (y : {y : spinWindow o r // y ≠ Y}) :
      (e y).1 = windowShift o z r y.1 := rfl
  rw [he]
  simp [windowShift]

private theorem shiftNear {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o z : Lattice) (r : ℕ) {b : ℝ}
    (F : (spinWindow o r → Amb n) → E) (hF : SpinTestNear b F) :
    SpinTestNear b (F ∘ shiftRead o z r) := by
  obtain ⟨U, hU, hdiff, hmem⟩ := hF
  refine ⟨(shiftRead o z r) ⁻¹' U, hU.preimage (shiftRead o z r).continuous,
    hdiff.comp (shiftRead o z r).contDiff.contDiffOn (fun _ h => h), ?_⟩
  intro q hq
  exact hmem _ (shiftGood o z r q hq)

/-- The fixed-centre seminorm does not increase when all sites are translated. -/
theorem shiftSemi {n m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o z : Lattice) (r : ℕ) (b J : ℝ) (Y : spinWindow o r)
    (F : (spinWindow o r → Amb n) → E) (hF : SpinTestNear b F) :
    spinSemi (windowShift o z r Y) b J m (F ∘ shiftRead o z r) ≤ spinSemi Y b J m F := by
  apply seminorm_le_of_pointwise
  intro q hq u hu
  have hgood := shiftGood o z r q hq
  have hdiff := diff_at_good hF hgood
  have hd : shiftRead o z r (ambientConfig q) =
      ambientConfig (fun y => q (windowShift o z r y)) := rfl
  rw [fderiv_comp _ (hd.symm ▸ hdiff) (shiftRead o z r).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hd, ← shiftSize o z r b J Y q]
  exact semi_read Y b J F _ hgood _ (shiftVelocity o z r Y q u hu)

/-- Translate the full centered continuation without increasing either seminorm. -/
noncomputable def CenteredTest.shift {n l : ℕ} {o : Lattice} {r : ℕ} {b J d : ℝ}
    (hn : 2 ≤ n) (Y : spinWindow o r) (F : CenteredTest (n := n) (l := l) Y b J d)
    (z : Lattice) : CenteredTest (n := n) (l := l) (windowShift o z r Y) b J d where
  val := F.val ∘ shiftRead o z r
  near := shiftNear o z r F.val F.near
  equiv := ⟨fun q => F.equiv.1 (fun y => q (windowShift o z r y)),
    fun g q => F.equiv.2 g (fun y => q (windowShift o z r y))⟩
  aligned := fun e => F.aligned e
  full := (shiftSemi o z r b J Y F.val F.near).trans F.full
  parallel := by
    have h : spinParallel (windowShift o z r Y) (F.val ∘ shiftRead o z r) =
        spinParallel Y F.val ∘ shiftRead o z r := rfl
    rw [h]
    exact (shiftSemi o z r b J Y _ (spinParallel_near hn Y F.val F.near)).trans F.parallel

theorem CenteredTest.shift_val {n l : ℕ} {o : Lattice} {r : ℕ} {b J d : ℝ}
    (hn : 2 ≤ n) (Y : spinWindow o r) (F : CenteredTest (n := n) (l := l) Y b J d)
    (z : Lattice) :
    (F.shift hn Y z).val = F.val ∘ shiftRead o z r := by
  rfl

end SigmaModel.MobRadialBounds
