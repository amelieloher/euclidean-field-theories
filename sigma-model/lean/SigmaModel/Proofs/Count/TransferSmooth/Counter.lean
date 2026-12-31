module

public import SigmaModel.Proofs.Count.TransferSmooth.AffineFold
public import SigmaModel.Proofs.Count.TransferSmooth.FoldBudget

/-! # Continuity of the literal counterterm fold (L7005–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {n : ℕ}

@[expose] noncomputable def shiftedEnergy (R : Restoration ℂ n) : TermFamily ℂ n Lattice :=
  fun Y P E q => R.shift * R.energyRaw Y P E q

private theorem affine_smooth {R : Restoration ℂ n} {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    {F : TermFamily ℂ n Lattice} (hF : F.IsLocal Periods.plane r R.u)
    (μ : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ContDiffAt ℝ 2 (fun t : ℝ => F Y P E (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0 := by
  have hq : ∀ e ∈ E, ‖Periods.plane.diff (fun _ => tilt R.frame 0) e‖ < 4 * R.u := by
    intro e _
    simp [Periods.diff]
    positivity
  exact (RawBulkTests.angleLine_contDiffAt R.frame _ (hF.smooth Y P E _ hq 1)).of_le
    (by exact_mod_cast hr)

private theorem energy_aligned (R : Restoration ℂ n) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) : R.testValue (R.energyRaw Y P E) = 0 := by
  unfold Restoration.testValue Restoration.energyRaw
  simp [Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart,
    Restoration.turned, Periods.diff]

private theorem correction_sub {R : Restoration ℂ n} {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    {F H : TermFamily ℂ n Lattice} (hF : F.IsLocal Periods.plane r R.u)
    (hH : H.IsLocal Periods.plane r R.u) :
    affineCorrection R (F - H) = affineCorrection R F - affineCorrection R H := by
  funext Y P E q
  have h (μ : Fin 2) : R.testSlope μ Y (F Y P E - H Y P E) =
      R.testSlope μ Y (F Y P E) - R.testSlope μ Y (H Y P E) :=
    iteratedDeriv_sub (affine_smooth hr hu hF μ Y P E) (affine_smooth hr hu hH μ Y P E)
  simp only [affineCorrection, Pi.sub_apply, Restoration.testValue, h,
    Finset.sum_sub_distrib, sub_mul]
  abel_nf

/-- Express the counterterm using the affine correction of the raw family after subtracting
the shifted energy. All terms are on their original graph keys. -/
theorem counter_eq {R : Restoration ℂ n} {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    (hF : R.raw.IsLocal Periods.plane r R.u) (hE : R.energyRaw.IsLocal Periods.plane r R.u) :
    R.counter = affineCorrection R (R.raw - shiftedEnergy R) +
      shiftedEnergy R + R.polyRaw R.strength := by
  have hL : (shiftedEnergy R).IsLocal Periods.plane r R.u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Y P E h
      apply hE.supp Y P E
      intro he
      apply h
      funext q
      simp [shiftedEnergy, he]
    · intro Y P E q q' hq
      exact congrArg (R.shift * ·) (hE.isLocal Y P E hq)
    · intro Y P E g q
      exact congrArg (R.shift * ·) (hE.invariant Y P E g q)
    · intro Y P E q hq m Z
      exact contDiffAt_const.mul (hE.smooth Y P E q hq m Z)
  rw [correction_sub hr hu hF hL]
  funext Y P E q
  have hv : R.testValue (shiftedEnergy R Y P E) = 0 := by
    change R.shift * R.testValue (R.energyRaw Y P E) = 0
    rw [energy_aligned, mul_zero]
  have hs (μ : Fin 2) :
      R.testSlope μ Y (shiftedEnergy R Y P E) =
        R.shift * R.testSlope μ Y (R.energyRaw Y P E) := by
    unfold Restoration.testSlope shiftedEnergy
    exact iteratedDeriv_const_mul _ (affine_smooth hr hu hE μ Y P E)
  simp only [affineCorrection, Pi.sub_apply, Pi.add_apply, Restoration.counter,
    Restoration.slopeRest, hv, hs, sub_mul, Finset.sum_sub_distrib, shiftedEnergy,
    Fin.sum_univ_two]
  let a₀ : ℂ := axisSquare 0 Y q
  let a₁ : ℂ := axisSquare 1 Y q
  let c := R.testValue (R.raw Y P E)
  let f₀ := R.testSlope 0 Y (R.raw Y P E)
  let f₁ := R.testSlope 1 Y (R.raw Y P E)
  let e₀ := R.testSlope 0 Y (R.energyRaw Y P E)
  let e₁ := R.testSlope 1 Y (R.energyRaw Y P E)
  let v := R.shift * R.energyRaw Y P E q
  let P' := R.polyRaw R.strength Y P E q
  change c + ((f₀*a₀ + f₁*a₁) - (R.shift*e₀*a₀ + R.shift*e₁*a₁)) + v + P' =
    c + (f₀*a₀ + f₁*a₁) - (0 + (R.shift*e₀*a₀ + R.shift*e₁*a₁)) + v + P'
  ring

/-- Data needed for the literal counterterms at one step. -/
structure CounterRegular (R : Restoration ℂ n) (r : ℕ) (p : ℝ) where
  rawN : ℝ
  energyN : ℝ
  polyN : ℝ
  raw : R.raw.IsRegular Periods.plane r R.M R.u p rawN
  energy : R.energyRaw.IsRegular Periods.plane r R.M R.u p energyN
  poly : (R.polyRaw R.strength).IsRegular Periods.plane r R.M R.u p polyN

private theorem counter_fold_helper {G : Type} [AddCommGroup G] [Nonempty (Sph n)]
    (T : Periods G) (R : Restoration ℂ n) {r : ℕ} {p C N₁ N₂ N₃ : ℝ}
    (hu : 0 < R.u) (hp : 0 ≤ p)
    {F E P : TermFamily ℂ n Lattice}
    (hF : FoldBudget T (affineCorrection R F) r R.M R.u p (C * N₁))
    (hE : E.IsRegular Periods.plane r R.M R.u p N₂)
    (hP : P.IsRegular Periods.plane r R.M R.u p N₃) :
    FoldBudget T (affineCorrection R F + E + P) r R.M R.u p (C*N₁+N₂+N₃) :=
  (hF.add hu (FoldBudget.of_regular hu hp hE)).add hu (FoldBudget.of_regular hu hp hP)

/-- A common affine bound controls each counter family and its small data difference. -/
theorem counter_fold_difference (n r : ℕ) (u : ℝ) (hu : 0 < u) (hr : 2 ≤ r)
    [Nonempty (Sph n)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G)
      (R S : Restoration ℂ n) (p : ℝ), 0 ≤ p → R.u = u → S.u = u → R.M = S.M →
      (∀ f, R.testValue f = S.testValue f) →
      (∀ μ Y f, R.testSlope μ Y f = S.testSlope μ Y f) →
      CounterRegular R r p → CounterRegular S r p →
      ∀ (A B D : ℝ),
      (R.raw - S.raw).NormLe Periods.plane r R.M u p A →
      (shiftedEnergy R - shiftedEnergy S).NormLe Periods.plane r R.M u p B →
      (R.polyRaw R.strength - S.polyRaw S.strength).NormLe Periods.plane r R.M u p D →
      (∃ N, FoldBudget T R.counter r R.M u p N) ∧
      (∃ N, FoldBudget T S.counter r R.M u p N) ∧
      FoldBudget T (R.counter - S.counter) r R.M u p (C*(A+B)+B+D) := by
  obtain ⟨C,hC,hAff⟩ := foldAffine_budget n r u hu hr
  refine ⟨C,hC,?_⟩
  intro G _ T R S p hp hRu hSu hM hval hsl hR hS A B D hA hB hD
  have hRu' : 0 < R.u := by rwa [hRu]
  have hSu' : 0 < S.u := by rwa [hSu]
  have hER := regular_mul hR.energy R.shift
  have hES := regular_mul hS.energy S.shift
  have hZR := regular_sub hR.raw hER
  have hZS := regular_sub hS.raw hES
  have hZRl := ((TermFamily.isRegular_iff _).mp hZR).2.1
  have hZSl := ((TermFamily.isRegular_iff _).mp hZS).2.1
  have hR_eq := counter_eq hr hRu' ((TermFamily.isRegular_iff _).mp hR.raw).2.1
    ((TermFamily.isRegular_iff _).mp hR.energy).2.1
  have hS_eq := counter_eq hr hSu' ((TermFamily.isRegular_iff _).mp hS.raw).2.1
    ((TermFamily.isRegular_iff _).mp hS.energy).2.1
  let liftAff := fun R' F' N' hu' hM' hL' hB' =>
    hAff T R' F' p N' hu' hM' hp hL' hB'
  have hfoldR := liftAff R _ _ hRu hZR.scale_pos hZRl hZR.bound
  have hfoldS := liftAff S _ _ hSu hZS.scale_pos hZSl hZS.bound
  have hFR : FoldBudget T (affineCorrection R (R.raw - shiftedEnergy R)) r R.M R.u p
      (C * (hR.rawN + ‖R.shift‖ * hR.energyN)) :=
    ⟨fun Y P E q _ => hfoldR.1 Y P E q, fun Y P E q _ m Z => hfoldR.2.1 Y P E q m Z,
      hfoldR.2.2⟩
  have hFS : FoldBudget T (affineCorrection S (S.raw - shiftedEnergy S)) r S.M S.u p
      (C * (hS.rawN + ‖S.shift‖ * hS.energyN)) :=
    ⟨fun Y P E q _ => hfoldS.1 Y P E q, fun Y P E q _ m Z => hfoldS.2.1 Y P E q m Z,
      hfoldS.2.2⟩
  have fbR := counter_fold_helper T R hRu' hp hFR hER hR.poly
  have fbS := counter_fold_helper T S hSu' hp hFS hES hS.poly
  change FoldBudget T (affineCorrection R (R.raw-shiftedEnergy R) +
    shiftedEnergy R + R.polyRaw R.strength) _ _ _ _ _ at fbR
  change FoldBudget T (affineCorrection S (S.raw-shiftedEnergy S) +
    shiftedEnergy S + S.polyRaw S.strength) _ _ _ _ _ at fbS
  rw [← hR_eq, hRu] at fbR
  rw [← hS_eq, ← hM, hSu] at fbS
  refine ⟨⟨_, fbR⟩, ⟨_, fbS⟩, ?_⟩
  let Z := (R.raw - S.raw) - (shiftedEnergy R - shiftedEnergy S)
  have hRloc := ((TermFamily.isRegular_iff _).mp hR.raw).2.1
  have hSloc := ((TermFamily.isRegular_iff _).mp hS.raw).2.1
  have hERloc := ((TermFamily.isRegular_iff _).mp hER).2.1
  have hESloc := ((TermFamily.isRegular_iff _).mp hES).2.1
  have hPL := ((TermFamily.isRegular_iff _).mp hR.poly).2.1
  have hQL := ((TermFamily.isRegular_iff _).mp hS.poly).2.1
  rw [hRu] at hRloc hERloc hPL
  rw [hSu] at hSloc hESloc hQL
  have hrawLoc := local_sub hRloc hSloc
  have henergyLoc := local_sub hERloc hESloc
  have hpolyLoc := local_sub hPL hQL
  have hZloc := local_sub hrawLoc henergyLoc
  have hZb := hA.sub_of_smooth hB hrawLoc.smooth henergyLoc.smooth
  have hCf : affineCorrection R (R.raw-shiftedEnergy R) -
      affineCorrection S (S.raw-shiftedEnergy S) = affineCorrection R Z := by
    have he : affineCorrection S (S.raw-shiftedEnergy S) =
        affineCorrection R (S.raw-shiftedEnergy S) := by
      funext Y P E q
      simp only [affineCorrection, ← hval, ← hsl]
    have hL₁ : (R.raw - shiftedEnergy R).IsLocal Periods.plane r R.u := hZRl
    have hL₂ : (S.raw - shiftedEnergy S).IsLocal Periods.plane r R.u := by
      rw [hRu, ← hSu]; exact hZSl
    rw [he, ← correction_sub hr hRu' hL₁ hL₂]
    congr 1
    dsimp [Z]
    abel
  have heq : R.counter - S.counter = affineCorrection R Z +
      (shiftedEnergy R - shiftedEnergy S) + (R.polyRaw R.strength - S.polyRaw S.strength) := by
    rw [hR_eq, hS_eq, ← hCf]
    abel
  have hF := hAff T R Z p (A+B) hRu hZR.scale_pos hp
    (by rwa [hRu]) (by rwa [hRu])
  have hE : (shiftedEnergy R - shiftedEnergy S).IsRegular Periods.plane r R.M u p B :=
    (TermFamily.isRegular_iff _).mpr ⟨hZR.scale_pos,henergyLoc,hB⟩
  have hP : (R.polyRaw R.strength - S.polyRaw S.strength).IsRegular Periods.plane r R.M u p D :=
    (TermFamily.isRegular_iff _).mpr ⟨hZR.scale_pos,hpolyLoc,hD⟩
  rw [heq]
  have hfa : FoldBudget T (affineCorrection R Z) r R.M R.u p (C*(A+B)) :=
    ⟨fun Y P E q _ => hF.1 Y P E q, fun Y P E q _ m A => hF.2.1 Y P E q m A, hF.2.2⟩
  rw [hRu] at hfa
  exact (hfa.add hu (FoldBudget.of_regular hu hp hE)).add hu (FoldBudget.of_regular hu hp hP)

end SigmaModel.CountTransfer

