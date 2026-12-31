module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Step.DiskReality.ComplexClosure

/-! Reality of the affine tests, counterterms and mask changes (RestoredDiskReality,
L2116–L2137, L7005–L7030). -/

public section

namespace SigmaModel.DiskReality

variable {n : ℕ} {G : Type} [AddCommGroup G]

private theorem foldTerms_fixed (T : Periods G) (F : TermFamily ℂ n Lattice)
    (h : ∀ o P E V, (starRingEnd ℂ) (F o P E V) = F o P E V)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    (starRingEnd ℂ) (T.foldTerms F o P E V) = T.foldTerms F o P E V := by
  simp [Periods.foldTerms, Complex.conj_tsum, h]

private theorem foldChanges_fixed (T : Periods G) (F : ChangeFamily ℂ n Lattice)
    (h : ∀ o P V, (starRingEnd ℂ) (F o P V) = F o P V)
    (o : G) (P : Finset G) (V : Config G n) :
    (starRingEnd ℂ) (T.foldChanges F o P V) = T.foldChanges F o P V := by
  simp [Periods.foldChanges, Complex.conj_tsum, h]

private theorem gather_fixed (T : Periods G) (M : ℕ) (F : TermFamily ℂ n G)
    (h : ∀ o P E V, (starRingEnd ℂ) (F o P E V) = F o P E V)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    (starRingEnd ℂ) (F.gather T M o P E V) = F.gather T M o P E V := by
  classical
  unfold TermFamily.gather
  split
  · split <;> simp [map_sum, h]
  · exact h o P E V

private theorem short_fixed (T : Periods G) (u : ℝ) (E : Finset (EdgeOf G))
    (V : Config G n) :
    (starRingEnd ℂ) (T.short u E V) = T.short u E V := by
  classical
  unfold Periods.short
  split <;> simp

private theorem gatherChange_fixed (T : Periods G) (M : ℕ) (u : ℝ) (F : TermFamily ℂ n G)
    (h : ∀ o P E V, (starRingEnd ℂ) (F o P E V) = F o P E V)
    (o : G) (P : Finset G) (V : Config G n) :
    (starRingEnd ℂ) (F.gatherChange T M u o P V) = F.gatherChange T M u o P V := by
  classical
  unfold TermFamily.gatherChange
  split <;> simp [map_sum, short_fixed, h]

omit [AddCommGroup G] in
private theorem joinCover_fixed {I : Type} (K : WeightFamily ℂ n G)
    (supp : I → Finset G) (D : I → Config G n → ℂ)
    (hK : ∀ P E V, (starRingEnd ℂ) (K P E V) = K P E V)
    (hD : ∀ i V, (starRingEnd ℂ) (D i V) = D i V)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) :
    (starRingEnd ℂ) (joinCover K supp D P J V) = joinCover K supp D P J V := by
  classical
  unfold joinCover
  rw [Complex.conj_tsum]
  congr 1
  funext E
  unfold joinCoverSummand
  split
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro x _
    cases x <;> simp [conj_normedExp, hD, hK]
  · simp

variable (R : Restoration ℂ n)

private theorem value_fixed {f : Config Lattice n → ℂ}
    (hf : ∀ V, (starRingEnd ℂ) (f V) = f V) :
    (starRingEnd ℂ) (R.testValue f) = R.testValue f := hf _

private theorem slope_fixed {f : Config Lattice n → ℂ}
    (hf : ∀ V, (starRingEnd ℂ) (f V) = f V) (μ : Fin 2) (Y : Lattice) :
    (starRingEnd ℂ) (R.testSlope μ Y f) = R.testSlope μ Y f := by
  unfold Restoration.testSlope
  exact iteratedDeriv_conj_fixed (fun t => hf _) 2 0

variable (hR : ∀ o P E V, (starRingEnd ℂ) (R.raw o P E V) = R.raw o P E V)

include hR

private theorem shift_fixed : (starRingEnd ℂ) R.shift = R.shift := by
  simp [Restoration.shift, Complex.conj_tsum, slope_fixed R (hR _ _ _)]

theorem strength_fixed : (starRingEnd ℂ) R.strength = R.strength := by
  simp [Restoration.strength, shift_fixed R hR]

private theorem scalar_fixed : (starRingEnd ℂ) R.scalar = R.scalar := by
  simp [Restoration.scalar, Complex.conj_tsum, value_fixed R (hR _ _ _)]

omit hR in
private theorem energy_fixed (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    (starRingEnd ℂ) (R.energyRaw o P E V) = R.energyRaw o P E V := by
  exact Complex.conj_ofReal _

omit hR in
private theorem poly_fixed {B : ℂ} (hB : (starRingEnd ℂ) B = B)
    (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    (starRingEnd ℂ) (R.polyRaw B o P E V) = R.polyRaw B o P E V := by
  simp [Restoration.polyRaw, map_sum, hB]

private theorem slopeRest_fixed (μ : Fin 2) (o : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) :
    (starRingEnd ℂ) (R.slopeRest μ o P E) = R.slopeRest μ o P E := by
  simp [Restoration.slopeRest, slope_fixed R (hR _ _ _), shift_fixed R hR,
    slope_fixed R (energy_fixed R _ _ _)]

private theorem counter_fixed (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    (starRingEnd ℂ) (R.counter o P E V) = R.counter o P E V := by
  simp [Restoration.counter, value_fixed R (hR _ _ _),
    slopeRest_fixed R hR, shift_fixed R hR, energy_fixed R, poly_fixed R (strength_fixed R hR)]

variable (T : Periods G) (F : TermFamily ℂ n G)
    (hF : ∀ o P E V, (starRingEnd ℂ) (F o P E V) = F o P E V)

include hF

private theorem difference_fixed (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (V : Config G n) :
    (starRingEnd ℂ) ((F - T.foldTerms R.counter) o P E V) =
      (F - T.foldTerms R.counter) o P E V := by
  simp [Pi.sub_apply, hF, foldTerms_fixed T R.counter (counter_fixed R hR)]

theorem smoothOn_fixed (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    (starRingEnd ℂ) (R.smoothOn T F o P E V) = R.smoothOn T F o P E V :=
  gather_fixed T R.M _ (difference_fixed R hR T F hF) o P E V

omit hR hF in
private theorem energyChange_fixed (o : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    (starRingEnd ℂ) (R.energyChange o P V) = R.energyChange o P V := by
  exact Complex.conj_ofReal _

omit hF in
private theorem restChange_fixed (o : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    (starRingEnd ℂ) (R.restChange o P V) = R.restChange o P V := by
  simp [Restoration.restChange, Complex.conj_tsum, value_fixed R (hR _ _ _),
    slopeRest_fixed R hR, short_fixed, shift_fixed R hR, energyChange_fixed R]

private theorem changeOn_fixed (P : Finset G) (V : Config G n) :
    (starRingEnd ℂ) (R.changeOn T F P V) = R.changeOn T F P V := by
  simp [Restoration.changeOn, map_sum,
    gatherChange_fixed T R.M R.u _ (difference_fixed R hR T F hF),
    foldChanges_fixed T R.restChange (restChange_fixed R hR)]

theorem coverOn_fixed (K : WeightFamily ℂ n G)
    (hK : ∀ P E V, (starRingEnd ℂ) (K P E V) = K P E V)
    (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    (starRingEnd ℂ) (R.coverOn T F K P E V) = R.coverOn T F K P E V :=
  joinCover_fixed K _ _ hK (fun i V => changeOn_fixed R hR T F hF i.1 V) P E V

omit hF in
theorem bulk_fixed {vol : ℂ} (hv : (starRingEnd ℂ) vol = vol)
    (K : WeightFamily ℂ n Lattice)
    (hK : ∀ P E V, (starRingEnd ℂ) (K P E V) = K P E V) :
    (starRingEnd ℂ) (R.bulk vol K).vol = (R.bulk vol K).vol ∧
    (∀ o P E V, (starRingEnd ℂ) ((R.bulk vol K).smooth o P E V) =
      (R.bulk vol K).smooth o P E V) ∧
    (∀ P E V, (starRingEnd ℂ) ((R.bulk vol K).cover P E V) = (R.bulk vol K).cover P E V) := by
  refine ⟨?_, smoothOn_fixed R hR Periods.plane R.raw hR,
    coverOn_fixed R hR Periods.plane R.raw hR K hK⟩
  simp [Restoration.bulk, hv, scalar_fixed R hR]

end SigmaModel.DiskReality
