module

public import SigmaModel.Proofs.Bg.Complex.Basic.TracePowers
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers
public import SigmaModel.Proofs.Reflection.Shifted.Trace
public import SigmaModel.Statements.Excess.Continuation

/-!
# CountShiftedPower

The normalized shifted trace in l.count.slope, L7163–L7184, and its positive
integer value at L7187. Square summability controls complex times with real part at least two.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

namespace CountShiftedPower

private noncomputable abbrev RowSpace (n w : ℕ) := Bg.OperatorL2 (productUnif (Fin w) n)

private theorem existsRowShift {n : ℕ} (hn : 0 < n) (w y : ℕ) :
    ∃ U : RowSpace n w →L[ℂ] RowSpace n w,
      (∀ f, U f =ᵐ[productUnif (Fin w) n] fun q => f (fun i => q (Bg.cycleNext^[y] i))) ∧
      ∀ f, ‖U f‖ = ‖f‖ := by
  have := isProbabilityMeasure_sphUnif hn
  let p : Equiv.Perm (Fin w) := Equiv.ofBijective _ (cycleNext_bijective w) ^ y
  have hp (i : Fin w) : p i = Bg.cycleNext^[y] i := by
    simp only [p, ← Equiv.Perm.iterate_eq_pow]
    rfl
  let σ : Config (Fin w) n ≃ᵐ Config (Fin w) n :=
    MeasurableEquiv.piCongrLeft (fun _ => Sph n) p.symm
  have hσ (q : Config (Fin w) n) : σ q = fun i => q (Bg.cycleNext^[y] i) := by
    funext i
    rw [← hp]
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin w => Sph n) p.symm q (p i)
    rwa [Equiv.symm_apply_apply] at h
  have hσm : MeasurePreserving σ (productUnif (Fin w) n) (productUnif (Fin w) n) :=
    measurePreserving_piCongrLeft (fun _ : Fin w => sphUnif n) p.symm
  let V : RowSpace n w →ₗᵢ[ℂ] RowSpace n w := Lp.compMeasurePreservingₗᵢ ℂ σ hσm
  refine ⟨V.toContinuousLinearMap, ?_, V.norm_map⟩
  intro f
  change Lp.compMeasurePreserving σ hσm f =ᵐ[_] _
  exact (Lp.coeFn_compMeasurePreserving f hσm).mono fun q hq => by
    simpa only [hσ, Function.comp_apply] using hq

variable {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)

private theorem weightBounds (i : D.Index) : 0 ≤ D.weight i ∧ D.weight i ≤ 1 :=
  ⟨div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le,
    (div_le_one D.norm_pos).2 (D.isEigenbasis i).1.2⟩

private theorem summableWeightSq : Summable (fun i => D.weight i ^ (2 : ℝ)) := by
  simpa only [Real.rpow_two, CountSpectrum.weight, div_pow] using
    D.summable_sq.div_const (‖D.operator‖ ^ 2)

private theorem totalWeight {a : ℝ} (ha : Summable (fun i => D.weight i ^ a)) :
    (∑' i, D.weight i ^ a) = 1 + D.excited a := by
  have h := ha.tsum_subtype_add_tsum_subtype_compl ({D.top} : Set D.Index)
  rw [← h]
  have htop : D.weight D.top = 1 := by
    rw [CountSpectrum.weight, D.top_eq, div_self D.norm_pos.ne']
  have hone : (∑' i : ({D.top} : Set D.Index), D.weight i.val ^ a) = 1 := by
    have := Set.uniqueSingleton D.top
    have hdefault : (default : ({D.top} : Set D.Index)).val = D.top :=
      (default : ({D.top} : Set D.Index)).property
    simp [hdefault, htop]
  rw [hone]
  rfl

private theorem shiftedTerm_eq_cpow (U : RowSpace n w →L[ℂ] RowSpace n w)
    {z : ℂ} (hz : z ≠ 0) (i : D.Index) :
    D.shiftedTerm U z i = (D.weight i : ℂ) ^ z * ⟪D.basis i, U (D.basis i)⟫_ℂ := by
  by_cases hi : D.weight i = 0
  · simp [CountSpectrum.shiftedTerm, Bg.TraceClass.complexWeight, hi, Complex.zero_cpow hz]
  · simp [CountSpectrum.shiftedTerm, Bg.TraceClass.complexWeight, hi]

private theorem shiftedPowerBounds (U : RowSpace n w →L[ℂ] RowSpace n w)
    (hU : ∀ f, ‖U f‖ = ‖f‖) :
    DifferentiableOn ℂ (D.shiftedPower U) {z | 2 < z.re} ∧
      ∀ z : ℂ, 2 ≤ z.re → Summable (fun i => ‖D.shiftedTerm U z i‖) ∧
        ‖D.shiftedPower U z‖ ≤ 1 + D.excited z.re := by
  let phase (i : D.Index) := ⟪D.basis i, U (D.basis i)⟫_ℂ
  have hphase (i : D.Index) : ‖phase i‖ ≤ 1 := by
    simpa only [phase, hU, D.basis.orthonormal.norm_eq_one, mul_one] using
      norm_inner_le_norm (𝕜 := ℂ) (D.basis i) (U (D.basis i))
  obtain ⟨hdiff, hbound⟩ := Bg.TracePowers.proof 2 D.weight phase (by norm_num)
    (weightBounds D) (summableWeightSq D) hphase
  have hne (z : ℂ) (hz : 2 ≤ z.re) : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  refine ⟨hdiff.congr ?_, ?_⟩
  · intro z hz
    exact tsum_congr (shiftedTerm_eq_cpow D U (hne z (le_of_lt hz)))
  · intro z hz
    obtain ⟨hs, habs, hle⟩ := hbound z hz
    rw [← totalWeight D hs]
    simpa only [CountSpectrum.shiftedPower, shiftedTerm_eq_cpow D U (hne z hz), phase]
      using And.intro habs hle

private theorem operatorPowDiagonal (t : ℕ) (i : D.Index) (x : RowSpace n w) :
    ⟪D.basis i, (D.operator ^ t) x⟫_ℂ =
      (D.eigenvalue i : ℂ) ^ t * ⟪D.basis i, x⟫_ℂ := by
  obtain ⟨P, hP⟩ := Bg.TraceSpectralPowers.proof _ D.operator _ D.basis D.eigenvalue
    D.isEigenbasis
  have hpow := (Bg.TracePowerLaws.proof _ D.operator _ D.basis D.eigenvalue P
    D.isEigenbasis hP).1 t
  have ht := hP t (Nat.cast_nonneg t)
  rw [← hpow, ← (P t).adjoint_inner_left, ht.1.isSelfAdjoint.adjoint_eq, ht.2 i]
  change ⟪((D.eigenvalue i ^ (t : ℝ) : ℝ) : ℂ) • D.basis i, x⟫_ℂ = _
  rw [inner_smul_left, Complex.conj_ofReal, Real.rpow_natCast, Complex.ofReal_pow]

private theorem shiftedPower_nat (U : RowSpace n w →L[ℂ] RowSpace n w)
    {t : ℕ} (ht : t ≠ 0) :
    D.shiftedPower U t = Bg.traceInBasis D.basis (D.operator ^ t * U) /
      (‖D.operator‖ : ℂ) ^ t := by
  have htc : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [CountSpectrum.shiftedPower, Bg.traceInBasis, ← tsum_div_const]
  refine tsum_congr fun i => ?_
  change D.shiftedTerm U t i =
    ⟪D.basis i, (D.operator ^ t) (U (D.basis i))⟫_ℂ / (‖D.operator‖ : ℂ) ^ t
  rw [shiftedTerm_eq_cpow D U htc, operatorPowDiagonal D, Complex.cpow_natCast,
    CountSpectrum.weight, Complex.ofReal_div, div_pow, div_mul_eq_mul_div]

end CountShiftedPower

open CountShiftedPower in
theorem CountShiftedPower.proof : CountShiftedPower.Stmt := by
  intro n hn β _ w y _ _ D
  have hn' : 0 < n := by omega
  obtain ⟨U, hU, hnorm⟩ := existsRowShift hn' w y
  obtain ⟨hdiff, hbound⟩ := shiftedPowerBounds D U hnorm
  refine ⟨U, hU, hdiff, hbound, ?_⟩
  intro t _ ht
  have htrace := (RowShiftedTrace.proof n hn' β t w y (by omega)
    D.operator D.represents U hU D.Index D.basis).2
  rw [shiftedPower_nat D U (t := t) (by omega), htrace]

end SigmaModel
