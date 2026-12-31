module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Translation-invariant operators on the lattice

Under the Fourier isometry, a bounded operator commuting with the lattice
translations is multiplication by a function on the dual torus
(Theorem E, paper line 5027).
-/

open Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology

namespace Phi44.Proofs.MobLim

variable {d : Type*} [Fintype d]

/-- Extract the measure parameter from an L² carrier. -/
public noncomputable abbrev lpMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (_ : Lp ℂ 2 μ) : Measure X := μ

/-- Probability Haar measure as used by the multivariate Fourier basis. -/
public noncomputable abbrev fourierHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  lpMeasure (mFourierLp 2 (0 : d → ℤ))

/-- The Fourier target space. -/
public noncomputable abbrev FourierL2 (d : Type*) [Fintype d] := Lp ℂ 2 (fourierHaar d)

/-- The Fourier isometry, using positive phase on the lattice point masses.
The choice of sign does not change the even symbols in Theorem E. -/
public noncomputable def latticeFourierIso :
    lp (fun _ : d → ℤ => ℂ) 2 ≃ₗᵢ[ℂ] FourierL2 d :=
  (mFourierBasis (d := d)).repr.symm

/-- The isometry sends point masses to the corresponding characters. -/
public theorem latticeFourierIso_single (i : d → ℤ) :
    latticeFourierIso (lp.single 2 i 1) = mFourierLp 2 i := by
  classical
  rw [latticeFourierIso, ← coe_mFourierBasis]
  exact HilbertBasis.repr_symm_single _ i

private theorem norm_character (i : d → ℤ) (p : UnitAddTorus d) :
    ‖mFourier i p‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem memLp_character_mul (i : d → ℤ) (u : FourierL2 d) :
    MemLp (fun p => mFourier i p * u p) 2 (fourierHaar d) := by
  refine (Lp.memLp u).of_le ((mFourier i).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_character, one_mul]

/-- In Fourier coordinates a lattice shift is multiplication by a character. -/
public noncomputable def characterMul (i : d → ℤ) : FourierL2 d →L[ℂ] FourierL2 d :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_character_mul i u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_character_mul i (u + v)).coeFn_toLp, Lp.coeFn_add u v,
          (memLp_character_mul i u).coeFn_toLp, (memLp_character_mul i v).coeFn_toLp,
          Lp.coeFn_add ((memLp_character_mul i u).toLp _) ((memLp_character_mul i v).toLp _)]
          with p huv hab hu hv hsum
        simp only [huv, hab, hsum, hu, hv, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_character_mul i (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
          (memLp_character_mul i u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_character_mul i u).toLp _)] with p hcu hsmul hu hmap
        simp only [RingHom.id_apply, hcu, hsmul, hu, hmap, Pi.smul_apply, smul_eq_mul,
          mul_left_comm] }
    1 fun u => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_character_mul i u).coeFn_toLp] with p hp
      change ‖(memLp_character_mul i u).toLp _ p‖ ≤ 1 * ‖u p‖
      rw [hp, norm_mul, norm_character]

/-- Pointwise description of multiplication by a character. -/
public theorem characterMul_ae (i : d → ℤ) (u : FourierL2 d) :
    characterMul i u =ᵐ[(fourierHaar d)] fun p => mFourier i p * u p :=
  (memLp_character_mul i u).coeFn_toLp

private theorem characterMul_basis (i j : d → ℤ) :
    characterMul i (mFourierLp 2 j) = mFourierLp 2 (i + j) := by
  apply Lp.ext
  filter_upwards [characterMul_ae i (mFourierLp 2 j), coeFn_mFourierLp 2 j,
    coeFn_mFourierLp 2 (i + j)] with p hp hj hij
  rw [hp, hj, hij, mFourier_add]

/-- The shift by a lattice site, acting on complex square-summable sequences. -/
public noncomputable def latticeShift (i : d → ℤ) :
    lp (fun _ : d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : d → ℤ => ℂ) 2 :=
  latticeFourierIso.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((characterMul i).comp latticeFourierIso.toLinearIsometry.toContinuousLinearMap)

/-- A shift sends the mass at j to the mass at i + j. -/
public theorem latticeShift_single (i j : d → ℤ) :
    latticeShift i (lp.single 2 j 1) = lp.single 2 (i + j) 1 := by
  apply (latticeFourierIso (d := d)).injective
  change latticeFourierIso (latticeFourierIso.symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change characterMul i (latticeFourierIso (lp.single 2 j 1)) = _
  rw [latticeFourierIso_single, latticeFourierIso_single, characterMul_basis]

private def multiplierAgreement (A : FourierL2 d →L[ℂ] FourierL2 d) (a : FourierL2 d) :
    Submodule ℂ (FourierL2 d) :=
  { carrier := {u | A u =ᵐ[fourierHaar d] fun p => a p * u p}
    zero_mem' := by
      change A 0 =ᵐ[fourierHaar d] fun p => a p * (0 : FourierL2 d) p
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (fourierHaar d)] with p hp
      simp only [hp, Pi.zero_apply, mul_zero]
    add_mem' := by
      intro u v hu hv
      change A u =ᵐ[fourierHaar d] (fun p => a p * u p) at hu
      change A v =ᵐ[fourierHaar d] (fun p => a p * v p) at hv
      change A (u + v) =ᵐ[fourierHaar d] fun p => a p * (u + v) p
      rw [map_add]
      filter_upwards [hu, hv, Lp.coeFn_add u v, Lp.coeFn_add (A u) (A v)] with p hp hq hr hs
      simp only [hs, hr, hp, hq, Pi.add_apply, mul_add]
    smul_mem' := by
      intro c u hu
      change A u =ᵐ[fourierHaar d] (fun p => a p * u p) at hu
      change A (c • u) =ᵐ[fourierHaar d] fun p => a p * (c • u) p
      rw [map_smul]
      filter_upwards [hu, Lp.coeFn_smul c u, Lp.coeFn_smul c (A u)] with p hp hq hr
      simp only [hr, hq, hp, Pi.smul_apply, smul_eq_mul, mul_left_comm] }

private theorem multiplierAgreement_closed
    (A : FourierL2 d →L[ℂ] FourierL2 d) (a : FourierL2 d) :
    IsClosed (multiplierAgreement A a : Set (FourierL2 d)) := by
  apply IsSeqClosed.isClosed
  intro v z hv hz
  obtain ⟨ns, hns, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have hAz := (A.continuous.tendsto z).comp (hz.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, hApoint⟩ := (tendstoInMeasure_of_tendsto_Lp hAz).exists_seq_tendsto_ae
  change A z =ᵐ[(fourierHaar d)] fun p => a p * z p
  have heq : ∀ᵐ p ∂((fourierHaar d) : Measure (UnitAddTorus d)), ∀ n : ℕ,
      A (v n) p = a p * v n p := ae_all_iff.2 hv
  filter_upwards [hpoint, hApoint, heq] with p hp hq hr
  have hp' := (tendsto_const_nhds (x := a p)).mul (hp.comp hms.tendsto_atTop)
  apply tendsto_nhds_unique hq
  exact hp'.congr (fun n => (hr (ns (ms n))).symm)

/-- A bounded operator commuting with all characters acts by a pointwise
multiplier. The multiplier is its image of the constant character. -/
public theorem character_commutant (A : FourierL2 d →L[ℂ] FourierL2 d)
    (hA : ∀ i u, A (characterMul i u) = characterMul i (A u)) (u : FourierL2 d) :
    A u =ᵐ[fourierHaar d] fun p => A (mFourierLp 2 0) p * u p := by
  let a := A (mFourierLp 2 0)
  let S := multiplierAgreement A a
  have hbasis : Set.range (mFourierLp (d := d) 2) ⊆ S := by
    rintro _ ⟨i, rfl⟩
    change A (mFourierLp 2 i) =ᵐ[(fourierHaar d)] fun p => a p * mFourierLp 2 i p
    have hi := hA i (mFourierLp 2 0)
    rw [characterMul_basis, add_zero] at hi
    rw [hi]
    filter_upwards [characterMul_ae i a, coeFn_mFourierLp 2 i] with p hp hq
    rw [hp, hq, mul_comm]
  have hspan := Submodule.span_le.2 hbasis
  have hall := Submodule.topologicalClosure_minimal _ hspan (multiplierAgreement_closed A a)
  rw [span_mFourierLp_closure_eq_top (by norm_num)] at hall
  exact hall Submodule.mem_top

/-- Translation invariance on counting ℓ² implies a Fourier multiplier
representation on Haar L². -/
public theorem translation_commutant
    (A : lp (fun _ : d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : d → ℤ => ℂ) 2)
    (hA : ∀ i u, A (latticeShift i u) = latticeShift i (A u)) :
    ∃ a : FourierL2 d, ∀ u,
      latticeFourierIso (A u) =ᵐ[(fourierHaar d)] fun p => a p * latticeFourierIso u p := by
  let B := latticeFourierIso.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp latticeFourierIso.symm.toLinearIsometry.toContinuousLinearMap)
  refine ⟨B (mFourierLp 2 0), fun u => ?_⟩
  have hB (i v) : B (characterMul i v) = characterMul i (B v) := by
    have h := congrArg latticeFourierIso (hA i (latticeFourierIso.symm v))
    simpa [B, latticeShift, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply] using h
  simpa [B, ContinuousLinearMap.comp_apply] using character_commutant B hB (latticeFourierIso u)

end Phi44.Proofs.MobLim
