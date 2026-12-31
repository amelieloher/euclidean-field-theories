module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.HsInv.EllipticRegularity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth representatives for forced Helffer–Sjöstrand equations

Test each component separately, then absorb the smooth Gibbs density into
the unknown to apply local elliptic regularity for the very weak system.
The weak formulation and change of coordinates extend
`Phi44.Proofs.S7b.Transfer.Regularity` to nonconstant smooth forcing.
-/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs.SmoothContCont

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private noncomputable def tensorEntry (W : (X → ℝ) → ℝ) (I J : Fin k → X)
    (y : X → ℝ) : ℝ :=
  ∑ j, ∑ x, if Function.update J j x = I then sitePartial (J j) (sitePartial x W) y else 0

private theorem tensorEntry_smooth {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (I J : Fin k → X) :
    ContDiff ℝ ∞ (tensorEntry W I J) := by
  unfold tensorEntry
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro x _
  by_cases h : Function.update J j x = I
  · simpa only [h, ite_true] using contDiff_sitePartial (J j) (contDiff_sitePartial x hW)
  · simpa only [h, ite_false] using (contDiff_const : ContDiff ℝ ∞ fun _ : X → ℝ => (0 : ℝ))

private theorem hs_single_weak {W : (X → ℝ) → ℝ} {u : (X → ℝ) → (Fin k → X) → ℝ} {F : (X → ℝ) → (Fin k → X) → ℝ}
    (hweak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W =
        ∫ y, ∑ I, F y I * v y I ∂gibbsLaw W)
    (I : Fin k → X) {ψ : (X → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ y, u y I *
        (∑ x, (sitePartial x W y * sitePartial x ψ y - sitePartial x (sitePartial x ψ) y)) +
      ∑ J, u y J * (tensorEntry W I J y * ψ y) ∂gibbsLaw W) = ∫ y, F y I * ψ y ∂gibbsLaw W := by
  classical
  let v : (X → ℝ) → (Fin k → X) → ℝ := fun y => ψ y • Pi.single I 1
  have hv : ContDiff ℝ ∞ v := hψ.smul contDiff_const
  have hc : HasCompactSupport v :=
    hcψ.comp_left (g := fun a : ℝ => a • (Pi.single I 1 : (Fin k → X) → ℝ)) (zero_smul _ _)
  have he (J : Fin k → X) : (fun y => v y J) = if J = I then ψ else 0 := by
    funext y
    by_cases h : J = I
    · subst J
      simp [v]
    · simp [v, h]
  have hL (J : Fin k → X) (y : X → ℝ) :
      (∑ x, (sitePartial x W y * sitePartial x (fun z => v z J) y -
        sitePartial x (sitePartial x (fun z => v z J)) y)) =
        if J = I then ∑ x, (sitePartial x W y * sitePartial x ψ y -
          sitePartial x (sitePartial x ψ) y) else 0 := by
    by_cases h : J = I
    · rw [he J, ite_eq_left h, ite_eq_left h]
    · have hzero (x : X) : sitePartial x (0 : (X → ℝ) → ℝ) = 0 := by
        funext z
        simp [sitePartial]
      simp only [he J, ite_eq_right h, hzero, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero]
  have hT (J : Fin k → X) (y : X → ℝ) :
      (∑ j, ∑ x, sitePartial (J j) (sitePartial x W) y * v y (Function.update J j x)) =
        tensorEntry W I J y * ψ y := by
    simp only [tensorEntry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    have hpt := congrFun (he (Function.update J j x)) y
    by_cases h : Function.update J j x = I
    · simpa only [h, ite_true] using congrArg (sitePartial (J j) (sitePartial x W) y * ·) hpt
    · simp only [ite_eq_right h, Pi.zero_apply] at hpt
      simp only [hpt, mul_zero, ite_eq_right h, zero_mul]
  have heq : (fun y => ∑ J, u y J * hsOperator W v y J) =
      fun y => u y I * (∑ x, (sitePartial x W y * sitePartial x ψ y -
        sitePartial x (sitePartial x ψ) y)) + ∑ J, u y J * (tensorEntry W I J y * ψ y) := by
    funext y
    simp only [hsOperator, hL, hT, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hF (y : X → ℝ) : ∑ J, F y J * v y J = F y I * ψ y := by
    have hh (J : Fin k → X) : v y J = if J = I then ψ y else 0 := by
      simpa only [ite_apply, Pi.zero_apply] using congrFun (he J) y
    simp only [hh, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [heq, hF] using hweak v hv hc

private noncomputable def coordC (x : X) (f : (X → ℝ) → ℂ) (y : X → ℝ) : ℂ :=
  fderiv ℝ f y (Pi.single x 1)

private theorem coordC_smooth (x : X) {f : (X → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordC x f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype X] in
private theorem coordC_compact (x : X) {f : (X → ℝ) → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (coordC x f) :=
  hf.fderiv_apply ℝ _

private theorem sitePartial_clm (x : X) (P : ℂ →L[ℝ] ℝ) {f : (X → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    sitePartial x (P ∘ f) = P ∘ coordC x f := by
  funext y
  have hd := (hf.differentiable (by simp) y).hasFDerivAt
  exact congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1))
    (P.hasFDerivAt.comp y hd).fderiv

private theorem hs_single_weak_complex {W : (X → ℝ) → ℝ}
    {u : (X → ℝ) → (Fin k → X) → ℝ} {F : (X → ℝ) → (Fin k → X) → ℝ} (hP : IsProbabilityMeasure (gibbsLaw W))
    (hW : ContDiff ℝ ∞ W) (hL : ∀ I, MemLp (fun y => u y I) 2 (gibbsLaw W))
    (hFs : ∀ I, Continuous fun z => F z I)
    (hweak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W =
        ∫ y, ∑ I, F y I * v y I ∂gibbsLaw W)
    (I : Fin k → X) {ψ : (X → ℝ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ y, (u y I : ℂ) *
        (∑ x, ((sitePartial x W y : ℂ) * coordC x ψ y - coordC x (coordC x ψ) y)) +
      ∑ J, (u y J : ℂ) * ((tensorEntry W I J y : ℂ) * ψ y) ∂gibbsLaw W) = ∫ y, (F y I : ℂ) * ψ y ∂gibbsLaw W := by
  let := hP
  let b (x : X) (y : X → ℝ) := (sitePartial x W y : ℂ)
  let A (J : Fin k → X) (y : X → ℝ) := (tensorEntry W I J y : ℂ)
  let g (y : X → ℝ) := (u y I : ℂ) * (∑ x, (b x y * coordC x ψ y - coordC x (coordC x ψ) y)) +
      ∑ J, (u y J : ℂ) * (A J y * ψ y)
  have hu (J) : LocallyIntegrable (fun y => (u y J : ℂ)) (gibbsLaw W) :=
    ((hL J).ofReal.integrable (by norm_num)).locallyIntegrable
  have hb (x) : Continuous (b x) :=
    Complex.continuous_ofReal.comp (contDiff_sitePartial x hW).continuous
  have hA (J) : Continuous (A J) :=
    Complex.continuous_ofReal.comp (tensorEntry_smooth hW I J).continuous
  have hg : Integrable g (gibbsLaw W) := by
    simp only [g, Finset.mul_sum]
    refine (integrable_finsetSum _ fun x _ => ?_).add (integrable_finsetSum _ fun J _ => ?_)
    · exact (hu I).integrable_smul_right_of_hasCompactSupport
        (((hb x).mul (coordC_smooth x hψ).continuous).sub
          (coordC_smooth x (coordC_smooth x hψ)).continuous)
        ((coordC_compact x hcψ).mul_left.sub (coordC_compact x (coordC_compact x hcψ)))
    · exact (hu J).integrable_smul_right_of_hasCompactSupport ((hA J).mul hψ.continuous) hcψ.mul_left
  have hF : Integrable (fun y => (F y I : ℂ) * ψ y) (gibbsLaw W) :=
    (Complex.continuous_ofReal.comp (hFs I)).mul hψ.continuous
      |>.integrable_of_hasCompactSupport hcψ.mul_left
  have test (P : ℂ →L[ℝ] ℝ) :
      P (∫ y, g y ∂gibbsLaw W) = P (∫ y, (F y I : ℂ) * ψ y ∂gibbsLaw W) := by
    rw [← P.integral_comp_comm hg, ← P.integral_comp_comm hF]
    have htest := hs_single_weak hweak I
      (P.contDiff.comp hψ) (hcψ.comp_left (map_zero P))
    have hr (r : ℝ) (z : ℂ) : P ((r : ℂ) * z) = r * P z := by
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    have he (y) : P (g y) =
        u y I * (∑ x, (sitePartial x W y * sitePartial x (P ∘ ψ) y -
          sitePartial x (sitePartial x (P ∘ ψ)) y)) +
            ∑ J, u y J * (tensorEntry W I J y * (P ∘ ψ) y) := by
      simp only [g, b, A, map_add, hr, map_sum, map_sub, sitePartial_clm _ P hψ,
        sitePartial_clm _ P (coordC_smooth _ hψ), Function.comp_apply]
    simpa only [Function.comp_apply, he, hr] using htest
  exact Complex.ext (test Complex.reCLM) (test Complex.imCLM)

private abbrev Euc (X : Type*) [Fintype X] := EuclideanSpace ℝ X

private noncomputable abbrev eucToPi (X : Type*) [Fintype X] : Euc X ≃L[ℝ] (X → ℝ) :=
  EuclideanSpace.equiv X ℝ

omit [DecidableEq X] in
private theorem euc_preserving : MeasurePreserving (eucToPi X) volume volume :=
  PiLp.volume_preserving_ofLp X

private theorem euc_fderiv (x : X) (z : Euc X) (ψ : (X → ℝ) → ℂ) :
    fderiv ℝ (ψ ∘ eucToPi X) z (EuclideanSpace.basisFun X ℝ x) = coordC x ψ (eucToPi X z) := by
  rw [(eucToPi X).comp_right_fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  rfl

omit [DecidableEq X] in
private theorem density_sqrt_memLp {ρ : (X → ℝ) → ℝ} {μ : Measure (X → ℝ)}
    (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)
    (hdens : μ = volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
    {u : (X → ℝ) → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun y => Real.sqrt (ρ y) * u y) 2 volume := by
  have hm : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
    ENNReal.continuous_ofReal.measurable.comp hρ.measurable
  have hac : (volume : Measure (X → ℝ)) ≪ μ := by
    rw [hdens]
    exact withDensity_absolutelyContinuous' hm.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (hpos y)).ne')
  have hmeas : AEStronglyMeasurable (fun y => Real.sqrt (ρ y) * u y) volume :=
    (Real.continuous_sqrt.comp hρ).aestronglyMeasurable.mul (hu.aestronglyMeasurable.mono_ac hac)
  rw [memLp_two_iff_integrable_sq hmeas]
  have h := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  rw [hdens, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal (ρ y)).toReal * u y ^ 2 = (Real.sqrt (ρ y) * u y) ^ 2
  rw [ENNReal.toReal_ofReal (hpos y).le, mul_pow, Real.sq_sqrt (hpos y).le]

omit [DecidableEq X] in
private theorem density_euc_local_memLp {ρ : (X → ℝ) → ℝ} {μ : Measure (X → ℝ)}
    (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)
    (hdens : μ = volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
    {u : (X → ℝ) → ℝ} (hu : MemLp u 2 μ) (K : Set (Euc X)) (hK : IsCompact K) :
    MemLp (fun x => ((ρ (eucToPi X x) * u (eucToPi X x) : ℝ) : ℂ)) 2 (volume.restrict K) := by
  let T := eucToPi X
  have h₁ : MemLp (fun x => Real.sqrt (ρ (T x)) * u (T x)) 2 (volume.restrict K) :=
    ((density_sqrt_memLp hρ hpos hdens hu).comp_measurePreserving euc_preserving).restrict K
  have hcs : Continuous (fun x => Real.sqrt (ρ (T x))) :=
    Real.continuous_sqrt.comp (hρ.comp T.continuous)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcs.continuousOn
  have h₂ : MemLp (fun x => Real.sqrt (ρ (T x))) ∞ (volume.restrict K) :=
    memLp_top_of_bound hcs.aestronglyMeasurable B (ae_restrict_of_forall_mem hK.measurableSet hB)
  have h₃ : MemLp (fun x => Real.sqrt (ρ (T x)) * (Real.sqrt (ρ (T x)) * u (T x))) 2
      (volume.restrict K) := MemLp.fun_mul (p := ∞) h₂ h₁
  refine h₃.ofReal.ae_eq (ae_of_all _ fun x => ?_)
  change ((Real.sqrt (ρ (T x)) * (Real.sqrt (ρ (T x)) * u (T x)) : ℝ) : ℂ) =
    ((ρ (T x) * u (T x) : ℝ) : ℂ)
  rw [← mul_assoc, Real.mul_self_sqrt (hpos _).le]

private theorem euc_weak_system {W : (X → ℝ) → ℝ} {u : (X → ℝ) → (Fin k → X) → ℝ} {F : (X → ℝ) → (Fin k → X) → ℝ}
    {ρ : (X → ℝ) → ℝ} (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W)
    (hL : ∀ I, MemLp (fun y => u y I) 2 (gibbsLaw W))
    (hFs : ∀ I, Continuous fun z => F z I)
    (hweak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W =
        ∫ y, ∑ I, F y I * v y I ∂gibbsLaw W)
    (hmu : ∀ g : (X → ℝ) → ℂ, ∫ y, g y ∂gibbsLaw W =
      ∫ z, (ρ (eucToPi X z) : ℂ) * g (eucToPi X z))
    (hUl : ∀ I, LocallyIntegrable (fun z => ((ρ (eucToPi X z) * u (eucToPi X z) I : ℝ) : ℂ))
      volume) :
    HsRegularity.IsVeryWeakSolution (EuclideanSpace.basisFun X ℝ)
      (fun x z => (sitePartial x W (eucToPi X z) : ℂ))
      (fun I J z => (tensorEntry W I J (eucToPi X z) : ℂ))
      (fun I z => (ρ (eucToPi X z) : ℂ) * F (eucToPi X z) I) (fun I z => ((ρ (eucToPi X z) * u (eucToPi X z) I : ℝ) : ℂ)) := by
  let T := eucToPi X
  let e := EuclideanSpace.basisFun X ℝ
  let U (I : Fin k → X) (z : Euc X) : ℂ := ((ρ (T z) * u (T z) I : ℝ) : ℂ)
  let b (x : X) (z : Euc X) : ℂ := (sitePartial x W (T z) : ℂ)
  let A (I J : Fin k → X) (z : Euc X) : ℂ := (tensorEntry W I J (T z) : ℂ)
  have hb (x) : Continuous (b x) :=
    Complex.continuous_ofReal.comp ((contDiff_sitePartial x hW).continuous.comp T.continuous)
  have hA (I J) : Continuous (A I J) :=
    Complex.continuous_ofReal.comp ((tensorEntry_smooth hW I J).continuous.comp T.continuous)
  intro I ψ hψ hcψ
  let ψ' := ψ ∘ T.symm
  have hψ' : ContDiff ℝ ∞ ψ' := hψ.comp T.symm.contDiff
  have hcψ' : HasCompactSupport ψ' := hcψ.comp_homeomorph T.symm.toHomeomorph
  have hbase := hs_single_weak_complex hP hW hL hFs hweak I hψ' hcψ'
  rw [hmu, hmu] at hbase
  let d (x : X) (z : Euc X) := fderiv ℝ ψ z (e x)
  let d₂ (x : X) (z : Euc X) := fderiv ℝ (d x) z (e x)
  have hψeq : ψ' ∘ T = ψ := by
    funext z
    simp [ψ', Function.comp_apply]
  have hd (x) : coordC x ψ' ∘ T = d x := by
    funext z
    exact (euc_fderiv x z ψ').symm.trans (by rw [hψeq])
  have hd₂ (x) (z) : coordC x (coordC x ψ') (T z) = d₂ x z := by
    rw [← euc_fderiv x z (coordC x ψ'), hd x]
  have hD (x) : ContDiff ℝ ∞ (d x) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hD₂ (x) : ContDiff ℝ ∞ (d₂ x) :=
    ((hD x).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcD (x) : HasCompactSupport (d x) := hcψ.fderiv_apply ℝ _
  have hcD₂ (x) : HasCompactSupport (d₂ x) := (hcD x).fderiv_apply ℝ _
  have hi₁ (x) : Integrable (fun z => U I z * (b x z * d x z)) volume :=
    (hUl I).integrable_smul_right_of_hasCompactSupport ((hb x).mul (hD x).continuous)
      (hcD x).mul_left
  have hi₂ : Integrable (fun z => U I z * ∑ x, d₂ x z) volume := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun x _ =>
      (hUl I).integrable_smul_right_of_hasCompactSupport (hD₂ x).continuous (hcD₂ x)
  have hi₃ (J) : Integrable (fun z => A I J z * U J z * ψ z) volume := by
    have hh := (hUl J).integrable_smul_right_of_hasCompactSupport
      ((hA I J).mul hψ.continuous) hcψ.mul_left
    refine hh.congr (ae_of_all _ fun z => ?_)
    change U J z * (A I J z * ψ z) = _
    ring
  let g (z : Euc X) :=
    (∑ x, U I z * (b x z * d x z)) - U I z * (∑ x, d₂ x z) +
      ∑ J, A I J z * U J z * ψ z
  have hg : (∫ z, g z) = ∫ z, ((ρ (T z) : ℂ) * F (T z) I) * ψ z := by
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans
      (hbase.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
    swap
    · change (ρ (T z) : ℂ) * ((F (T z) I : ℂ) * ψ' (T z)) =
        ((ρ (T z) : ℂ) * F (T z) I) * ψ z
      rw [show ψ' (T z) = ψ z from congrFun hψeq z, mul_assoc]
    have e₁ (x) : coordC x ψ' (eucToPi X z) = d x z := congrFun (hd x) z
    have e₂ (x) : coordC x (coordC x ψ') (eucToPi X z) = d₂ x z := hd₂ x z
    have e₃ : ψ' (eucToPi X z) = ψ z := congrFun hψeq z
    simp only [e₁, e₂, e₃, g, b, A, U, Complex.ofReal_mul, Finset.sum_sub_distrib,
      mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · exact Finset.sum_congr rfl fun x _ => by ring
    · exact Finset.sum_congr rfl fun J _ => by ring
  have ig₁ : Integrable (fun z => ∑ x, U I z * (b x z * d x z)) volume :=
    integrable_finsetSum _ fun x _ => hi₁ x
  have ig₃ : Integrable (fun z => ∑ J, A I J z * U J z * ψ z) volume :=
    integrable_finsetSum _ fun J _ => hi₃ J
  have hsplit : (∫ z, g z) =
      ((∑ x, ∫ z, U I z * (b x z * d x z)) - (∫ z, U I z * ∑ x, d₂ x z)) +
        ∑ J, ∫ z, A I J z * U J z * ψ z := by
    calc
      _ = ((∫ z, ∑ x, U I z * (b x z * d x z)) - (∫ z, U I z * ∑ x, d₂ x z)) +
          (∫ z, ∑ J, A I J z * U J z * ψ z) :=
        (integral_add (ig₁.sub hi₂) ig₃).trans
          (congrArg (· + (∫ z, ∑ J, A I J z * U J z * ψ z)) (integral_sub ig₁ hi₂))
      _ = _ := by
        rw [integral_finsetSum _ (fun x _ => hi₁ x), integral_finsetSum _ (fun J _ => hi₃ J)]
  rw [hsplit] at hg
  change (∫ z, U I z * ∑ x, d₂ x z) =
    (∑ x, ∫ z, U I z * (b x z * d x z)) +
      (∑ J, ∫ z, A I J z * U J z * ψ z) - ∫ z, ((ρ (T z) : ℂ) * F (T z) I) * ψ z
  linear_combination -hg

/-- A square-integrable weak solution with smooth forcing has a smooth representative. -/
public theorem hs_smooth_forcing_smooth {W : (X → ℝ) → ℝ} {u : (X → ℝ) → (Fin k → X) → ℝ} {F : (X → ℝ) → (Fin k → X) → ℝ}
    (hρ' : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W)
    (hL : ∀ I, MemLp (fun y => u y I) 2 (gibbsLaw W))
    (hFs : ∀ I, ContDiff ℝ ∞ fun z => F z I)
    (hweak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W =
        ∫ y, ∑ I, F y I * v y I ∂gibbsLaw W) :
    ∃ U : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ U ∧
      ∀ I, (fun y => u y I) =ᵐ[gibbsLaw W] fun y => U y I := by
  let T := eucToPi X
  let e := EuclideanSpace.basisFun X ℝ
  let ρ (y : X → ℝ) := Real.exp (-W y) / (∫ z, Real.exp (-W z))
  have hρ : ContDiff ℝ ∞ ρ := (Real.contDiff_exp.comp hW.neg).div_const _
  have hp (y) : 0 < ρ y := div_pos (Real.exp_pos _) hρ'.2
  have hdens : gibbsLaw W = volume.withDensity (fun y => ENNReal.ofReal (ρ y)) := rfl
  have hmu (g : (X → ℝ) → ℂ) :
      ∫ y, g y ∂gibbsLaw W = ∫ z, (ρ (T z) : ℂ) * g (T z) := by
    rw [euc_preserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y => (ρ y : ℂ) * g y), gibbsLaw, integral_tilted]
    exact integral_congr_ae (ae_of_all _ fun y => Complex.real_smul)
  let U (I : Fin k → X) (z : Euc X) : ℂ := ((ρ (T z) * u (T z) I : ℝ) : ℂ)
  let b (x : X) (z : Euc X) : ℂ := (sitePartial x W (T z) : ℂ)
  let A (I J : Fin k → X) (z : Euc X) : ℂ := (tensorEntry W I J (T z) : ℂ)
  have hU (I) (K : Set (Euc X)) (hK : IsCompact K) : MemLp (U I) 2 (volume.restrict K) :=
    density_euc_local_memLp hρ.continuous hp hdens (hL I) K hK
  have hUl (I) : LocallyIntegrable (U I) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    let : IsFiniteMeasure ((volume : Measure (Euc X)).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (hU I K hK).integrable (by norm_num)
  have hb (x) : ContDiff ℝ ∞ (b x) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_sitePartial x hW).comp T.contDiff)
  have hA (I J) : ContDiff ℝ ∞ (A I J) :=
    Complex.ofRealCLM.contDiff.comp ((tensorEntry_smooth hW I J).comp T.contDiff)
  have hsol : HsRegularity.IsVeryWeakSolution e b A (fun I z => (ρ (T z) : ℂ) * F (T z) I) U :=
    euc_weak_system hρ'.isProbabilityMeasure hW hL (fun I => (hFs I).continuous) hweak hmu hUl
  have hsmooth (I : Fin k → X) :
      ∃ V : (X → ℝ) → ℝ, ContDiff ℝ ∞ V ∧ (fun y => u y I) =ᵐ[gibbsLaw W] V := by
    obtain ⟨G, hG, he⟩ := HsRegularity.exists_smooth_of_isVeryWeakSolution hb hA
      (fun I => (Complex.ofRealCLM.contDiff.comp (hρ.comp T.contDiff)).mul
        (Complex.ofRealCLM.contDiff.comp ((hFs I).comp T.contDiff))) hU hsol I
    refine ⟨fun y => (G (T.symm y)).re / ρ y,
      (Complex.reCLM.contDiff.comp (hG.comp T.symm.contDiff)).div hρ (fun y => (hp y).ne'), ?_⟩
    have hac : gibbsLaw W ≪ (volume : Measure (X → ℝ)) :=
      tilted_absolutelyContinuous _ _
    apply hac.ae_le
    have hmp : MeasurePreserving T.symm volume volume := PiLp.volume_preserving_toLp X
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp he] with y hy
    change U I (T.symm y) = G (T.symm y) at hy
    have hval : U I (T.symm y) = ((ρ y * u y I : ℝ) : ℂ) := by simp only [U, T.apply_symm_apply]
    rw [← hy, hval, Complex.ofReal_re, mul_div_cancel_left₀ _ (hp y).ne']
  choose V hV hEq using hsmooth
  exact ⟨fun y I => V I y, contDiff_pi.2 hV, hEq⟩

end Phi44.Proofs.SmoothContCont
