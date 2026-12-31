module

public import SigmaModel.Proofs.Model.Closable.Core
public import SigmaModel.Proofs.Model.Closable.Rotation
public import SigmaModel.Proofs.Model.Closable.PlaneGibbs

/-!
# ModelClosable

For the gradient of L213–L226, one-site rotations give integration by
parts under the conditional densities of L239–L241. On the plane the
Gibbs identity supplies those densities, as in L7400.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel
namespace ModelClosable

open Bg

variable {ι κ : Type*} {n t w : ℕ}

private def slots (Q : Finset (Site t w)) (z : Site t w) : Option Q :=
  if hz : z ∈ Q then some ⟨z, hz⟩ else none

private theorem slots_eq_some (Q : Finset (Site t w)) (x : Q) (z : Site t w) :
    slots Q z = some x ↔ z = x := by
  by_cases hz : z ∈ Q
  · simp [slots, hz, Subtype.ext_iff]
  · have h : z ≠ (x : Site t w) := fun h => hz (h.symm ▸ x.2)
    simp [slots, hz, h]

private theorem insert_slots (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (q : Config Q n) : insert (slots Q) η q = glue Q q η := by
  funext z
  by_cases hz : z ∈ Q <;> simp [insert, slots, glue, hz]

private noncomputable def ambientEnergy (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (p : Q → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ z ∈ bondsMeeting Q i,
    β / 2 * ‖insertAmb (slots Q) η p z - insertAmb (slots Q) η p (z + step t w i)‖ ^ 2

private theorem ambientEnergy_config (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (q : Config Q n) :
    ambientEnergy β Q η (ambientConfig q) = energyOn β Q (glue Q q η) := by
  simp only [ambientEnergy, energyOn, bondEnergy, insertAmb_config, insert_slots]

private theorem smooth_energy (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    ContDiff ℝ 1 (ambientEnergy β Q η) := by
  unfold ambientEnergy
  refine ContDiff.sum fun i _ => ContDiff.sum fun z _ => ?_
  exact contDiff_const.mul (((contDiff_insertAmb (slots Q) η z).sub
    (contDiff_insertAmb (slots Q) η (z + step t w i))).norm_sq ℝ |>.of_le (by simp))

open Classical in
private noncomputable def energyScore (β : ℝ) (Q : Finset (Site t w)) (x : Site t w)
    (A : Amb n →L[ℝ] Amb n) (q : Config (Site t w) n) : ℝ :=
  let v (z : Site t w) := if z = x then A (q x) else 0
  ∑ i : Fin 2, ∑ z ∈ bondsMeeting Q i,
    β * inner ℝ ((q z : Amb n) - (q (z + step t w i) : Amb n))
      (v z - v (z + step t w i))

private theorem continuous_energyScore (β : ℝ) (Q : Finset (Site t w)) (x : Site t w)
    (A : Amb n →L[ℝ] Amb n) : Continuous (energyScore β Q x A (n := n)) := by
  classical
  have hv (z : Site t w) : Continuous (fun q : Config (Site t w) n =>
      if z = x then A (q x) else 0) := by
    by_cases hz : z = x
    · simp only [hz, ite_true]
      exact A.continuous.comp (continuous_subtype_val.comp (continuous_apply x))
    · simp only [hz, ite_false]
      exact continuous_const
  have hq (z : Site t w) := continuous_subtype_val.comp
    (continuous_apply z : Continuous (fun q : Config (Site t w) n => q z))
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun z _ =>
    continuous_const.mul (((hq z).sub (hq (z + step t w i))).inner
      ((hv z).sub (hv (z + step t w i))))

private theorem rotDeriv_energy (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (x : Q) (A : Amb n →L[ℝ] Amb n) (q : Config Q n) :
    rotDeriv x A (ambientEnergy β Q η) (ambientConfig q) =
      energyScore β Q x A (glue Q q η) := by
  classical
  let p := ambientConfig q
  let p' := siteGenerator x A p
  have hd := ((smooth_energy β Q η).differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • p') p' 0 := by
    have hl := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const p')
    change HasDerivAt (fun s : ℝ => p + s • p') (0 + 1 • p') 0 at hl
    simpa only [zero_add, one_smul] using hl
  apply (show HasDerivAt (fun s : ℝ => ambientEnergy β Q η (p + s • p'))
      (rotDeriv x A (ambientEnergy β Q η) p) 0 by
    change HasDerivAt (fun s : ℝ => ambientEnergy β Q η (p + s • p'))
      (fderiv ℝ (ambientEnergy β Q η) p p') 0
    exact hd.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
  unfold ambientEnergy energyScore
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro z _
  have h (y : Site t w) := hasDerivAt_insertAmb (slots Q) η q x A y
  simp only [slots_eq_some] at h
  have hx : glue Q q η x = q x := glue_of_mem q η x.2
  have hnorm := ((h z).sub (h (z + step t w i))).norm_sq
  have he := hnorm.const_mul (β / 2)
  convert he using 1
  simp only [hx, Pi.sub_apply, zero_smul, add_zero, insertAmb_config, insert_slots]
  ring

private theorem normalized_rotation_ibp [Fintype κ] [DecidableEq κ] (hn : 0 < n)
    (x : κ) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    {F c : (κ → Amb n) → ℂ} {U : (κ → Amb n) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : ContDiff ℝ 1 c) (hU : ContDiff ℝ 1 U) :
    let ν := normalize ((productUnif κ n).withDensity
      fun q => ENNReal.ofReal (Real.exp (-U (ambientConfig q))))
    (∫ q, star (rotDeriv x A F (ambientConfig q)) * c (ambientConfig q) ∂ν) =
      ∫ q, star (F (ambientConfig q)) *
        (rotDeriv x A U (ambientConfig q) • c (ambientConfig q) -
          rotDeriv x A c (ambientConfig q)) ∂ν := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif κ n) := by unfold productUnif; infer_instance
  have hR := (RotationIBPComplex.proof n x A F c U (fun _ => 1) hA hF hU hc
    (integrable_const _) (fun _ _ _ => rfl)).2.2
  have hρ : Measurable (fun q : Config κ n =>
      ENNReal.ofReal (Real.exp (-U (ambientConfig q)))) :=
    (Real.continuous_exp.comp (hU.continuous.comp (continuous_pi fun y =>
      continuous_subtype_val.comp (continuous_apply y))).neg).measurable.ennreal_ofReal
  dsimp only
  simp only [normalize, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hρ
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [show (∫ q, Real.exp (-U (ambientConfig q)) •
      (star (rotDeriv x A F (ambientConfig q)) * c (ambientConfig q)) ∂productUnif κ n) =
      ∫ q, Real.exp (-U (ambientConfig q)) •
        (star (F (ambientConfig q)) *
          (rotDeriv x A U (ambientConfig q) • c (ambientConfig q) -
            rotDeriv x A c (ambientConfig q))) ∂productUnif κ n by
    simpa only [one_mul] using hR]

private noncomputable def adjointRot (S : Config ι n → ℝ) (H : LocalFun ι n)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (j : Fin n) (q : Config ι n) : ℂ :=
  ((q x : Amb n) j : ℂ) * ((S q : ℂ) * H.val q - localRot H q x A) -
    (((A (q x)) j : ℝ) : ℂ) * H.val q

private theorem continuous_coord (x : ι) (j : Fin n) :
    Continuous (fun q : Config ι n => ((q x : Amb n) j : ℂ)) :=
  Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp
    (continuous_subtype_val.comp (continuous_apply x)))

private theorem continuous_adjointRot {S : Config ι n → ℝ} (hS : Continuous S)
    (H : LocalFun ι n) (x : ι) (A : Amb n →L[ℝ] Amb n) (j : Fin n) :
    Continuous (adjointRot S H x A j) := by
  have hA : Continuous (fun q : Config ι n => (((A (q x)) j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp
      (A.continuous.comp (continuous_subtype_val.comp (continuous_apply x))))
  exact ((continuous_coord x j).mul
    (((Complex.continuous_ofReal.comp hS).mul (continuous_val H)).sub
      (continuous_localRot H x A))).sub (hA.mul (continuous_val H))

private theorem rotDeriv_mul_coord [Fintype κ] [DecidableEq κ] (x : κ)
    (A : Amb n →L[ℝ] Amb n) (j : Fin n) {H : (κ → Amb n) → ℂ}
    (hH : Differentiable ℝ H) (p : κ → Amb n) :
    rotDeriv x A (fun v => ((v x) j : ℂ) * H v) p =
      (((A (p x)) j : ℝ) : ℂ) * H p + ((p x) j : ℂ) * rotDeriv x A H p := by
  let L : (κ → Amb n) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).comp (ContinuousLinearMap.proj x))
  have h := L.hasFDerivAt.mul (hH p).hasFDerivAt
  unfold rotDeriv
  change fderiv ℝ (⇑L * H) p _ = _
  rw [h.fderiv]
  simp [L, siteGenerator, add_comm, mul_comm]

private theorem fibre_rotation_ibp (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) (η : Config (Site t w) n) (x : Q)
    (r : ι → Option Q) (ξ : Config ι n) (y : ι)
    (hr : ∀ z, r z = some x ↔ z = y)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (S : Config ι n → ℝ) (hS : ∀ q, S (insert r ξ q) = energyScore β Q x A (glue Q q η))
    (j : Fin n) (F H : LocalFun ι n) :
    (∫ q, star (localRot F (insert r ξ q) y A) *
      (((insert r ξ q y : Amb n) j : ℂ) * H.val (insert r ξ q)) ∂condLaw β Q η) =
      ∫ q, star (F.val (insert r ξ q)) * adjointRot S H y A j (insert r ξ q)
        ∂condLaw β Q η := by
  classical
  let f (p : Q → Amb n) := F.toFun (fun z : F.sites => insertAmb r ξ p z)
  let h (p : Q → Amb n) := H.toFun (fun z : H.sites => insertAmb r ξ p z)
  let c (p : Q → Amb n) := ((p x) j : ℂ) * h p
  have hf : ContDiff ℝ 1 f := (F.smooth.of_le (by simp)).comp
    (contDiff_pi.mpr fun z => (contDiff_insertAmb r ξ (z : ι)).of_le (by simp))
  have hh : ContDiff ℝ 1 h := (H.smooth.of_le (by simp)).comp
    (contDiff_pi.mpr fun z => (contDiff_insertAmb r ξ (z : ι)).of_le (by simp))
  have hj : ContDiff ℝ 1 (fun p : Q → Amb n => ((p x) j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).contDiff.comp
        (show (Q → Amb n) →L[ℝ] Amb n from ContinuousLinearMap.proj x).contDiff)
  have hIBP := normalized_rotation_ibp hn x A hA hf (show ContDiff ℝ 1 c from hj.mul hh)
    (smooth_energy β Q η)
  have hfd (q : Config Q n) : rotDeriv x A f (ambientConfig q) = localRot F (insert r ξ q) y A :=
    rotDeriv_inserted ξ hr q A F.sites (F.smooth.differentiable (by simp))
  have hhd (q : Config Q n) : rotDeriv x A h (ambientConfig q) = localRot H (insert r ξ q) y A :=
    rotDeriv_inserted ξ hr q A H.sites (H.smooth.differentiable (by simp))
  have hv (q : Config Q n) : insert r ξ q y = q x := by simp [insert, (hr y).2 rfl]
  have hleft (q : Config Q n) : star (rotDeriv x A f (ambientConfig q)) * c (ambientConfig q) =
      star (localRot F (insert r ξ q) y A) *
        (((insert r ξ q y : Amb n) j : ℂ) * H.val (insert r ξ q)) := by
    simp only [hfd, c, hv, h, LocalFun.val, insertAmb_config, ambientConfig]
  have hright (q : Config Q n) :
      star (f (ambientConfig q)) * (rotDeriv x A (ambientEnergy β Q η) (ambientConfig q) •
        c (ambientConfig q) - rotDeriv x A c (ambientConfig q)) =
      star (F.val (insert r ξ q)) * adjointRot S H y A j (insert r ξ q) := by
    rw [show rotDeriv x A c (ambientConfig q) = _ from
      rotDeriv_mul_coord x A j (hh.differentiable (by simp)) _]
    simp only [rotDeriv_energy, hhd, f, c, h, adjointRot, LocalFun.val, insertAmb_config,
      ← hS, hv, ambientConfig, Complex.real_smul]
    ring
  simpa only [ambientEnergy_config, condLaw, hleft, hright] using hIBP

private theorem continuous_rotation_pair (F H : LocalFun ι n) (x : ι)
    (A : Amb n →L[ℝ] Amb n) (j : Fin n) :
    Continuous (fun q => star (localRot F q x A) * (((q x : Amb n) j : ℂ) * H.val q)) :=
  (continuous_star.comp (continuous_localRot F x A)).mul
    ((continuous_coord x j).mul (continuous_val H))

private theorem rotation_ibp_gibbs (hn : 0 < n) {β : ℝ}
    {μ : Measure (Config (Site t w) n)} (hμ : IsGibbsLaw β μ)
    (x : Site t w) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (j : Fin n)
    (F H : LocalFun (Site t w) n) :
    (∫ q, star (localRot F q x A) * (((q x : Amb n) j : ℂ) * H.val q) ∂μ) =
      ∫ q, star (F.val q) * adjointRot (energyScore β {x} x A) H x A j q ∂μ := by
  have := hμ.1
  let L (q : Config (Site t w) n) :=
    star (localRot F q x A) * (((q x : Amb n) j : ℂ) * H.val q)
  let R (q : Config (Site t w) n) :=
    star (F.val q) * adjointRot (energyScore β {x} x A) H x A j q
  have hL : Continuous L := continuous_rotation_pair F H x A j
  have hR : Continuous R := (continuous_star.comp (continuous_val F)).mul
    (continuous_adjointRot (continuous_energyScore β {x} x A) H x A j)
  have hLI : Integrable L μ :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRI : Integrable R μ :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Q : Finset (Site t w) := {x}
  let x' : Q := ⟨x, Finset.mem_singleton_self x⟩
  have hLF := (CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℂ L hLI).2.2
  have hRF := (CondLawFubini.proof n t w hn β μ Q (hμ.2 Q) ℂ R hRI).2.2
  change (∫ q, L q ∂μ) = ∫ q, R q ∂μ
  rw [← hLF, ← hRF]
  apply integral_congr_ae
  refine .of_forall fun η => ?_
  have hi := fibre_rotation_ibp hn β Q η x' (slots Q) η x
    (slots_eq_some Q x') A hA (energyScore β Q x A)
    (fun q => by rw [insert_slots]) j F H
  simpa only [insert_slots] using hi

private theorem rotation_ibp_cond (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (x : Q) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (j : Fin n) (F H : LocalFun Q n) :
    (∫ q, star (localRot F q x A) * (((q x : Amb n) j : ℂ) * H.val q) ∂condLaw β Q η) =
      ∫ q, star (F.val q) *
        adjointRot (fun q => energyScore β Q x A (glue Q q η)) H x A j q ∂condLaw β Q η := by
  have hi := fibre_rotation_ibp hn β Q η x some (Q.restrict η) x
    (fun _ => by simp) A hA (fun q => energyScore β Q x A (glue Q q η))
    (fun _ => rfl) j F H
  exact hi

private theorem of_rotation_ibp [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (h : ∀ (x : ι) (A : Amb n →L[ℝ] Amb n), SpinSkew A →
      ∃ S : Config ι n → ℝ, Continuous S ∧ ∀ j (F H : LocalFun ι n),
        (∫ q, star (localRot F q x A) * (((q x : Amb n) j : ℂ) * H.val q) ∂μ) =
          ∫ q, star (F.val q) * adjointRot S H x A j q ∂μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) := by
  apply of_coordinate_ibp
  intro x i H
  choose S hS hIBP using fun j : Fin n => h x (axisRot j i) (axisRot_skew j i)
  let b (q : Config ι n) := ∑ j : Fin n, adjointRot (S j) H x (axisRot j i) j q
  have hb : Continuous b := continuous_finsetSum _ fun j _ =>
    continuous_adjointRot (hS j) H x (axisRot j i) j
  refine ⟨b, hb, fun F => ?_⟩
  have hf : (∫ q, star (F.grad q x i) * H.val q ∂μ) =
      ∫ q, star (F.val q) * b q ∂μ := by
    calc
      _ = ∫ q, ∑ j : Fin n, star (localRot F q x (axisRot j i)) *
          (((q x : Amb n) j : ℂ) * H.val q) ∂μ := by
        apply integral_congr_ae
        refine .of_forall fun q => ?_
        dsimp only
        rw [grad_eq_sum_rot, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
      _ = ∑ j : Fin n, ∫ q, star (localRot F q x (axisRot j i)) *
          (((q x : Amb n) j : ℂ) * H.val q) ∂μ := by
        apply integral_finsetSum
        intro j _
        exact (continuous_rotation_pair F H x _ j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      _ = ∑ j : Fin n, ∫ q, star (F.val q) * adjointRot (S j) H x (axisRot j i) j q ∂μ :=
        Finset.sum_congr rfl fun j _ => hIBP j j F H
      _ = _ := by
        simp only [b, Finset.mul_sum]
        symm
        apply integral_finsetSum
        intro j _
        exact ((continuous_star.comp (continuous_val F)).mul
          (continuous_adjointRot (hS j) H x _ j)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  have he := congrArg (star : ℂ → ℂ) hf
  simp only [Complex.star_def, ← integral_conj, map_mul, starRingEnd_self_apply] at he
  simpa only [Complex.star_def, mul_comm] using he

private theorem gibbs_closed (hn : 0 < n) {β : ℝ}
    {μ : Measure (Config (Site t w) n)} (hμ : IsGibbsLaw β μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) := by
  have := hμ.1
  apply of_rotation_ibp
  intro x A hA
  exact ⟨energyScore β {x} x A, continuous_energyScore β {x} x A,
    fun j F H => rotation_ibp_gibbs hn hμ x A hA j F H⟩

private theorem cond_closed (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : Bg.Spectrum.IsClosedGraph (gradGraph (condLaw β Q η)) := by
  apply of_rotation_ibp
  intro x A hA
  exact ⟨fun q => energyScore β Q x A (glue Q q η),
    (continuous_energyScore β Q x A).comp (continuous_glue Q η),
    fun j F H => rotation_ibp_cond hn β Q η x A hA j F H⟩

end ModelClosable
theorem ModelClosable.proof : ModelClosable.Stmt := by
  constructor
  · intro n hn β _
    have hn' : 0 < n := by omega
    refine ⟨fun t w _ _ _ _ => ?_, fun t w Q η => ModelClosable.cond_closed hn' β Q η⟩
    exact ModelClosable.gibbs_closed hn' (Bg.TorusDisintegration.proof n hn' β t w)
  · intro n hn β hβ μ hμ
    exact ModelClosable.gibbs_closed (by omega) (PlaneGibbs.proof n hn β hβ μ hμ)

end SigmaModel
