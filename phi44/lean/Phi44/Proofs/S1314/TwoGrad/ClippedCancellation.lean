module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.NativeProjection
import Phi44.Proofs.S1314.TwoGrad.AveragedPairing
import Phi44.Proofs.S1314.TwoGrad.GradientPairings
import Phi44.Proofs.S1314.TwoGrad.FinalPairing
import Phi44.Proofs.S1314.TwoGrad.ScaledPairing
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Cancellation for the clipped test

Insert the tapered field and the middle corrector, project
through level (i), then compare with the mean of the shorter
corrector. This gives the pairing used at line 5323.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem cast_field_norm (C : ObservationChain) {e n : ℕ} (h : e = n)
    {Y : Type*} [Fintype Y] (F : TorusField (C.extSide e) → Y → ℂ) :
    sqNormField (C.extLaw n) (fun φ => F (castField (congrArg C.extSide h.symm) φ)) =
    sqNormField (C.extLaw e) F := by subst n; rfl

private theorem sub_field_norm_swap {X Y : Type*} [Fintype Y] {μ : Measure (X → ℝ)}
    (U V : (X → ℝ) → Y → ℂ) :
    sqNormField μ (U - V) = sqNormField μ (V - U) := by
  apply lintegral_congr
  intro φ
  exact Finset.sum_congr rfl fun y _ => congrArg (· ^ (2 : ℕ)) (enorm_sub_rev (U φ y) (V φ y))

/-- The clipped test's two transferred gradients cancel up to
the taper, insertion, cut energy and averaging errors. -/
public theorem clipped_cancellation_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLaw : LevelLawChain.Stmt) (hOne : OneFormIdentity.Stmt) (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (i d : ℕ) (hj : i+1+d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i+1+d
    let μ := C.extLaw 0
    let ν := C.extLaw (i+1)
    let ν' := C.extLaw (0+(i+1))
    let hi := show i ≤ M by omega
    let ht := show i+1+(d+1) ≤ C.M+1 by change i+1+(d+1) ≤ M+1; omega
    let hs := show 0+(j+1) ≤ C.M+1 by change 0+(i+1+d+1) ≤ M+1; omega
    let he := show 0+(i+1) ≤ C.M+1 by change 0+(i+1) ≤ M+1; omega
    let r := (b : ℝ)^i
    1 < C.side i →
    ∀ (F : TorusField (C.side 0) → ℂ) (GF : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      IsWeakGrad μ F GF →
    let Fi := C.spinsTo i hi F
    ∀ (Gi : TorusField (C.side i) → TorusSite (C.side i) → ℂ), IsWeakGrad ν Fi Gi →
    ∀ (w : TorusField (C.side j) → TorusSite (C.side j) → ℂ),
      (∀ y, MemLp (fun φ => w φ y) 2 (C.extLaw (j+1))) →
    ∀ (V U U' : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (DU : TorusSite (C.side 0) → TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      (∀ x, MemLp (fun φ => V φ x) 2 μ) → HVecDomain μ U DU →
      (∀ x, MemLp (fun φ => U' φ x) 2 μ) →
    let G₁ := C.condExpUpField (i+1) (d+1) ht
      (fun φ y => ∑ x, (C.blockSum (i+1) (d+1) ht y x : ℂ) * Gi φ x)
    let G₂ := C.spinsToField j hj (fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * GF φ x)
    let V₀ (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
      ∑ y, (C.spinBlockSum j hj y x : ℂ) *
        C.condExpDown 0 (j+1) hs (fun ψ => w (castField (C.extSide_spins j) ψ) y) φ
    let P := C.condExpUpField 0 (i+1) he (fun φ y => ∑ x, (C.spinBlockSum i hi y x : ℂ) * U' φ x)
    let W (φ : TorusField (C.extSide (0+(i+1)))) (x : TorusSite (C.side i)) :=
      ∑ y, (C.blockSum (i+1) (d+1) ht y x : ℂ) *
        C.condExpDown (i+1) (d+1) ht (fun ψ => w ψ y) (castField (C.extSide_spins i) φ)
    ∀ (m E A J B : ℝ), 0 ≤ A → 0 ≤ J → 0 ≤ E → 0 ≤ B →
      ‖l2InnerField μ (V - U) GF‖ ≤ A →
      r^2 * (sqNorm μ (spinDivergence mass g U DU)).toReal + (sqNormField μ (U' - U)).toReal ≤ E →
      Real.sqrt (sqNorm μ (fun φ => F φ - C.condExpDown 0 (i+1) he
        (C.condExpUp 0 (i+1) he F) φ)).toReal ≤ r * J →
      Real.sqrt (sqNormField ν Gi).toReal ≤ r * J →
      (sqNormField ν' (fun φ y => P φ y - (m : ℂ) * W φ y)).toReal ≤ B →
      ‖l2InnerField (C.extLaw (j+1)) w G₂ -
        (m : ℂ) * l2InnerField (C.extLaw (j+1)) w (fun φ y => ((r⁻¹ : ℝ) : ℂ) * G₁ φ y)‖ ≤
      Real.sqrt (sqNormField μ (V - V₀)).toReal * Real.sqrt (sqNormField μ GF).toReal +
        A + 2 * J * Real.sqrt E + J * Real.sqrt B := by
  intro C j μ ν ν' hi ht hs he r hNi F GF hF Fi Gi hGi w hw V U U' DU hV hU hU' G₁ G₂ V₀ P W
    m E A J B hA hJ hE hB hIns hCut hRes hNorm hAvg
  have hr : 0 < r := pow_pos (by exact_mod_cast NeZero.pos b) _
  let Pi' := C.spinsToField i hi (fun φ y => ∑ x, (C.spinBlockSum i hi y x : ℂ) * U' φ x)
  let Wi (φ : TorusField (C.side i)) (x : TorusSite (C.side i)) :=
    ∑ y, (C.blockSum (i+1) (d+1) ht y x : ℂ) * C.condExpDown (i+1) (d+1) ht (fun ψ => w ψ y) φ
  have hPi (y : TorusSite (C.side i)) : MemLp (fun φ => Pi' φ y) 2 ν := by
    have hh := (condExpUp_memLp hD hCons b Q M mass g hg 0 (i+1) he
      (fun φ => ∑ x, ((C.spinBlockSum i hi y x : ℝ) : ℂ) * U' φ x)
      (memLp_finsetSum _ fun x _ => (hU' x).const_mul ((C.spinBlockSum i hi y x : ℝ) : ℂ))).1
    have hcast {e n : ℕ} (h : e = n) (U : TorusField (C.extSide e) → ℂ)
        (hh : MemLp U 2 (C.extLaw e)) :
        MemLp (fun φ => U (castField (congrArg C.extSide h.symm) φ)) 2 (C.extLaw n) := by
      subst n
      exact hh
    exact hcast (Nat.zero_add (i+1)) _ hh
  have hWi (x : TorusSite (C.side i)) : MemLp (fun φ => Wi φ x) 2 ν :=
    memLp_finsetSum _ fun y _ =>
      ((condExpDown_memLp hD hCons b Q M mass g hg (i+1) (d+1) ht _ (hw y)).1).const_mul _
  have hV₀ (x : TorusSite (C.side 0)) : MemLp (fun φ => V₀ φ x) 2 μ := by
    apply memLp_finsetSum
    intro y _
    have hcast {e n : ℕ} (h : e = n) (U : TorusField (C.extSide n) → ℂ)
        (hh : MemLp U 2 (C.extLaw n)) :
        MemLp (fun φ => U (castField (congrArg C.extSide h) φ)) 2 (C.extLaw e) := by
      subst n
      exact hh
    exact ((condExpDown_memLp hD hCons b Q M mass g hg 0 (j+1) hs _
      (hcast (Nat.zero_add (j+1)) (fun φ => w φ y) (hw y))).1).const_mul _
  have he₂ := spin_transposed_pairing hD hCons b Q M mass g hg j hj GF w hF.2.1 hw
  change l2InnerField (C.extLaw (j+1)) w G₂ = l2InnerField μ V₀ GF at he₂
  have he₁ := first_gradient_lift_pairing hD hCons b Q M mass g hg i d hj Gi w hGi.2.1 hw
  change l2InnerField (C.extLaw (j+1)) w (fun φ y => ((r⁻¹ : ℝ) : ℂ) * G₁ φ y) =
    ((r⁻¹ : ℝ) : ℂ) * l2InnerField ν Wi Gi at he₁
  have hFic (ψ : TorusField (C.extSide (0+(i+1)))) :
      Fi (castField (C.extSide_spins i) ψ) = C.condExpUp 0 (i+1) he F ψ := by
    have hc {n n' : ℕ} (e : n = n') (p : TorusField n) :
        castField e.symm (castField e p) = p := by subst n'; rfl
    change C.condExpUp 0 (i+1) he F (castField (C.extSide_spins i).symm (castField (C.extSide_spins i) ψ)) = _
    rw [hc]
  have hRep := native_spin_projection_pairing_error hD hCons hLaw hOne hLift b Q M mass g hg hb i hi hNi
    F GF hF Fi Gi hGi U U' DU hU hU'
  simp_rw [hFic] at hRep
  have hc := cut_energy_pairing_le hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg hE
    ENNReal.toReal_nonneg hJ ENNReal.toReal_nonneg
    (by simpa only [sub_field_norm_swap U U'] using hCut) hRes hNorm
  have hRep' : ‖l2InnerField μ U GF - ((r⁻¹ : ℝ) : ℂ) * l2InnerField ν Pi' Gi‖ ≤ 2 * J * Real.sqrt E :=
    hRep.trans (by
      have hh := sub_field_norm_swap (μ := μ) U U'
      exact le_trans (le_of_eq (congrArg (fun x : ℝ≥0∞ =>
        Real.sqrt (sqNorm μ (spinDivergence mass g U DU)).toReal *
          Real.sqrt (sqNorm μ (fun φ => F φ - C.condExpDown 0 (i+1) he (C.condExpUp 0 (i+1) he F) φ)).toReal +
        r⁻¹ * Real.sqrt x.toReal * Real.sqrt (sqNormField ν Gi).toReal) hh)) hc)
  have hAvgN :
      (sqNormField ν (fun φ y => Pi' φ y - (m : ℂ) * Wi φ y)).toReal ≤ B := by
    have hh := cast_field_norm C (Nat.zero_add (i+1)) (fun φ y => P φ y - (m : ℂ) * W φ y)
    have hW (φ : TorusField (C.side i)) (y : TorusSite (C.side i)) :
        W (castField (C.extSide_spins i).symm φ) y = Wi φ y := by
      have hInv {n n' : ℕ} (e : n = n') (p : TorusField n') :
          castField e (castField e.symm p) = p := by subst n'; rfl
      dsimp only [W,Wi]
      exact congrArg (fun ψ : TorusField (C.side i) => ∑ z,
        (C.blockSum (i+1) (d+1) ht z y : ℂ) * C.condExpDown (i+1) (d+1) ht (fun x => w x z) ψ)
        (hInv (C.extSide_spins i) φ)
    have hW' : (fun φ y => P (castField (C.extSide_spins i).symm φ) y -
        (m : ℂ) * W (castField (C.extSide_spins i).symm φ) y) = fun φ y => Pi' φ y - (m : ℂ) * Wi φ y :=
      funext fun φ => funext fun y => congrArg (fun z : ℂ => Pi' φ y - (m : ℂ) * z) (hW φ y)
    change sqNormField ν (fun φ y => P (castField (C.extSide_spins i).symm φ) y -
      (m : ℂ) * W (castField (C.extSide_spins i).symm φ) y) = _ at hh
    have hEq := congrArg (sqNormField (ν : Measure (TorusField (C.side i)))) hW'
    exact (congrArg ENNReal.toReal (hEq.symm.trans hh)).le.trans hAvg
  have hp := averaged_pairing_error Pi' Wi Gi hPi hWi hGi.2.1
    (a := r⁻¹) (m := m) (inv_nonneg.mpr hr.le)
  have hp' : _ ≤ J * Real.sqrt B := hp.trans (by
    calc
      _ ≤ r⁻¹ * Real.sqrt B * (r * J) := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAvgN) (inv_nonneg.mpr hr.le))
        hNorm (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by field_simp)
  have hTaper := averaged_pairing_error V₀ V GF hV₀ hV hF.2.1 (a := 1) (m := 1) zero_le_one
  have hI : ‖l2InnerField μ V GF - l2InnerField μ U GF‖ ≤ A := by
    have hPair : l2InnerField μ (V - U) GF = l2InnerField μ V GF - l2InnerField μ U GF := by
      let μ₀ : Measure (TorusField (C.side 0)) := μ
      have hIntegr (T : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
          (hT : ∀ x, MemLp (fun φ => T φ x) 2 μ₀) :
          Integrable (fun φ => ∑ x, star (T φ x) * GF φ x) μ₀ :=
        integrable_finsetSum _ (fun x _ => OneForm.integrableInner (hT x) (hF.2.1 x))
      have hh := integral_sub (hIntegr V hV) (hIntegr U (fun x => (hU x).1.1))
      refine Eq.trans ?_ hh
      apply integral_congr_ae
      exact ae_of_all _ fun φ => by
        change (∑ x, star (V φ x - U φ x) * GF φ x) =
          (∑ x, star (V φ x) * GF φ x) - ∑ x, star (U φ x) * GF φ x
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [star_sub, sub_mul]
    rwa [hPair] at hIns
  have hT : ‖l2InnerField μ V₀ GF - l2InnerField μ V GF‖ ≤
      Real.sqrt (sqNormField μ (V - V₀)).toReal * Real.sqrt (sqNormField μ GF).toReal := by
    simp only [Complex.ofReal_one,one_mul] at hTaper
    have hh := sub_field_norm_swap (μ := μ) V₀ V
    exact hTaper.trans_eq (congrArg (fun t : ℝ≥0∞ => Real.sqrt t.toReal * Real.sqrt (sqNormField μ GF).toReal) hh)
  rw [he₂,he₁]
  have hh := inserted_pairing_le (l2InnerField μ V₀ GF) (l2InnerField μ V GF) (l2InnerField μ U GF)
    (((r⁻¹ : ℝ) : ℂ) * l2InnerField ν Pi' Gi) (((r⁻¹ : ℝ) : ℂ) * l2InnerField ν Wi Gi)
    (n := m) (s := 1) zero_le_one
    (by simpa only [one_mul] using hT) (by simpa only [one_mul] using hI)
    (by simpa only [one_mul] using hRep') (by rw [one_mul])
  rw [one_mul] at hh
  exact hh.trans (add_le_add le_rfl hp')

end Phi44.Proofs.TwoGrad
