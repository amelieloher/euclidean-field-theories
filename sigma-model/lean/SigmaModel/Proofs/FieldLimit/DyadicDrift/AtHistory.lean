module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Weak
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Finish
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Forward

/-! The fixed-history conditional estimate, combining L7995, L8059 and L8082. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

variable {n L k : ℕ} [NeZero L] {T : ℕ → ℕ} [∀ j, NeZero (T j)]

local notation "X" => rectChain T T
local notation "Ω" => Config (Site (T 0) (T 0)) n
local notation "Ξ" => TorusChain.LocHistory (rectChain T T) k n
local notation "Ambient" => Site (T 0) (T 0) → Amb n

theorem at_history (hn : 3 ≤ n) (ht : 3 ≤ T 0) {β r p c : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hp : 2 < p) (hc : 0 ≤ c)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b : ℕ → ℝ)
    (hcomp : (X).IsCompatible g k) (hreg : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (D : ℕ → LiftStepData n L) (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (o : Lattice) (w : Lattice →₀ ℝ) (Q : Finset (Site (T 0) (T 0)))
    (V : Ambient → ℝ) (Y : (E2 → ℝ) → Ambient → Amb n) (f : E2 → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hμ : torusLaw β (T 0) (T 0) n = Bg.spinEnergyLaw V)
    (hF : ∀ i, let F := fun q => Y f q i
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ q x, x ∉ Q → ∀ j, fieldGradient F q (fun _ => (x,j)) = 0)
    (hY : Continuous (Y (fieldLap f)))
    {d e a : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hLift : ∀ i : Fin n,
      let A := (X).fieldRotation (J := k) (Fin.last k) o w (EuclideanSpace.single i 1)
      let U := (X).pointLifted g b (fun q => (X).pointLiftedArray D q 0 k (Nat.zero_le _)) A
      let F := fun q => Y f q i
      (∀ q x, x ∉ Q → U q x = 0) ∧
      eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • FormCalc.boxCls β Q (fieldGradient F) η -
        c • pointProjection β Q (fun q => FormCalc.oneArr fun x j => U q x j) η‖)
        (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal d)
    (hE : ∀ i : Fin n,
      let A := (X).fieldRotation (J := k) (Fin.last k) o w (EuclideanSpace.single i 1)
      let E := (X).pointLiftErrors g b β D k le_rfl A
      MemLp E (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ∧
        eLpNorm E (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ≤ ENNReal.ofReal e)
    (hcmp : eLpNorm (fun q : Ξ => (Real.sqrt (pointTime β r)*c) •
      ∑ z ∈ w.support, w z • (X).fieldScore g b β k (((X).per k).proj (o+z)) (q (Fin.last k)) -
        Y (fieldLap f) (ambient (q 0))) (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ≤
          ENNReal.ofReal a) :
    eLpNorm (pointDual β r Q (fieldDriftSource β r V Y f)) (ENNReal.ofReal p)
      (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal (n * (d + Real.sqrt (pointTime β r)*c*e+a)) := by
  classical
  let μ := torusLaw β (T 0) (T 0) n
  let Z := fieldDriftSource β r V Y f
  have hZ : Measurable Z := by
    unfold Z fieldDriftSource toC
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    exact Complex.continuous_ofReal.measurable.comp
      ((((FieldReverse.generator_smooth hV (hF i).1).continuous.comp
        LocFreeMoment.continuous_ambientConfig).const_mul _).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY).comp
          LocFreeMoment.continuous_ambientConfig)).measurable
  apply vector_drift_bound (by omega : 0 < n) hβ hr (by linarith) (by positivity) Q Z hZ
  intro i
  let A := (X).fieldRotation (J := k) (Fin.last k) o w (EuclideanSpace.single i 1)
  let U := (X).pointLifted g b (fun q => (X).pointLiftedArray D q 0 k (Nat.zero_le _)) A
  let E := (X).liftHat g b ((X).pointLiftErrors g b β D k le_rfl A)
  let F := fun q => Y f q i
  let W := fun q : Ω => Y (fieldLap f) (ambient q) i
  let G := fun q : Ξ => ∑ z ∈ w.support, w z *
    (X).fieldScore g b β k (((X).per k).proj (o+z)) (q (Fin.last k)) i
  let S := (X).liftHat g b G
  obtain ⟨hUm,hUL,hSm,hSL,hEm,hEL,hweak,herr⟩ :=
    stopped_weak hn ht hβ hp g Ag b hcomp hreg D hs o w i Q e (hE i) (hLift i).1
  have hG : Continuous G := by
    have h := (marginal_score hn g b β Ag hcomp hreg ((X).fieldCoarseWeight k o w) i).1
    have heq : G = fun q => ∑ x, (X).fieldCoarseWeight k o w x *
        (X).fieldScore g b β k x (q (Fin.last k)) i := by
      funext q
      exact (coarse_score_sum o w (fun x => (X).fieldScore g b β k x (q (Fin.last k)) i)).symm
    rw [heq]
    exact h.comp (continuous_apply (Fin.last k))
  have hW : Continuous W := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY).comp
    LocFreeMoment.continuous_ambientConfig
  have hscalar : eLpNorm (fun q => (Real.sqrt (pointTime β r)*c) * G q - W (q 0))
      (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ≤ ENNReal.ofReal a := by
    refine le_trans (eLpNorm_mono_enorm
      (((hG.const_mul _).sub (hW.comp (continuous_apply 0))).aestronglyMeasurable) ?_) hcmp
    intro q
    let v := (Real.sqrt (pointTime β r)*c) • ∑ z ∈ w.support, w z •
      (X).fieldScore g b β k (((X).per k).proj (o+z)) (q (Fin.last k)) -
        Y (fieldLap f) (ambient (q 0))
    have heq : v i = (Real.sqrt (pointTime β r)*c) * G q - W (q 0) := by
      change EuclideanSpace.proj i v = _
      simp [v, G, W]
    rw [← heq]
    change ‖v i‖ₑ ≤ ‖v‖ₑ
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    exact_mod_cast PiLp.norm_apply_le v i
  have hres := forward_difference hn g Ag b β p (Real.sqrt (pointTime β r)*c) hp hcomp
    hreg G W hG hW a hscalar
  have h := scalar_drift_pair hn ht hβ hr hp hc Q V F hV (hF i).1 hμ (hF i).2
    S E W U hSm hEm hUm hW hSL hEL hUL hweak hd he (hLift i).2 herr hres
  rw [← ENNReal.ofReal_add (by positivity) ha] at h
  have hz : (fun q : Ω => WithLp.toLp 2 (fun _ : Fin 1 => Z q i)) =
      scalarComplex (fun q => -pointTime β r * Bg.spinDiffusionGen V F (ambient q) - W q) := by
    funext q
    ext j
    rfl
  rw [hz]
  exact h

end SigmaModel.FieldDyadicDrift
