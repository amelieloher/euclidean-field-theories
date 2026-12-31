module

public import SigmaModel.Proofs.FormCalc.Response.Response
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Statements.Mob.Response

/-! Gradients of sitewise linear wave observables, L5676–L5679. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobResponseUpperTools

open FormCalc Bg.FiniteGap

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- A linear observable with a complex profile and one real spin coordinate. -/
def waveCLM (j : Fin n) (f : ι → ℂ) : (ι → Amb n) →L[ℝ] ℂ :=
  ∑ x, f x • (Complex.ofRealCLM.comp ((EuclideanSpace.proj j).comp
    (ContinuousLinearMap.proj x)))

theorem waveCLM_apply (j : Fin n) (f : ι → ℂ) (u : ι → Amb n) :
    waveCLM j f u = ∑ x, f x * (u x j : ℂ) := by
  simp [waveCLM, smul_eq_mul]

theorem waveCLM_frame (j : Fin n) (f : ι → ℂ) (q : Config ι n)
    (b : ι × Fin n) : waveCLM j f (frame q b) =
      f b.1 * ((tang (q b.1 : Amb n) (basisVec b.2)) j : ℂ) := by
  classical
  rw [waveCLM_apply, Finset.sum_eq_single b.1]
  · simp [frame, ambFrame, ambient]
  · intro x _ hx
    simp [frame, ambFrame, ambient, Pi.single_eq_of_ne hx]
  · simp

variable (ν : Measure (Config ι n))

/-- Tangential gradient of a linear wave. -/
def waveForm (j : Fin n) (f : ι → ℂ) : FormSp ℂ ν 1 :=
  cls ν fun q I => waveCLM j f (frame q (I 0))

theorem waveForm_class [IsFiniteMeasure ν] (j : Fin n) (f : ι → ℂ) :
    IsClass (waveForm ν j f) (fun q I => waveCLM j f (frame q (I 0))) := by
  let F := waveCLM j f
  let a := scalarTest F F.contDiff
  have h := ((Bg.SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 ν).2.1
  have he : a.ext (fun _ => 1) = fun q I => F (frame q (I 0)) := by
    funext q I
    rw [scalarTest_ext, ContinuousLinearMap.fderiv]
  rw [he] at h
  exact h

/-- The response minimum is the squared graph dual norm of the wave gradient. -/
theorem wave_response [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure ν]
    (j : Fin n) (f : ι → ℂ) {z : ℝ} (hz : 0 < z) :
    responseMin ν (fun q => ∑ x, f x * ((q x : Amb n) j : ℂ)) z =
      ‖minPair (F := PairSp ℂ ν 0) (hodgeGraph ℂ ν (fun _ => (Real.sqrt z)⁻¹) 0)
        (waveForm ν j f)‖ ^ 2 := by
  let F := waveCLM j f
  let X := fun q : Config ι n => F (ambient q)
  have hX : Continuous X := F.continuous.comp
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  have hmem := hX.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := ν) (p := 2)
  let a := scalarTest F F.contDiff
  have hv : a.val = fun q => funArr (X q) := scalarTest_val F F.contDiff
  have he : a.ext (fun _ => 1) = fun q I => F (frame q (I 0)) := by
    funext q I
    rw [scalarTest_ext, ContinuousLinearMap.fderiv]
  have hG := ((Bg.SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 ν).2.2
  rw [hv, he] at hG
  have hr := (FormCalc.ResponseForms.proof ι n ν X hmem
    (waveForm ν j f) hG z hz).2.2.2
  simpa only [X, F, waveCLM_apply, ambient] using hr

end

end SigmaModel.MobResponseUpperTools
