module

public import Phi44.Proofs.S12.Metric.ReverseData

/-!
# Transported form recursion on native step types

The quantitative estimates of paper lines 3953 and 3975 are read
on the native fine and coarse sides of a single step. The reversed
chain uses the same law and link after transporting the indices.
-/

open Filter MeasureTheory Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']

private theorem metric_native_cast_measurable {a a' : ℕ} (h : a = a') :
    Measurable (castField h) := by subst a'; exact measurable_id

private theorem metric_native_conditionalLaw_cast (h : N = N')
    (V : TorusField (b * N) → ℝ) (s : TorusField N) :
    conditionalLaw b (transportEnergy (congrArg (b * ·) h) V) (castField h s) =
      (conditionalLaw b V s).map (castField (congrArg (b * ·) h)) := by
  subst N'
  exact Measure.map_id.symm

private theorem metric_cast_site_eq {a a' : ℕ} (h : a = a') (u : TorusSite a) :
    (Equiv.cast (congrArg TorusSite h)) u = castSite h u := by
  subst a'
  rfl

/-- The reversed form of any depth on a given equal side. -/
@[expose] public def metric_native_form {N' N : ℕ} (h : N = N')
    (Q : TorusField N' → Matrix (TorusSite N') (TorusSite N') ℝ)
    (φ : TorusField N) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => Q (castField h φ) (castSite h x) (castSite h y)

/-- The one-step transported form equation and integrability on the
native fine and coarse sites. -/
public theorem metric_reverse_form_step_native (C : ObservationChain) (J : C.LinkFamily)
    (e n d j : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d < n)
    (hj : e + (n - (d + 1)) = j + 1)
    (hs : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (hInt : ∀ s y z, Integrable (fun φ =>
      (((transferReverseLink C J e n he hn d) s φ)ᵀ * Q (d + 1) φ *
        (transferReverseLink C J e n he hn d) s φ) y z)
      (conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) s))
    (s : TorusField (C.side (j + 1))) (y z : TorusSite (C.side (j + 1))) :
    let Qfine := metric_native_form (congrArg (C.b * ·) hs) (Q (d + 1))
    let Jl := metric_native_link C J j (by omega)
    let F := fun φ => ((Jl s φ)ᵀ * Qfine φ * Jl s φ) y z
    let μ := conditionalLaw C.b (C.stepEnergy j (by omega)) s
    Integrable F μ ∧ metric_native_form hs (Q d) s y z =
      ((C.b : ℝ) ^ 2)⁻¹ * ∫ φ, F φ ∂μ := by
  intro Qfine Jl F μ
  let G := fun ψ =>
    (((transferReverseLink C J e n he hn d) (castField hs s) ψ)ᵀ * Q (d + 1) ψ *
      (transferReverseLink C J e n he hn d) (castField hs s) ψ) (castSite hs y) (castSite hs z)
  have hec := metric_reverse_energy_step C e n d j he hn hd hj hs
  have hμ : conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) (castField hs s) =
      μ.map (castField (congrArg (C.b * ·) hs)) := by
    rw [hec, metric_native_conditionalLaw_cast]
  have hi : Integrable G (μ.map (castField (congrArg (C.b * ·) hs))) :=
    hμ ▸ hInt (castField hs s) (castSite hs y) (castSite hs z)
  have hstep := hQ.step d hd (castField hs s) (castSite hs y) (castSite hs z)
  change metric_native_form hs (Q d) s y z = _ * ∫ φ, G φ ∂_ at hstep
  rw [hμ] at hstep
  have hm := metric_native_cast_measurable (congrArg (C.b * ·) hs)
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable] at hstep
  have hF : F = G ∘ castField (congrArg (C.b * ·) hs) := by
    funext φ
    let xeq := congrArg (C.b * ·) hs
    let E : TorusSite (C.b * C.side (j + 1)) ≃ TorusSite (C.b * chainSide C.b (C.extSide (e + n)) d) :=
      Equiv.cast (congrArg TorusSite xeq)
    have hE (u) : E u = castSite xeq u := metric_cast_site_eq xeq u
    simp only [F, G, Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    rw [← Equiv.sum_comp E]
    refine sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp E]
    refine sum_congr rfl fun u _ => ?_
    simp only [hE, Qfine, metric_native_form, Matrix.of_apply, Jl,
      metric_reverse_link_step C J e n d j he hn hd hj hs]
  rw [hF]
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mp hi, hstep⟩

end Phi44.Proofs
