module

public import KPZ.Proofs.Sec07.Ordered.Pairing

/-! Composition of ordered actions using the prediction at the common endpoint. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Height}

/-- The default test is the increment. Other tests are evaluated at the indicated endpoint. -/
def endpointTest (X : Ω → Height) (I : Ω → ℝ) : Option (Lp ℝ 2 μ) → Ω → ℝ
  | none => I
  | some g => g ∘ X

theorem endpointTest_memLp {X : Ω → Height} {I : Ω → ℝ}
    (hX : MeasurePreserving X P μ) (hI : MemLp I 2 P) (f : Option (Lp ℝ 2 μ)) :
    MemLp (endpointTest X I f) 2 P := by
  cases f with
  | none => exact hI
  | some g => exact (Lp.memLp g).comp_measurePreserving hX

/-- Predictions from the start of an interval, for the increment or the terminal field test. -/
def Entries.predict {X Y : Ω → Height} {I : Ω → ℝ} (e : Entries P μ X Y I) :
    Option (Lp ℝ 2 μ) → Lp ℝ 2 μ
  | none => e.minus
  | some g => e.transition g

theorem Entries.predict_pair {X Y : Ω → Height} {I : Ω → ℝ} (e : Entries P μ X Y I)
    (f : Lp ℝ 2 μ) (g : Option (Lp ℝ 2 μ)) :
    ⟪f, e.predict g⟫_ℝ = ∫ ω, f (X ω) * endpointTest Y I g ω ∂P := by
  cases g with
  | none => exact e.minus_pair f
  | some g => exact e.transition_pair f g

theorem Entries.concat {X Y Z : Ω → Height} {I J : Ω → ℝ}
    (e : Entries P μ X Y I) (e' : Entries P μ Y Z J)
    (e'' : Entries P μ X Z (I + J))
    (hX : MeasurePreserving X P μ) (hZ : MeasurePreserving Z P μ)
    (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hcross : ∀ f g : Option (Lp ℝ 2 μ),
      (∫ ω, endpointTest X I f ω * endpointTest Z J g ω ∂P) =
        ∫ ω, endpointTest X I f ω * e'.predict g (Y ω) ∂P) :
    e''.action = e.action ∘ e'.action := by
  apply Entries.action_comp e e' e''
  · apply ext_inner_left ℝ
    intro f
    have hf := (Lp.memLp f).comp_measurePreserving hX
    have hc := hcross (some f) none
    change (∫ ω, f (X ω) * J ω ∂P) = ∫ ω, f (X ω) * e'.minus (Y ω) ∂P at hc
    rw [inner_add_right, e''.minus_pair, e.minus_pair, e.transition_pair, ← hc]
    simp_rw [Pi.add_apply, mul_add]
    exact integral_add (integrable_mul_of_memLp_two hf hI) (integrable_mul_of_memLp_two hf hJ)
  · intro g
    have hg := (Lp.memLp g).comp_measurePreserving hZ
    have hc := hcross none (some g)
    change (∫ ω, I ω * g (Z ω) ∂P) = ∫ ω, I ω * e'.transition g (Y ω) ∂P at hc
    rw [e''.plus_pair, e'.plus_pair, e.plus_pair, ← hc, add_comm (∫ ω, J ω * g (Z ω) ∂P)]
    simp_rw [Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_of_memLp_two hI hg) (integrable_mul_of_memLp_two hJ hg)
  · intro g
    apply ext_inner_left ℝ
    intro f
    rw [e''.transition_pair, e.transition_pair]
    exact hcross (some f) (some g)
  · have hIJ := integrable_mul_of_memLp_two hI hJ
    have hII : Integrable (fun ω => I ω ^ 2) P := by
      simpa only [pow_two] using integrable_mul_of_memLp_two hI hI
    have hJJ : Integrable (fun ω => J ω ^ 2) P := by
      simpa only [pow_two] using integrable_mul_of_memLp_two hJ hJ
    have hs (ω : Ω) : (I + J) ω ^ 2 = (I ω ^ 2 + J ω ^ 2) + 2 * (I ω * J ω) := by
      rw [Pi.add_apply]
      ring
    rw [show (fun ω => (I + J) ω ^ 2) = _ from funext hs,
      integral_add (show Integrable (fun ω => I ω ^ 2 + J ω ^ 2) P from hII.add hJJ)
        (hIJ.const_mul 2), integral_add hII hJJ, integral_const_mul,
      e.plus_pair]
    have hc := hcross none none
    change (∫ ω, I ω * J ω ∂P) = ∫ ω, I ω * e'.minus (Y ω) ∂P at hc
    rw [← hc]
    ring

end KPZ.OrderedProof
