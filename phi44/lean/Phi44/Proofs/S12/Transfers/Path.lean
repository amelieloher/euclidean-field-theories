module

public import Phi44.Proofs.S12.Transfers.Gram
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The backward law with the test vector carried along

A transition samples the preceding field and applies the corresponding
link to the test vector. This realizes the conditional square in paper
lines 4052–4068 as a single integral.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

/-- State space of a backward transition on fields and vectors. -/
public abbrev FieldVector (Ch : ObservationChain) (i : ℕ) :=
  TorusField (Ch.extSide i) × (TorusSite (Ch.extSide i) → ℂ)

variable (Ch : ObservationChain) (J : Ch.LinkFamily)
variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hp : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))

private noncomputable def actStep (i : ℕ)
    (p : FieldVector Ch (i + 1) × TorusField (Ch.extSide i)) : FieldVector Ch i :=
  (p.2, act (J i p.1.1 p.2) p.1.2)

include hJ in
private theorem measurable_actStep (i : ℕ) (hi : i ≤ Ch.M) :
    Measurable (actStep Ch J i) := by
  refine measurable_snd.prodMk (Measurable.of_eval fun u => Finset.measurable_sum _ fun v _ => ?_)
  exact ((hJ i hi u v).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).complex_ofReal.mul
    ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))

/-- The conditional transition with its transported vector. -/
public noncomputable def vectorStep (i : ℕ) (hi : i ≤ Ch.M) :
    Kernel (FieldVector Ch (i + 1)) (FieldVector Ch i) :=
  let K : Kernel _ _ := ⟨Ch.stepLaw i hi, hK i hi⟩
  let : IsMarkovKernel K := ⟨hp i hi⟩
  (Kernel.id ×ₖ K.comap Prod.fst measurable_fst).map (actStep Ch J i)

include hJ in
public theorem vectorStep_apply (i : ℕ) (hi : i ≤ Ch.M) (p : FieldVector Ch (i + 1)) :
    vectorStep Ch J hK hp i hi p =
      (Ch.stepLaw i hi p.1).map (fun ψ => (ψ, act (J i p.1 ψ) p.2)) := by
  let K : Kernel _ _ := ⟨Ch.stepLaw i hi, hK i hi⟩
  let : IsMarkovKernel K := ⟨hp i hi⟩
  change (Kernel.id ×ₖ K.comap Prod.fst measurable_fst).map (actStep Ch J i) p = _
  rw [Kernel.map_apply _ (measurable_actStep Ch J hJ i hi), Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_actStep Ch J hJ i hi) measurable_prodMk_left]
  rfl

include hJ in
public theorem vectorStep_markov (i : ℕ) (hi : i ≤ Ch.M) :
    IsMarkovKernel (vectorStep Ch J hK hp i hi) := by
  let K : Kernel _ _ := ⟨Ch.stepLaw i hi, hK i hi⟩
  let : IsMarkovKernel K := ⟨hp i hi⟩
  change IsMarkovKernel ((Kernel.id ×ₖ K.comap Prod.fst measurable_fst).map (actStep Ch J i))
  exact Kernel.IsMarkovKernel.map _ (measurable_actStep Ch J hJ i hi)

/-- The joint law of the initial field and of the full product applied to
the terminal test vector. -/
@[expose] public noncomputable def vectorPath (e : ℕ) : (d : ℕ) → e + d ≤ Ch.M + 1 →
    Kernel (FieldVector Ch (e + d)) (FieldVector Ch e)
  | 0, _ => Kernel.id
  | d + 1, _ => vectorPath e d (by omega) ∘ₖ vectorStep Ch J hK hp (e + d) (by omega)

include hJ in
public theorem vectorPath_markov (e d : ℕ) (h : e + d ≤ Ch.M + 1) :
    IsMarkovKernel (vectorPath Ch J hK hp e d h) := by
  induction d with
  | zero => change IsMarkovKernel Kernel.id; infer_instance
  | succ d ih =>
    let := ih (by omega)
    let := vectorStep_markov Ch J hK hp hJ (e + d) (by omega)
    rw [vectorPath]
    infer_instance

include hJ in
public theorem vectorPath_lintegral_succ (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (p : FieldVector Ch (e + (d + 1))) {F : FieldVector Ch e → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F q ∂vectorPath Ch J hK hp e (d + 1) h p =
      ∫⁻ ψ, ∫⁻ q, F q ∂vectorPath Ch J hK hp e d (by omega) (ψ, act (J (e + d) p.1 ψ) p.2)
        ∂Ch.stepLaw (e + d) (by omega) p.1 := by
  rw [vectorPath, Kernel.lintegral_comp _ _ _ hF, vectorStep_apply Ch J hK hp hJ]
  exact lintegral_map (hF.lintegral_kernel (κ := vectorPath Ch J hK hp e d (by omega)))
    ((measurable_actStep Ch J hJ (e + d) (by omega)).comp measurable_prodMk_left)

include hJ in
/-- The vector marginal gives the conditional Gram form. -/
public theorem vectorPath_gram (e d : ℕ) (h : e + d ≤ Ch.M + 1) (p : FieldVector Ch (e + d)) :
    ∫⁻ q, vectorSq q.2 ∂vectorPath Ch J hK hp e d h p = gramC Ch J e d h p.2 p.1 := by
  induction d with
  | zero => rw [vectorPath, Kernel.id_apply, lintegral_dirac]; rfl
  | succ d ih =>
    rw [vectorPath_lintegral_succ Ch J hK hp hJ _ _ _ _ (by
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).enorm.pow_const _), gramC]
    exact lintegral_congr fun ψ => ih (by omega) _

include hJ in
/-- The field marginal is the usual backward chain, independently of
the test vector carried by the transitions. -/
public theorem vectorPath_field (e d : ℕ) (h : e + d ≤ Ch.M + 1) (p : FieldVector Ch (e + d))
    {F : TorusField (Ch.extSide e) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q.1 ∂vectorPath Ch J hK hp e d h p = Ch.condSqUp e d h F p.1 := by
  induction d with
  | zero => rw [vectorPath, Kernel.id_apply, lintegral_dirac]; rfl
  | succ d ih =>
    have hF' : Measurable (fun q : FieldVector Ch e => F q.1) := hF.comp measurable_fst
    rw [vectorPath_lintegral_succ Ch J hK hp hJ _ _ _ _ hF', ObservationChain.condSqUp]
    exact lintegral_congr fun ψ => ih (by omega) _

end Phi44.Proofs.Transfers
