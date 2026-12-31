module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Prod

/-! Marginals and permutation invariance of products of probability measures. -/

open MeasureTheory

namespace KPZ

public theorem measurePreserving_firstPair (n : ℕ) (A : Measure Plane) [IsProbabilityMeasure A] :
    MeasurePreserving (fun X : Fin (n + 2) → Plane => (X 0, X 1))
      (Measure.pi fun _ => A) (A.prod A) := by
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    (finSumFinEquiv : Fin 2 ⊕ Fin n ≃ Fin (2 + n)).trans (finCongr (Nat.add_comm 2 n))
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => A) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2) => Plane) e)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin n => A)
  have h₃ := measurePreserving_fst (μ := Measure.pi (fun _ : Fin 2 => A))
    (ν := Measure.pi (fun _ : Fin n => A))
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 => A)).comp (h₃.comp (h₂.comp h₁))

public theorem integral_pi_permute {m : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    (e : Equiv.Perm (Fin m)) (g : (Fin m → Plane) → ℝ) :
    (∫ X, g (X ∘ e) ∂Measure.pi (fun _ : Fin m => A)) =
    ∫ X, g X ∂Measure.pi (fun _ : Fin m => A) :=
  (measurePreserving_piCongrLeft (fun _ : Fin m => A) e).symm.integral_comp' g

end KPZ
