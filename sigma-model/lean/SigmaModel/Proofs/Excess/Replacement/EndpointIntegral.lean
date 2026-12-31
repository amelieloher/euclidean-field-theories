module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal
import all SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal

/-! Endpoint integration for the retained path in `CountReplace`, L7297–L7300. -/

public section

open MeasureTheory

namespace SigmaModel.ExcessReplacement

open ExcessHilbertSchmidt

private theorem closedPath_cons {X : Type*} {a : ℕ} (k l : X × X → ℝ)
    (x : X) (q : Fin (a + 1) → X) :
    closedPath k l (Fin.cons x q) =
      (∏ i : Fin a, k (q i.castSucc, q i.succ)) *
        (l (q (Fin.last a), x) * k (x, q 0)) := by
  simp only [closedPath, Fin.prod_univ_succ, Fin.castSucc_succ, Fin.cons_succ,
    ← Fin.succ_last, Fin.cons_zero]
  rw [show (0 : Fin (a + 1)).castSucc = (0 : Fin (a + 2)) from rfl,
    Fin.cons_zero]
  ac_rfl

section Integration

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem integral_cons {a : ℕ} {f : (Fin (a + 2) → X) → ℝ} (hf : Continuous f) :
    (∫ q, f q ∂Measure.pi (fun _ => μ)) =
      ∫ q, ∫ x, f (Fin.cons x q) ∂μ ∂Measure.pi (fun _ : Fin (a + 1) => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 2) => X) 0
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (μ.prod (Measure.pi fun _ : Fin (a + 1) => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (a + 2) => μ) 0
  have hcons (p : X × (Fin (a + 1) → X)) : e.symm p = Fin.cons p.1 p.2 := by
    funext i
    change Fin.insertNth (α := fun _ => X) 0 p.1 p.2 i = _
    rw [Fin.insertNth_zero]
    rfl
  let F (p : X × (Fin (a + 1) → X)) := f (Fin.cons p.1 p.2)
  have hF : Continuous F := by
    apply hf.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous (Prod.fst : X × (Fin (a + 1) → X) → X))
    · simpa only [Fin.cons_succ] using! (continuous_apply j).comp continuous_snd
  calc
    _ = ∫ q, F (e q) ∂Measure.pi (fun _ => μ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        change f q = f (Fin.cons (e q).1 (e q).2)
        rw [← hcons, e.symm_apply_apply]
    _ = ∫ p, F p ∂μ.prod (Measure.pi fun _ => μ) :=
      he.integral_comp e.measurableEmbedding F
    _ = _ := integral_prod_symm _ (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem integral_closedPath_succ {a : ℕ} {k l : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) :
    (∫ q, closedPath (a := a + 1) k l q ∂Measure.pi (fun _ => μ)) =
      ∫ q, closedPath (a := a) k (composeRows μ l k) q ∂Measure.pi (fun _ => μ) := by
  rw [integral_cons (continuous_closedPath hk hl)]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    simp only [closedPath_cons, integral_const_mul]
    rfl

private theorem continuous_composeRows {k l : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) : Continuous (composeRows μ k l) := by
  have hc : Continuous (Function.uncurry (fun (p : X × X) (x : X) =>
      k (p.1, x) * l (x, p.2))) := by
    fun_prop
  change Continuous (fun p : X × X => ∫ x, k (p.1, x) * l (x, p.2) ∂μ)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ

private theorem integral_composeRows_mul {k l m : X × X → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hm : Continuous m) :
    (∫ p, m p * composeRows μ l k (p.2, p.1) ∂μ.prod μ) =
      ∫ p, composeRows μ k m p * l (p.2, p.1) ∂μ.prod μ := by
  have continuous_left : Continuous (fun p : X × X =>
      m p * composeRows μ l k (p.2, p.1)) :=
    hm.mul ((continuous_composeRows hl hk).comp continuous_swap)
  have continuous_right : Continuous (fun p : X × X =>
      composeRows μ k m p * l (p.2, p.1)) :=
    (continuous_composeRows hk hm).mul (hl.comp continuous_swap)
  rw [integral_prod_symm _ (continuous_left.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),
    integral_prod_symm _ (continuous_right.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    let F (x y : X) := m (x, z) * (l (z, y) * k (y, x))
    have hc : Continuous (Function.uncurry F) := by
      dsimp [Function.uncurry, F]
      fun_prop
    simp only [composeRows, ← integral_const_mul, ← integral_mul_const]
    calc
      (∫ x, ∫ y, F x y ∂μ ∂μ) = ∫ y, ∫ x, F x y ∂μ ∂μ :=
        integral_integral_swap (hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => by
          dsimp [F]
          ring)

end Integration

private theorem integral_closedPath_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (k l : X × X → ℝ) :
    (∫ q, closedPath (a := 1) k l q ∂Measure.pi (fun _ => μ)) =
      ∫ p, k p * l (p.2, p.1) ∂μ.prod μ := by
  let e := MeasurableEquiv.piFinTwo (fun _ => X)
  have he := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  calc
    _ = ∫ q, k (e q) * l ((e q).2, (e q).1) ∂Measure.pi (fun _ => μ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        simp only [closedPath, Fin.prod_univ_one, MeasurableEquiv.piFinTwo_apply, e]
        rfl
    _ = _ := he.integral_comp e.measurableEmbedding (fun p => k p * l (p.2, p.1))

/-- Integrating the intermediate retained rows leaves the powered kernel on the endpoints. -/
theorem integral_stripWeight {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    [IsProbabilityMeasure (productUnif (Fin w) n)] (j : ℕ)
    (l : Row n w × Row n w → ℝ) (hl : Continuous l) :
    let μ := productUnif (Fin w) n
    (∫ q, D.stripWeight (a := j + 1) (fun x y => l (x, y)) q ∂Measure.pi (fun _ => μ)) =
      ∫ p, D.kernel (j + 1) p.1 p.2 * l (p.2, p.1) ∂μ.prod μ := by
  change (∫ q, closedPath (a := j + 1) (fun p => D.kernel 1 p.1 p.2) l q
    ∂Measure.pi (fun _ => productUnif (Fin w) n)) = _
  induction j generalizing l with
  | zero => exact integral_closedPath_one _ _
  | succ j ih =>
    have hk := continuous_kernel D le_rfl
    rw [integral_closedPath_succ hk hl, ih _ (continuous_composeRows hl hk),
      integral_composeRows_mul hk hl (continuous_kernel D (by omega : 1 ≤ j + 1)),
      kernel_succ_left D j]

end SigmaModel.ExcessReplacement
