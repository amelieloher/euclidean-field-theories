module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal

/-! # Integrating a path with its two endpoints retained (L7818, L7834)

The intermediate rows integrate to the iterated kernel by Fubini.
-/

public section

open MeasureTheory

namespace SigmaModel.PointAxial

open ExcessHilbertSchmidt

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_cons (m : ℕ) :
    Continuous (fun p : X × (Fin m → X) =>
      Fin.cons (α := fun _ : Fin (m + 1) => X) p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (continuous_fst : Continuous (fun p : X × (Fin m → X) => p.1))
  · simpa only [Fin.cons_succ, Function.comp_def] using ((continuous_apply j).comp
      (continuous_snd : Continuous (fun p : X × (Fin m → X) => p.2)))

private theorem integral_cons {m : ℕ} {f : (Fin (m + 1) → X) → ℝ}
    (hf : Continuous f) :
    (∫ q, f q ∂Measure.pi (fun _ => μ)) =
      ∫ x, ∫ q, f (Fin.cons x q) ∂Measure.pi (fun _ => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm e
  have heq (p : X × (Fin m → X)) : e.symm p = Fin.cons p.1 p.2 := by
    rw [show e.symm p = Fin.insertNth 0 p.1 p.2 from rfl, Fin.insertNth_zero]
    rfl
  rw [← he.integral_comp' f]
  change (∫ p, f (e.symm p) ∂μ.prod (Measure.pi fun _ => μ)) = _
  simp only [heq]
  exact integral_prod _ ((hf.comp (continuous_cons m)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

private theorem integral_cons_swap {m : ℕ} {f : (Fin (m + 1) → X) → ℝ}
    (hf : Continuous f) :
    (∫ q, f q ∂Measure.pi (fun _ => μ)) =
      ∫ q, ∫ x, f (Fin.cons x q) ∂μ ∂Measure.pi (fun _ => μ) := by
  rw [integral_cons hf]
  exact integral_integral_swap
    ((hf.comp (continuous_cons m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private def openPath {m : ℕ} (k : X × X → ℝ) (q : Fin (m + 1) → X) : ℝ :=
  ∏ i : Fin m, k (q i.castSucc, q i.succ)

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem openPath_cons {m : ℕ} (k : X × X → ℝ)
    (x : X) (q : Fin (m + 1) → X) :
    openPath k (Fin.cons x q) = k (x, q 0) * openPath k q := by
  simp [openPath, Fin.prod_univ_succ]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_openPath {m : ℕ} {k : X × X → ℝ} (hk : Continuous k) :
    Continuous (openPath (m := m) k) := by
  unfold openPath
  fun_prop

private theorem integral_path_from (K : ℕ → X × X → ℝ)
    (hK : ∀ j, Continuous (K j))
    (hstep : ∀ j (p : X × X),
      (∫ z, K j (p.1, z) * K 0 (z, p.2) ∂μ) = K (j + 1) p)
    (g : X → ℝ) (hg : Continuous g) (m a : ℕ) (x : X) :
    (∫ q : Fin (m + 1) → X, K a (x, q 0) * openPath (K 0) q * g (q (Fin.last m))
      ∂Measure.pi (fun _ => μ)) = ∫ y, K (a + m) (x, y) * g y ∂μ := by
  induction m generalizing a with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) X
    have he := measurePreserving_funUnique (α := Fin 1) μ
    rw [← he.integral_comp' (fun y => K (a + 0) (x, y) * g y)]
    apply integral_congr_ae
    filter_upwards with q
    simp [openPath, show (Fin.last 0 : Fin 1) = 0 from rfl]
  | succ m ih =>
    have hcont : Continuous (fun q : Fin (m + 2) → X =>
        K a (x, q 0) * openPath (K 0) q * g (q (Fin.last (m + 1)))) := by
      have := continuous_openPath (m := m + 1) (hK 0)
      fun_prop
    rw [integral_cons_swap hcont, show a + (m + 1) = a + 1 + m by omega, ← ih (a + 1)]
    apply integral_congr_ae
    filter_upwards with q
    simp only [openPath_cons, Fin.cons_zero, Fin.cons_last]
    simp only [← mul_assoc, integral_mul_const]
    rw [show (∫ z, K a (x, z) * K 0 (z, q 0) ∂μ) =
      K (a + 1) (x, q 0) from hstep a (x, q 0)]

/-- Integrate the intermediate vertices of a nonempty path, retaining a function
of both endpoints. The first kernel in the sequence is the one-step kernel. -/
theorem integral_path_endpoints (K : ℕ → X × X → ℝ)
    (hK : ∀ j, Continuous (K j))
    (hstep : ∀ j (p : X × X),
      (∫ z, K j (p.1, z) * K 0 (z, p.2) ∂μ) = K (j + 1) p)
    (F : X × X → ℝ) (hF : Continuous F) (m : ℕ) :
    (∫ q : Fin (m + 2) → X, F (q 0, q (Fin.last (m + 1))) *
      (∏ i : Fin (m + 1), K 0 (q i.castSucc, q i.succ))
      ∂Measure.pi (fun _ => μ)) =
      ∫ p : X × X, F p * K m p ∂μ.prod μ := by
  change (∫ q : Fin (m + 2) → X, F (q 0, q (Fin.last (m + 1))) * openPath (K 0) q
    ∂Measure.pi (fun _ => μ)) = _
  have hcont : Continuous (fun q : Fin (m + 2) → X =>
      F (q 0, q (Fin.last (m + 1))) * openPath (K 0) q) := by
    have := continuous_openPath (m := m + 1) (hK 0)
    fun_prop
  rw [integral_cons hcont, integral_prod (fun p => F p * K m p)
    ((hF.mul (hK m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [openPath_cons, Fin.cons_zero, Fin.cons_last]
  calc
    _ = ∫ q : Fin (m + 1) → X, K 0 (x, q 0) * openPath (K 0) q *
          F (x, q (Fin.last m)) ∂Measure.pi (fun _ => μ) := by
      apply integral_congr_ae
      filter_upwards with q
      ring
    _ = ∫ y, K m (x, y) * F (x, y) ∂μ := by
      simpa only [zero_add] using integral_path_from K hK hstep
        (fun y => F (x, y)) (by fun_prop) m 0 x
    _ = _ := by simp only [mul_comm]

end SigmaModel.PointAxial
