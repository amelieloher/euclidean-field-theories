module

public import SigmaModel.Defs.Euclid.Parameters
public import SigmaModel.Statements.Stiff.RegularParts
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# `RegularJetEstimate`: diameters, moments of a Gaussian tail and the constant field

P2:L2637–2641, L2717 and L2736. Elementary facts used for the decay of the jets: the diameter
of a list of sites, polynomial moments of a norm with a Gaussian tail, and the data of the
conditional step at the constant field of the pole.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.RegularJetEstimate

/-! ### The diameter of a list -/

private theorem foldl_max_spec {S : Type} (f : S → ℝ) (xs : List S) (r : ℝ) :
    r ≤ xs.foldl (fun t y => max t (f y)) r ∧
      (∀ y ∈ xs, f y ≤ xs.foldl (fun t y => max t (f y)) r) ∧
      ∀ B, r ≤ B → (∀ y ∈ xs, f y ≤ B) → xs.foldl (fun t y => max t (f y)) r ≤ B := by
  induction xs generalizing r with
  | nil => exact ⟨le_rfl, by simp, fun B h _ => h⟩
  | cons a xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max r (f a))
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_, fun B hr h => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy
    · exact h3 B (max_le hr (h a (by simp))) fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem foldl_diam_spec {S : Type} [PseudoMetricSpace S] (zs xs : List S) (r : ℝ) :
    r ≤ xs.foldl (fun r x => zs.foldl (fun t y => max t (dist x y)) r) r ∧
      (∀ x ∈ xs, ∀ y ∈ zs,
        dist x y ≤ xs.foldl (fun r x => zs.foldl (fun t y => max t (dist x y)) r) r) ∧
      ∀ B, r ≤ B → (∀ x ∈ xs, ∀ y ∈ zs, dist x y ≤ B) →
        xs.foldl (fun r x => zs.foldl (fun t y => max t (dist x y)) r) r ≤ B := by
  induction xs generalizing r with
  | nil => exact ⟨le_rfl, by simp, fun B h _ => h⟩
  | cons a xs ih =>
    obtain ⟨s1, s2, s3⟩ := foldl_max_spec (dist a) zs r
    obtain ⟨h1, h2, h3⟩ := ih (zs.foldl (fun t y => max t (dist a y)) r)
    refine ⟨s1.trans h1, fun x hx y hy => ?_, fun B hr h => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (s2 y hy).trans h1
      · exact h2 x hx y hy
    · exact h3 B (s3 B hr (h a (by simp))) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem dist_le_euclidDiameter {S : Type} [PseudoMetricSpace S] {xs : List S} {x y : S}
    (hx : x ∈ xs) (hy : y ∈ xs) : dist x y ≤ euclidDiameter xs :=
  (foldl_diam_spec xs xs 0).2.1 x hx y hy

theorem euclidDiameter_nonneg' {S : Type} [PseudoMetricSpace S] (xs : List S) :
    0 ≤ euclidDiameter xs := (foldl_diam_spec xs xs 0).1

theorem euclidDiameter_le' {S : Type} [PseudoMetricSpace S] {xs : List S} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, dist x y ≤ B) : euclidDiameter xs ≤ B :=
  (foldl_diam_spec xs xs 0).2.2 B hB h

theorem euclidDiameter_perm {S : Type} [PseudoMetricSpace S] {xs ys : List S}
    (h : xs.Perm ys) : euclidDiameter xs = euclidDiameter ys := by
  refine le_antisymm (euclidDiameter_le' (euclidDiameter_nonneg' _) fun x hx y hy => ?_)
    (euclidDiameter_le' (euclidDiameter_nonneg' _) fun x hx y hy => ?_)
  · exact dist_le_euclidDiameter (h.subset hx) (h.subset hy)
  · exact dist_le_euclidDiameter (h.symm.subset hx) (h.symm.subset hy)

/-! ### Moments from a Gaussian tail -/

/-- Polynomial moments of a nonnegative variable with a Gaussian tail are bounded by constants
which depend on the tail only. -/
theorem moment_of_tail {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) {q : ℝ} (hq : 0 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ),
      (∀ z, 0 ≤ f z) → AEMeasurable f μ →
      (∀ u : ℝ, 0 ≤ u → μ {z | u < f z} ≤ ENNReal.ofReal (A * Real.exp (-c * u^2))) →
      ∫⁻ z, ENNReal.ofReal (f z ^ q) ∂μ ≤ ENNReal.ofReal K := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-c * t^2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := q - 1) (by linarith)
    exact h
  set I := ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-c * t^2) with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
  refine ⟨q * (A * I), by positivity, ?_⟩
  intro Ω _ μ f hf hfm htail
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hf) hfm hq,
    ENNReal.ofReal_mul hq.le]
  refine mul_le_mul' le_rfl ?_
  have hle : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < f a} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (A * (t ^ (q - 1) * Real.exp (-c * t^2))) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    refine (mul_le_mul' (htail t ht0) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine (setLIntegral_mono' measurableSet_Ioi hle).trans ?_
  rw [hI, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul A)]
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
  exact mul_nonneg hA (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))

/-! ### The constant field -/

variable {d : ℕ}

theorem norm_poleSpin : ‖(poleSpin d : Amb (d+1))‖ = 1 := by simp [poleSpin]

theorem normalizedExtension_spin {X : Type*} {n : ℕ} {E : Type*} [Zero E]
    (U : Config X n → E) (q : Config X n) :
    normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  have hn : ∀ x, ‖(q x : Amb n)‖ = 1 := fun x => by
    simp
  have h : ∀ x, (q x : Amb n) ≠ 0 := fun x h0 => by
    have h1 := hn x
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold normalizedExtension
  rw [dite_eq_left h]
  congr 1
  funext x
  refine Subtype.ext ?_
  change hat (q x : Amb n) = (q x : Amb n)
  rw [hat, hn, inv_one, one_smul]

theorem pole_mem_chart {R : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (fun _ => poleSpin d : Config (Site R R) (d+1)) ∈ chart τ := fun e => by
  simpa [chord] using hτ

variable {g : Grid}

theorem pred_pole (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a) :
    D.pred (fun _ => poleSpin d) = fun _ => (poleSpin d : Amb (d+1)) := by
  funext x
  have hsum : ∑ Y, g.P D.φ D.incoming.K x Y = 1 := hP.2.2.2.2.1 x
  have h : g.predict D.φ D.incoming.K (fun _ => poleSpin d) x = (poleSpin d : Amb (d+1)) := by
    unfold Grid.predict
    rw [← Finset.sum_smul, hsum, one_smul]
  change hat (g.predict D.φ D.incoming.K (fun _ => poleSpin d) x) = _
  rw [h, hat, norm_poleSpin, inv_one, one_smul]

theorem inner_pole_frame (x : g.X) (u : Amb d) :
    inner ℝ (poleSpin d : Amb (d+1)) (poleFrame d g.X x u) = 0 := by
  change inner ℝ (poleSpin d : Amb (d+1)) (poleEmbed d u) = 0
  simp [poleSpin, EuclideanSpace.inner_single_left]

theorem isFrame_pole (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a) :
    Stiff.IsFrame (D.pred (fun _ => poleSpin d)) (poleFrame d g.X) := by
  intro x
  rw [pred_pole D hP]
  exact ⟨norm_poleSpin, ⟨poleEmbed d, rfl⟩, inner_pole_frame x⟩

theorem localFrame_pole (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a) :
    D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) (fun _ => poleSpin d) =
      poleFrame d g.X := by
  funext x u
  unfold ConditionalData.localFrame transport
  rw [pred_pole D hP]
  simp only [inner_pole_frame, zero_div, zero_smul, sub_zero]

/-- At the constant field the ambient family is the potential in the pole frame. -/
theorem ambientFamily_pole (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a) :
    D.ambientFamily (fun _ => poleSpin d) (poleFrame d g.X) none
        (fieldCoord (fun _ => poleSpin d)) =
      D.W (fun _ => poleSpin d) (poleFrame d g.X) := by
  funext z
  have h : coordField (fieldCoord (fun _ : g.Y => poleSpin d)) =
      fun _ => (poleSpin d : Amb (d+1)) := rfl
  unfold ConditionalData.ambientFamily
  rw [h, normalizedExtension_spin (fun V' => D.family (fun _ => poleSpin d) (poleFrame d g.X)
    none V' z) (fun _ => poleSpin d)]
  change D.W (fun _ => poleSpin d) (D.localFrame _ _ _) z = _
  rw [localFrame_pole D hP]

end SigmaModel.RegularJetEstimate
