module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Compact.Minimum.LinearCompose
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Lift.Edge.Euclidean
public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment

/-!
# ConditionalInverse: coordinate forms of the localized derivatives
P2:L2528–2531, P2:L2559–2562 and P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private theorem coordDeriv2_at {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (a c : I) (hf : ContDiffAt ℝ 2 f z) :
    Bg.coordDeriv c (Bg.coordDeriv a f) z =
      iteratedFDeriv ℝ 2 f z ![Pi.single c 1, Pi.single a 1] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  unfold Bg.coordDeriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  rw [fderiv_clm_apply hfd (differentiableAt_const (Pi.single a (1 : ℝ) : I → ℝ))]
  simp [Fin.init]

/-- A unit fine direction is the corresponding coordinate insertion. -/
theorem fine_coordinate_slot {g : Grid} {d : ℕ} (x : g.X) (k : Fin d) :
    (fun c : EuclidCoord g.X d =>
      if c.1 = x then (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : Amb d) c.2 else 0) =
      Pi.single (x,k) 1 := by
  classical
  funext c
  rcases c with ⟨y, j⟩
  by_cases hy : y = x <;> by_cases hj : j = k <;>
    simp [hy, hj]

private theorem pure_fine_iterated {g : Grid} {d m : ℕ}
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d) (I : Fin m → EuclidCoord g.X d)
    (hs : ContDiffAt ℝ m
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    conditionalJet F V z (fun i => Sum.inl (I i).1)
        (fun i => (WithLp.toLp 2 (Pi.single (I i).2 1), 0)) =
      iteratedFDeriv ℝ m (F V) z (fun i => Pi.single (I i) 1) := by
  let P := (g.Y → Amb (d+1)) × EuclidCoords g.X d
  let V₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1))
  let f := fun p : P => normalizedExtension (fun V' => F V' p.2) p.1
  let F' : P → ℝ := fun p => f (p + (V₀, 0))
  let i : EuclidCoords g.X d →L[ℝ] P := ContinuousLinearMap.inr ℝ _ _
  have hp : i z + (V₀,0) = (V₀,z) := by
    change (0+V₀,z+0) = _
    simp
  have hs' : ContDiffAt ℝ m F' (i z) := by
    have h : ContDiffAt ℝ m f (i z + (V₀,0)) := hp ▸ hs
    exact h.comp (i z) (by fun_prop : ContDiffAt ℝ m (fun p : P => p + (V₀,0)) (i z))
  have hFi : F' ∘ i = F V := by
    funext u
    change f (0+V₀,u+0) = _
    rw [zero_add, add_zero]
    exact CompactMinimumTools.normalizedExtension_coe _ V
  have h := CompactMinimumTools.iteratedFDeriv_comp_linear_at i F' z m hs'
    (fun j => Pi.single (I j) 1)
  change iteratedFDeriv ℝ m (F' ∘ i) z _ =
    iteratedFDeriv ℝ m (fun p => f (p + (V₀,0))) (i z) _ at h
  rw [hFi, iteratedFDeriv_comp_add_right, hp] at h
  unfold conditionalJet
  simp only [fine_coordinate_slot]
  exact h.symm

/-- Pure coordinate smoothness follows by restricting the jointly smooth potential. -/
theorem smooth_fine {g : Grid} {d : ℕ} {m : WithTop ℕ∞}
    {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ} {V : Config g.Y (d+1)}
    {z : EuclidCoords g.X d}
    (hs : ContDiffAt ℝ m
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    ContDiffAt ℝ m (F V) z := by
  have h := hs.comp z (by fun_prop : ContDiffAt ℝ m
    (fun u : EuclidCoords g.X d => ((fun Y => (V Y : Amb (d+1))), u)) z)
  convert h using 1
  funext u
  exact (CompactMinimumTools.normalizedExtension_coe (fun W => F W u) V).symm

/-- The first pure fine jet reads one coordinate of the ordinary gradient. -/
theorem pure_fine_jet_one {g : Grid} {d : ℕ} (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d) (x : g.X) (k : Fin d)
    (hs : ContDiffAt ℝ 1
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    conditionalJet F V z ![Sum.inl x] ![(WithLp.toLp 2 (Pi.single k 1), 0)] =
      euclidGrad (F V) z (x,k) := by
  have h := pure_fine_iterated F V z ![(x,k)] hs
  rw [euclidGrad, Bg.coordDeriv]
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h
  convert h using 2 <;> funext i <;> fin_cases i <;> rfl

/-- The second pure fine jet gives one entry of the ordinary Hessian. -/
theorem pure_fine_jet_two {g : Grid} {d : ℕ} (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d) (x y : g.X) (k l : Fin d)
    (hs : ContDiffAt ℝ 2
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    conditionalJet F V z ![Sum.inl y, Sum.inl x]
        ![(WithLp.toLp 2 (Pi.single l 1), 0), (WithLp.toLp 2 (Pi.single k 1), 0)] =
      euclidHess (F V) z (x,k) (y,l) := by
  have h := pure_fine_iterated F V z ![(y,l), (x,k)] hs
  rw [euclidHess, coordDeriv2_at _ _ _ _ (smooth_fine hs)]
  convert h using 2 <;> funext i <;> fin_cases i <;> rfl

open Filter in
open scoped Topology in
private theorem coordDeriv3_at {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (a c e : I) (hf : ContDiffAt ℝ 3 f z) :
    Bg.coordDeriv e (Bg.coordDeriv c (Bg.coordDeriv a f)) z =
      iteratedFDeriv ℝ 3 f z ![Pi.single e 1, Pi.single c 1, Pi.single a 1] := by
  have hv : Bg.coordDeriv c (Bg.coordDeriv a f) =ᶠ[𝓝 z] fun u =>
      iteratedFDeriv ℝ 2 f u ![Pi.single c 1, Pi.single a 1] := by
    filter_upwards [hf.eventually (by simp)] with u hu
    exact coordDeriv2_at f u a c (hu.of_le (by norm_num))
  let Q := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => I → ℝ) ℝ
    ![Pi.single c 1, Pi.single a 1]
  have h12 : (1 : WithTop ℕ∞) + 2 ≤ 3 := by
    exact_mod_cast (show (1 : ℕ) + 2 ≤ 3 by decide)
  have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) z :=
    (hf.iteratedFDeriv_right (i := 2) h12).differentiableAt one_ne_zero
  change fderiv ℝ (Bg.coordDeriv c (Bg.coordDeriv a f)) z (Pi.single e 1) = _
  rw [hv.fderiv_eq, iteratedFDeriv_succ_apply_left]
  change fderiv ℝ (⇑Q ∘ iteratedFDeriv ℝ 2 f) z (Pi.single e 1) = _
  rw [((Q.hasFDerivAt).comp z hfd.hasFDerivAt).fderiv]
  rfl

/-- A third pure fine jet reads a coordinate derivative of a Hessian entry. -/
theorem pure_fine_jet_three {g : Grid} {d : ℕ} (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d) (x y w : g.X) (k l i : Fin d)
    (hs : ContDiffAt ℝ 3
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    conditionalJet F V z ![Sum.inl w, Sum.inl y, Sum.inl x]
        ![(WithLp.toLp 2 (Pi.single i 1), 0), (WithLp.toLp 2 (Pi.single l 1), 0),
          (WithLp.toLp 2 (Pi.single k 1), 0)] =
      Bg.coordDeriv (w,i) (fun u => euclidHess (F V) u (x,k) (y,l)) z := by
  have h := pure_fine_iterated F V z ![(w,i), (y,l), (x,k)] hs
  simp only [euclidHess]
  rw [coordDeriv3_at _ _ _ _ _ (smooth_fine hs)]
  convert h using 2 <;> funext j <;> fin_cases j <;> rfl

/-- Scalar moment estimates sum to a Hilbert block estimate. -/
theorem block_lp_of_components {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) (f : Ω → EuclideanSpace ℝ I)
    (A : I → ℝ)
    (h : ∀ i, MemLp (fun z => f z i) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z i) ≤ A i) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ ∑ i, A i := by
  have hm : MemLp f (p : ℝ≥0∞) μ := MemLp.of_eval_piLp fun k => (h k).1
  exact EuclidPair.sum_majorant_lp hp hm.aestronglyMeasurable (fun i z => |f z i|) A
    (fun i => by
      have h₁ := (h i).1
      have hh : (fun z => |f z i|) = (fun z => ‖f z i‖) := by simp [Real.norm_eq_abs]
      rw [hh, lpNorm_norm h₁.aestronglyMeasurable]
      exact ⟨h₁.norm, (h i).2⟩)
    (fun z => LiftEdge.norm_le_sum_abs (f z))

/-- The coordinate unit vector is an admissible spin-jet direction. -/
theorem norm_direction {d : ℕ} (k : Fin d) :
    ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : Amb d)‖ = 1 := by
  classical
  change ‖(PiLp.single 2 k (1 : ℝ) : Amb d)‖ = 1
  rw [PiLp.norm_single, norm_one]

/-- A one-jet estimate transfers to the site force that drives the coordinate difference. -/
theorem force_lp_of_jets {g : Grid} {d : ℕ}
    {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0}
    (hp : 1 ≤ p) (x : g.X) (A : ℝ)
    (hs : ∀ z, ContDiffAt ℝ 1
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z))
    (h : ∀ v : Amb d, ‖v‖ ≤ 1 →
      let f := fun z => conditionalJet F V z ![Sum.inl x] ![(v, 0)]
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A) :
    MemLp (fun z => euclidSite (euclidGrad (F V) z) x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => euclidSite (euclidGrad (F V) z) x) ≤ (d : ℝ) * A := by
  have hcomp := block_lp_of_components hp (fun z => euclidSite (euclidGrad (F V) z) x)
    (fun _ => A) (fun k => by
      have heq :
          (fun z => conditionalJet F V z ![Sum.inl x]
            ![(WithLp.toLp 2 (Pi.single k 1), 0)]) =
          (fun z => euclidSite (euclidGrad (F V) z) x k) :=
        funext fun z => pure_fine_jet_one F V z x k (hs z)
      have hh := h (WithLp.toLp 2 (Pi.single k 1)) (norm_direction k).le
      rwa [← heq])
  simpa using hcomp

/-- The two-jet estimate controls the Hilbert–Schmidt block in the response kernel. -/
theorem hessian_lp_of_jets {g : Grid} {d : ℕ}
    {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0}
    (hp : 1 ≤ p) (x y : g.X) (A : ℝ)
    (hs : ∀ z, ContDiffAt ℝ 2
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z))
    (h : ∀ v w : Amb d, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      let f := fun z => conditionalJet F V z ![Sum.inl y, Sum.inl x] ![(v, 0), (w, 0)]
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A) :
    MemLp (fun z => euclidHessianBlock (F V) z x y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => euclidHessianBlock (F V) z x y) ≤ (d : ℝ)^2 * A := by
  have hcomp := block_lp_of_components hp (fun z => euclidHessianBlock (F V) z x y)
    (fun _ => A) (fun ⟨k,l⟩ => by
      have heq :
          (fun z => conditionalJet F V z ![Sum.inl y, Sum.inl x]
            ![(WithLp.toLp 2 (Pi.single l 1), 0), (WithLp.toLp 2 (Pi.single k 1), 0)]) =
          (fun z => euclidHessianBlock (F V) z x y (k,l)) :=
        funext fun z => pure_fine_jet_two F V z x y k l (hs z)
      have hh := h (WithLp.toLp 2 (Pi.single l 1)) (WithLp.toLp 2 (Pi.single k 1))
        (norm_direction l).le (norm_direction k).le
      rwa [← heq])
  simpa [pow_two] using hcomp

end

end SigmaModel.ConditionalInverse
