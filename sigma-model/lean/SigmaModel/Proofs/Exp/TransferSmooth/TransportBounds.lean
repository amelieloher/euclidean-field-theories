module

public import SigmaModel.Proofs.Exp.TransferSmooth.Compact
public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixLogDet
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Local determinant and polynomial derivative bounds for `DensityTransferSmooth` (L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Filter Set
open scoped Topology Matrix.Norms.Operator

noncomputable section

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]

@[expose] def affinePartial (_p : P) : E →L[ℝ] P × E :=
  (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)

omit [ProperSpace P] [FiniteDimensional ℝ E] [ProperSpace E] in
theorem fderiv_partial {b : P × E → E} {p : P} {y : E}
    (hb : DifferentiableAt ℝ b (p, y)) :
    fderiv ℝ (fun z => b (p, z)) y =
      (fderiv ℝ b (p, y)).comp (affinePartial p) := by
  have h := hb.hasFDerivAt.comp y
    ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y))
  exact h.fderiv

omit [ProperSpace P] [FiniteDimensional ℝ E] [ProperSpace E] in
/-- The spatial Jacobian depends on the bounded projection of the spatial coordinates. -/
theorem fderiv_affine_correction (L : P → E →L[ℝ] E) (b : P × E → E)
    (Q : E →L[ℝ] E) (p : P) (v : E)
    (hb : DifferentiableAt ℝ b (p, Q v)) :
    fderiv ℝ (fun w => L p w + b (p, Q w)) v =
      L p + ((fderiv ℝ b (p, Q v)).comp (affinePartial p)).comp Q := by
  have h := hb.hasFDerivAt.comp v
    ((hasFDerivAt_const p v).prodMk Q.hasFDerivAt)
  exact ((L p).hasFDerivAt.add h).fderiv

omit [ProperSpace E] in
/-- The determinant of a smooth family of endomorphisms is smooth. -/
theorem det_smooth (r : ℕ) : ContDiff ℝ r (fun A : E →L[ℝ] E => A.det) := by
  let b := Module.finBasis ℝ E
  let M : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ :=
    ({ toFun := fun A => LinearMap.toMatrix b b A.toLinearMap
       map_add' := by intro A B; simp
       map_smul' := by intro a A; simp } :
      (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ).toContinuousLinearMap
  have h : (fun A : E →L[ℝ] E => A.det) = Matrix.det ∘ M := by
    funext A
    change LinearMap.det A.toLinearMap = (LinearMap.toMatrix b b A.toLinearMap).det
    exact (LinearMap.det_toMatrix b A.toLinearMap).symm
  rw [h]
  exact (Bg.ChartEstimates.matrixDetSmooth r).comp M.contDiff

omit [ProperSpace P] [FiniteDimensional ℝ E] [ProperSpace E] in
/-- A function on a product with bounded full derivatives also has bounded parameter
derivatives at fixed second coordinate. -/
theorem norm_partial_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (p : P) (y : E) (j : ℕ)
    (hf : ContDiffAt ℝ j f (p, y)) :
    ‖iteratedFDeriv ℝ j (fun x => f (x, y)) p‖ ≤ ‖iteratedFDeriv ℝ j f (p, y)‖ := by
  let L : P →L[ℝ] P × E :=
    (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] E)
  have hL (x : P) : L x = (x, 0) := rfl
  have hLn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [hL, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_mul]
  let g := fun q : P × E => f ((p, y) + q)
  have hg : ContDiffAt ℝ j g (L 0) := by
    rw [map_zero]
    exact (show ContDiffAt ℝ j f ((p, y) + (0 : P × E)) from by simpa using hf).comp
      0 (contDiffAt_const.add contDiffAt_id)
  have heq : (fun x => f (x, y)) = fun x => (g ∘ L) (x + -p) := by
    funext x
    simp [g, hL]
  rw [heq, iteratedFDeriv_comp_add_right, add_neg_cancel]
  refine (Bg.ChartEstimates.normLinearCompAt L hg).trans ?_
  rw [map_zero, iteratedFDeriv_comp_add_left, add_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLn)

omit [ProperSpace E] in
/-- Uniform bounds for a spatial change of coordinates which differs from a linear
map by a smooth function of a bounded projection. -/
theorem affine_correction_jet (r : ℕ) (K : Set E) (hK : IsCompact K)
    (L : P → E →L[ℝ] E) (b : P × E → E) (Q : E →L[ℝ] E)
    (hL : ContDiffAt ℝ (r + 1 : ℕ) L 0)
    (hb : ∀ y ∈ K, ContDiffAt ℝ (r + 1 : ℕ) b (0, y))
    (hdet : ∀ y ∈ K, (L 0 + ((fderiv ℝ b (0, y)).comp (affinePartial 0)).comp Q).det ≠ 0) :
    ∃ ε > 0, ∃ C ≥ 1, ∀ t ∈ Metric.ball (0 : P) ε, ∀ v : E, Q v ∈ K →
      let N := fun p w => L p w + b (p, Q w)
      (ContDiffAt ℝ r (fun p => N p v) t ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun p => N p v) t‖ ≤ C * (1 + ‖v‖)) ∧
      (ContDiffAt ℝ r (fun p => |(fderiv ℝ (N p) v).det|) t ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun p => |(fderiv ℝ (N p) v).det|) t‖ ≤ C) ∧
      ‖L t v‖ ≤ ‖N t v‖ + C := by
  let D (p : P × E) := L p.1 + ((fderiv ℝ b p).comp (affinePartial p.1)).comp Q
  let J (p : P × E) := |(D p).det|
  have hJ (y : E) (hy : y ∈ K) : ContDiffAt ℝ r J (0, y) := by
    have hD : ContDiffAt ℝ r D (0, y) := by
      have h' : ContDiffAt ℝ r (fderiv ℝ b) (0, y) :=
        (hb y hy).fderiv_right (by exact_mod_cast (le_refl (r + 1)))
      have hh : ContDiffAt ℝ r (fun p : P × E => L p.1) (0, y) :=
        (hL.of_le (show (r : WithTop ℕ∞) ≤ (r + 1 : ℕ) by
          exact_mod_cast Nat.le_succ r)).comp (0, y) contDiffAt_fst
      let A := (ContinuousLinearMap.compL ℝ E (P × E) E).flip (affinePartial (0 : P))
      let B := (ContinuousLinearMap.compL ℝ E E E).flip Q
      exact hh.add (B.contDiff.contDiffAt.comp (0, y)
        (A.contDiff.contDiffAt.comp (0, y) h'))
    have hd' : ContDiffAt ℝ r (fun p => (D p).det) (0, y) :=
      (det_smooth r).contDiffAt.comp (0, y) hD
    exact hd'.abs (hdet y hy)
  obtain ⟨δ, hδ, Db, hDb, hb'⟩ := compact_parameter_jet K hK b (r + 1) hb
  obtain ⟨δ', hδ', Dj, hDj, hJ'⟩ := compact_parameter_jet K hK J r hJ
  obtain ⟨Dl, hDl, hL'⟩ := eventually_bound_jet hL
  obtain ⟨ρ, hρ, hLρ⟩ := Metric.eventually_nhds_iff.mp hL'
  let ε := min ρ (min δ δ')
  let C := max (Dl + Db) Dj
  refine ⟨ε, lt_min hρ (lt_min hδ hδ'), C, hDj.trans (le_max_right _ _), ?_⟩
  intro t ht v hv
  have htρ : dist t 0 < ρ := (Metric.mem_ball.mp ht).trans_le (min_le_left _ _)
  have htδ : t ∈ Metric.ball 0 δ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have htδ' : t ∈ Metric.ball 0 δ' :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hlt := hLρ htρ
  have hbt := hb' t htδ (Q v) hv
  have hjt := hJ' t htδ' (Q v) hv
  let N := fun p w => L p w + b (p, Q w)
  have hn₁ : ContDiffAt ℝ (r + 1 : ℕ) (fun p => L p v) t :=
    hlt.1.clm_apply contDiffAt_const
  have hn₂ : ContDiffAt ℝ (r + 1 : ℕ) (fun p => b (p, Q v)) t :=
    hbt.1.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hN : ContDiffAt ℝ (r + 1 : ℕ) (fun p => N p v) t := hn₁.add hn₂
  have hjEq : (fun p => |(fderiv ℝ (N p) v).det|) =ᶠ[𝓝 t] fun p => J (p, Q v) := by
    filter_upwards [(Metric.isOpen_ball.mem_nhds htδ : Metric.ball (0 : P) δ ∈ 𝓝 t)]
      with p hp
    exact congrArg (fun A : E →L[ℝ] E => |A.det|)
      (fderiv_affine_correction L b Q p v ((hb' p hp _ hv).1.differentiableAt (by simp)))
  have hJs : ContDiffAt ℝ r (fun p => J (p, Q v)) t :=
    hjt.1.comp t (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨⟨hN.of_le (by exact_mod_cast Nat.le_succ r), ?_⟩,
    ⟨hJs.congr_of_eventuallyEq hjEq, ?_⟩, ?_⟩
  · intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ (r + 1 : ℕ) := by exact_mod_cast (by omega : j ≤ r + 1)
    have he := (ContinuousLinearMap.apply ℝ E v).norm_iteratedFDeriv_comp_left hlt.1 hj'
    have hnorm : ‖ContinuousLinearMap.apply ℝ E v‖ ≤ ‖v‖ :=
      (ContinuousLinearMap.apply ℝ E v).opNorm_le_bound (norm_nonneg v) fun L => by
        exact (L.le_opNorm v).trans_eq (mul_comm _ _)
    rw [show (fun p => N p v) = (fun p => L p v) + fun p => b (p, Q v) from rfl,
      iteratedFDeriv_add_apply (hn₁.of_le hj') (hn₂.of_le hj')]
    refine (norm_add_le _ _).trans ?_
    have h₁ := he.trans (mul_le_mul hnorm (hlt.2 j (by omega)) (by positivity) (by positivity))
    have h₂ := (norm_partial_jet b t (Q v) j (hbt.1.of_le hj')).trans (hbt.2 j (by omega))
    calc
      _ ≤ ‖v‖ * Dl + Db := add_le_add h₁ h₂
      _ ≤ (Dl + Db) * (1 + ‖v‖) := by nlinarith [mul_nonneg (by linarith : 0 ≤ Db) (norm_nonneg v)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro j hj
    rw [(hjEq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (norm_partial_jet J t (Q v) j (hjt.1.of_le (by exact_mod_cast hj))).trans
      ((hjt.2 j hj).trans (le_max_right _ _))
  · have hbval : ‖b (t, Q v)‖ ≤ Db := by
      simpa only [norm_iteratedFDeriv_zero] using hbt.2 0 (by omega)
    have hle : Db ≤ C := (le_add_of_nonneg_left (zero_le_one.trans hDl)).trans
      (le_max_left _ _)
    calc
      ‖L t v‖ = ‖N t v - b (t, Q v)‖ := by dsimp [N]; rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (hbval.trans hle))

end

end SigmaModel.TransferSmooth



