module

public import SigmaModel.Defs.Drift.Tensors
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Fold.Periodisation

/-!
# Compatible covariance folds for `DriftMapRegularity`

The periodized inverse at L2302 and L2341 uses absolute summability
of the scalar neighborhood. The exact fold applies to general compatible quotients.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapRegularity

open ObsFold

noncomputable section

private theorem conv_abs_of_summable {κ : Lattice → ℝ} (hκ : Summable (fun x => ‖κ x‖)) :
    AbsBound (convKer κ) := by
  let B := ∑' x, ‖κ x‖
  have hB : 0 ≤ B := tsum_nonneg fun x => norm_nonneg (κ x)
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · intro x
    let e := Equiv.subRight x
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, e,
      Equiv.subRight_apply, B] using
      And.intro (e.summable_iff.mpr hκ) (e.tsum_eq (fun x => ‖κ x‖)).le
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := rfl
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, he, B] using
      And.intro (e.summable_iff.mpr hκ) (e.tsum_eq (fun x => ‖κ x‖)).le

private theorem covariance_translate {g : StepGrid} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsLawful) (hH : AbsBound (g.precision κ))
    (hC : g.IsCovariance κ C) (Z x y : Lattice) :
    C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y := by
  let a := g.mat *ᵥ Z
  let D (x y : Lattice) := C (x + a) (y + a)
  let e := Equiv.addRight a
  have he_apply (z : Lattice) : e z = z + a := rfl
  have hD : AbsBound D := by
    obtain ⟨r, c, hr, hc, hb⟩ := cov_abs hC
    refine ⟨r, c, hr, hc, ?_, ?_⟩
    · intro x
      simpa only [D, he_apply, Function.comp_def] using
        And.intro (e.summable_iff.mpr (hb.1 (x + a)).1)
          ((e.tsum_eq (fun y => _)).le.trans (hb.1 (x + a)).2)
    · intro y
      simpa only [D, he_apply, Function.comp_def] using
        And.intro (e.summable_iff.mpr (hb.2 (y + a)).1)
          ((e.tsum_eq (fun x => _)).le.trans (hb.2 (y + a)).2)
  have hshift (x y : Lattice) :
      g.precision κ (x + a) (y + a) = g.precision κ x y := by
    simp only [a, StepGrid.precision, convKer, add_sub_add_right_eq_sub, hg.index_add,
      add_left_inj, avg_translate]
  have hleft : kerMul D (g.precision κ) = kerOne := by
    funext x y
    calc
      kerMul D (g.precision κ) x y =
          kerMul C (g.precision κ) (x + a) (y + a) := by
        conv_rhs => rw [kerMul, ← e.tsum_eq]
        exact tsum_congr fun z => by simp only [D, he_apply, hshift]
      _ = kerOne x y := by rw [hC.left]; simp [kerOne]
  have he : D = C := calc
    D = kerMul D kerOne := (kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hC.right]
    _ = kerMul (kerMul D (g.precision κ)) C := (kerMul_assoc hD hH (cov_abs hC)).symm
    _ = C := by rw [hleft, kerMul_one_left]
  exact congrFun (congrFun he x) y

private theorem average_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid} (hg : g.IsLawful)
    (P : Periods X) (P' : Periods Y) :
    foldKernel P'.lift P.proj g.avg = driftAverageMatrix g P P' := by
  classical
  funext Y x
  let V : Set Lattice := {v | P.proj v = x}
  change (∑' v : V, g.avg (P'.lift Y) v) = _
  rw [tsum_subtype]
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ P'.lift Y)
  rw [← e.tsum_eq (V.indicator (g.avg (P'.lift Y)))]
  have he (k : Lattice) : V.indicator (g.avg (P'.lift Y)) (e k) =
      if P.siteOf g P' Y k = x then g.weight k else 0 := by
    have ha : g.avg (P'.lift Y) (e k) = g.weight k := by simp [e, StepGrid.avg]
    simp only [Set.indicator, Set.mem_ofPred_eq, V, ha]
    rfl
  simp only [he, driftAverageMatrix]
  apply tsum_eq_sum
  intro k hk
  have hz : g.index k ≠ 0 := fun h => hk ((mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hz]

private def latticeMap (g : StepGrid) : Lattice →+ Lattice where
  toFun x := g.mat *ᵥ x
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

private theorem kerMul_matrix {X Y Z : Type} [Fintype Y]
    (J : Matrix X Y ℝ) (K : Matrix Y Z ℝ) : kerMul J K = J * K := by
  funext x z
  exact tsum_fintype _

/-- The finite covariance and prediction are the folds of the corresponding plane kernels. -/
theorem covariance_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : Summable (fun x => ‖κ x‖))
    (hC : g.IsCovariance κ C) (P : Periods X) (P' : Periods Y) (hP : P.IsCoarse g P') :
    let K : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
    let Q := driftAverageMatrix g P P'
    let C' : Matrix X X ℝ := foldKernel P.lift P.proj C
    IsUnit (K + Qᵀ * Q) ∧ (K + Qᵀ * Q)⁻¹ = C' ∧
      C' * Qᵀ = foldKernel P.lift P'.proj (g.pred C) := by
  classical
  dsimp only
  let u : P'.proj.ker →+ Lattice := P'.proj.ker.subtype
  let t := (latticeMap g).comp u
  let K : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
  let Q := driftAverageMatrix g P P'
  let C' : Matrix X X ℝ := foldKernel P.lift P.proj C
  have hU (x : Lattice) : P'.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hT (x : Lattice) : P.proj x = 0 ↔ x ∈ Set.range t := by
    refine (hP x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have habsK := conv_abs_of_summable hκ
  have habsQ := avg_abs hg
  have habsC := cov_abs hC
  have habsH : AbsBound (g.precision κ) := by
    rw [precision_eq hg.lawful]
    exact habsK.add (habsQ.transpose.mul habsQ).2
  have hQinv (γ : P'.proj.ker) (Y x : Lattice) : g.avg (u γ + Y) (t γ + x) = g.avg Y x := by
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = g.avg Y x
    rw [add_comm γ.val, add_comm (g.mat *ᵥ γ.val), avg_translate]
  have hCinv (γ : P'.proj.ker) (x y : Lattice) : C (t γ + x) (t γ + y) = C x y := by
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = C x y
    rw [add_comm (g.mat *ᵥ γ.val), add_comm (g.mat *ᵥ γ.val),
      covariance_translate hg.lawful habsH hC]
  have hQF : foldKernel P'.lift P.proj g.avg = Q := average_fold hg.lawful P P'
  have hQtF : foldKernel P.lift P'.proj (kerT g.avg) = Qᵀ := by
    rw [fold_avg_transpose hg.lawful P P' hP, hQF]
    rfl
  have hHF : foldKernel P.lift P.proj (g.precision κ) = K + Qᵀ * Q := by
    rw [precision_eq hg.lawful, fold_add P P habsK (habsQ.transpose.mul habsQ).2,
      fold_mul P P' P u t hU hT habsQ.transpose habsQ hQinv, hQtF, hQF, kerMul_matrix]
    rfl
  have hright : (K + Qᵀ * Q) * C' = 1 := by
    have hm := fold_mul P P P t t hT hT habsH habsC hCinv
    change foldKernel P.lift P.proj (kerMul (g.precision κ) C) = _ at hm
    rw [hC.right, fold_one, hHF] at hm
    exact (kerMul_matrix (K + Qᵀ * Q) C').symm.trans
      (hm.symm.trans (by ext x y; simp [kerOne, Matrix.one_apply]))
  have hdet := (Matrix.isUnit_iff_isUnit_det (K + Qᵀ * Q)).mpr
    (Matrix.isUnit_det_of_right_inverse hright)
  refine ⟨hdet, Matrix.inv_eq_right_inv hright, ?_⟩
  change C' * Qᵀ = foldKernel P.lift P'.proj (g.pred C)
  rw [pred_eq hg.lawful, fold_mul P P P' t u hT hU habsC habsQ.transpose
    (fun γ x Y => hQinv γ Y x), hQtF]
  exact (kerMul_matrix C' Qᵀ).symm

theorem covariance_invariant {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : Summable (fun x => ‖κ x‖))
    (hC : g.IsCovariance κ C) (Z x y : Lattice) :
    C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y := by
  have hQ := avg_abs hg
  have hH : AbsBound (g.precision κ) := by
    rw [precision_eq hg.lawful]
    exact (conv_abs_of_summable hκ).add (hQ.transpose.mul hQ).2
  exact covariance_translate hg.lawful hH hC Z x y

end

end SigmaModel.DriftMapRegularity

