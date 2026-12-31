module

public import SigmaModel.Proofs.Exp.FarPrediction.SeriesJets
public import SigmaModel.Proofs.Exp.FarPrediction.RowBudgets
public import SigmaModel.Defs.Obs.Class

/-! Jets of the square root rows and truncated isometry maps (L1386–L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I J : Type}

namespace FieldJets

omit [CompleteSpace F] in
theorem reindex {f : J → E → F} {D B : ℝ} (h : FieldJets f D B) (p : I → J) :
    FieldJets (fun i => f (p i)) D B :=
  ⟨fun i z => h.global (p i) z, fun i => h.atZero (p i), h.bound_nonneg⟩

omit [CompleteSpace F] in
theorem scale {f : J → E → F} {D B : ℝ} (h : FieldJets f D B) (c : ℝ) :
    FieldJets (fun i z => c • f i z) (|c| * D) (|c| * B) :=
  ⟨fun i z => (h.global i z).smul c, fun i => (h.atZero i).smul c,
    mul_nonneg (abs_nonneg _) h.bound_nonneg⟩

omit [CompleteSpace F] in
theorem weaken {f : J → E → F} {D B D' B' : ℝ} (h : FieldJets f D B)
    (hD : D ≤ D') (hB : B ≤ B') : FieldJets f D' B' :=
  ⟨fun i z => (h.global i z).weaken hD, fun i => (h.atZero i).weaken hB,
    h.bound_nonneg.trans hB⟩

theorem rowMap {f : J → E → F} {D B R : ℝ} (h : FieldJets f D B)
    (hD : 0 ≤ D) (hR : 0 ≤ R) {A : I → J → ℝ} (hA : RowBudget A R) :
    FieldJets (fun x z => act A (fun y => f y z) x) (R * D) (R * B) :=
  h.map hD hR A (fun x => by simpa only [Real.norm_eq_abs] using hA x)

end FieldJets

variable {G : Type} [AddCommGroup G] (T : Periods G)

/-- The elementary gradient of a vector-valued path. -/
@[expose] def diffPath (f : G → E → F) (e : EdgeOf G) (z : E) : F :=
  f (T.tip e) z - f e.1 z

/-- The two square-root rows of a path, before restricting the readout. -/
@[expose] noncomputable def rowPath (c₀ : ℝ) (A : EdgeOf G → EdgeOf G → ℝ)
    (f : G → E → F) (r : RowOf G) (z : E) : F :=
  if r.1 = 0 then √c₀ • diffPath T f r.2 z else
    act A (fun e => diffPath T f e z) r.2

omit [CompleteSpace F] in
theorem diff_path_jets {f : G → E → F} {D B : ℝ} (h : FieldJets f D B) :
    FieldJets (diffPath T f) (2 * D) (2 * B) := by
  have h' := (h.reindex T.tip).sub (h.reindex (fun e : EdgeOf G => e.1))
  rw [two_mul, two_mul]
  exact h'.congr (fun e z => rfl)

theorem row_path_jets {f : G → E → F} {D B R c₀ : ℝ} (h : FieldJets f D B)
    (hD : 0 ≤ D) (hR : 1 ≤ R) (hc₀ : c₀ ≤ 1)
    {A : EdgeOf G → EdgeOf G → ℝ} (hA : RowBudget A R) :
    FieldJets (rowPath T c₀ A f) (R * (2 * D)) (R * (2 * B)) := by
  have hgrad := diff_path_jets T h
  have hroot := hgrad.rowMap (by positivity : 0 ≤ 2 * D) (by linarith : 0 ≤ R) hA
  have hs := (Real.sqrt_le_sqrt hc₀).trans_eq Real.sqrt_one
  have hsmall := (hgrad.scale (√c₀)).weaken (D' := R * (2 * D)) (B' := R * (2 * B))
    (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
      (by positivity))
    (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
      (by have := h.bound_nonneg; positivity))
  refine ⟨fun r z => ?_, fun r => ?_, by have := h.bound_nonneg; positivity⟩
  · by_cases hr : r.1 = 0
    · have he : rowPath T c₀ A f r = fun z => √c₀ • diffPath T f r.2 z := by
        funext z
        simp [rowPath, hr]
      rw [he]
      exact hsmall.global r.2 z
    · have he : rowPath T c₀ A f r = fun z => act A (fun y => diffPath T f y z) r.2 := by
        funext z
        simp [rowPath, hr]
      rw [he]
      exact hroot.global r.2 z
  · by_cases hr : r.1 = 0
    · have he : rowPath T c₀ A f r = fun z => √c₀ • diffPath T f r.2 z := by
        funext z
        simp [rowPath, hr]
      rw [he]
      exact hsmall.atZero r.2
    · have he : rowPath T c₀ A f r = fun z => act A (fun y => diffPath T f y z) r.2 := by
        funext z
        simp [rowPath, hr]
      rw [he]
      exact hroot.atZero r.2

theorem act_rowBudget_sub {A D : I → J → ℝ} {R R' : ℝ} (hA : RowBudget A R)
    (hD : RowBudget D R') {v : J → F} {B : ℝ} (hv : ∀ j, ‖v j‖ ≤ B) (x : I) :
    act (fun x y => A x y - D x y) v x = act A v x - act D v x := by
  have hsum {K : I → J → ℝ} {N : ℝ} (hk : RowBudget K N) :
      Summable (fun y => K x y • v y) := by
    apply ((hk x).1.mul_right B).of_norm_bounded
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)
  simp only [act, sub_smul]
  exact (hsum hA).tsum_sub (hsum hD)

theorem kernel_path_error {f : J → E → F} {D B R S ε : ℝ} (hf : FieldJets f D B)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) {A A' : I → J → ℝ}
    (hA : RowBudget A R) (hA' : RowBudget A' S)
    (h : RowBudget (fun x y => A x y - A' x y) ε) :
    FieldJets (fun x z => act A (fun y => f y z) x - act A' (fun y => f y z) x)
      (ε * D) (ε * B) := by
  apply (hf.rowMap hD hε h).congr
  intro x z
  exact act_rowBudget_sub hA hA' (fun j => by
    simpa only [norm_iteratedFDeriv_zero] using (hf.global j z).bound 0 (by omega)) x

omit [CompleteSpace F] in
private theorem zero_jet {C : ℝ} (hC : 0 ≤ C) (z : E) :
    PointJets 8 z C (fun _ : E => (0 : F)) := by
  refine ⟨contDiffAt_const, fun j hj => ?_⟩
  cases j <;> simpa using hC

theorem row_path_error {f : G → E → F} {D B R S ε c₀ : ℝ} (hf : FieldJets f D B)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) {A A' : EdgeOf G → EdgeOf G → ℝ}
    (hA : RowBudget A R) (hA' : RowBudget A' S)
    (h : RowBudget (fun x y => A x y - A' x y) ε) :
    FieldJets (fun r z => rowPath T c₀ A f r z - rowPath T c₀ A' f r z)
      (ε * (2 * D)) (ε * (2 * B)) := by
  have hb := hf.bound_nonneg
  have hroot := kernel_path_error (diff_path_jets T hf) (by positivity) hε hA hA' h
  refine ⟨fun r z => ?_, fun r => ?_, by positivity⟩
  · by_cases hr : r.1 = 0
    · simpa only [rowPath, hr, ite_true, sub_self] using
        (zero_jet (F := F) (by positivity : 0 ≤ ε * (2 * D)) z)
    · simpa only [rowPath, hr, ite_false] using hroot.global r.2 z
  · by_cases hr : r.1 = 0
    · simpa only [rowPath, hr, ite_true, sub_self] using
        (zero_jet (F := F) (by positivity : 0 ≤ ε * (2 * B)) (0 : E))
    · simpa only [rowPath, hr, ite_false] using hroot.atZero r.2

end SigmaModel.FarPrediction
