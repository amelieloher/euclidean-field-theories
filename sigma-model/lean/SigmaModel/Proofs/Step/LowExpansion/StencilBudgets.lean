module

public import SigmaModel.Proofs.Step.LowExpansion.PathValues
public import SigmaModel.Proofs.Step.FormalBounds.KernelBounds

/-! Uniform row budgets for the parameter path, inherited from the short kernel norms (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open ObsEnergy FormalBoundsEstimates

theorem abs_row_of_weighted {A B : Type} {K d : A → B → ℝ} {a R C : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a K R C) :
    ∀ i, ∑' j, |K i j| ≤ R := by
  intro i
  have h' := h.1 i
  have he (j : B) : |K i j| ≤ Real.exp (a * d i j) * ‖K i j‖ := by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  have hs := h'.1.of_nonneg_of_le (fun _ => abs_nonneg _) he
  exact (hs.tsum_le_tsum he h'.1).trans h'.2

theorem abs_col_of_weighted {A B : Type} {K d : A → B → ℝ} {a R C : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a K R C) :
    ∀ j, ∑' i, |K i j| ≤ C := by
  intro j
  have h' := h.2 j
  have he (i : A) : |K i j| ≤ Real.exp (a * d i j) * ‖K i j‖ := by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  have hs := h'.1.of_nonneg_of_le (fun _ => abs_nonneg _) he
  exact (hs.tsum_le_tsum he h'.1).trans h'.2

/-- Explicit uniform absolute masses of all the stencils needed for the deterministic expansion. -/
theorem stencil_mass_of_smallOn {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : SigmaModel.FormalInput X X') {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) :
    let D := (√I.c₀ + B) * (4 * Real.exp c) + B
    StencilMass I (1+B+D+D^2+B^2) := by
  dsimp only
  let D := (√I.c₀+B)*(4*Real.exp c)+B
  let R := 1+B+D+D^2+B^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDR : D ≤ R := by dsimp [R]; nlinarith only [hB,hD,sq_nonneg D,sq_nonneg B]
  have hBR : B ≤ R := by dsimp [R]; nlinarith only [hD,sq_nonneg D,sq_nonneg B]
  have hroot := rowKernel_full_bound I.fine (c₀ := I.c₀) hc hB h.root
  have hroot' := rowKernel_full_bound I.coarse (c₀ := I.c₀) hc hB h.root'
  have hfull := full_kernel_bound I hc hB h
  have hp := prec_kernel_bound I hc hB h
  have hrow : (√I.c₀+B)*(2*Real.exp c) ≤ D := by
    dsimp [D]
    nlinarith only [hB, mul_nonneg
      (add_nonneg (Real.sqrt_nonneg I.c₀) hB) (Real.exp_nonneg c)]
  have hcol : (√I.c₀+B)*(4*Real.exp c) ≤ D := le_add_of_nonneg_right hB
  have hprec : ((√I.c₀+B)*(4*Real.exp c))*((√I.c₀+B)*(2*Real.exp c))+B*B ≤ R := by
    have hh := mul_le_mul hcol hrow (by positivity) hD
    dsimp [R]
    nlinarith only [hh,hD,hB]
  have hdist (x y : X) := dist_nonneg I.fine x y
  have hdist' (x y : X') := dist_nonneg I.coarse x y
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r
    exact (abs_row_of_weighted hc (fun _ _ => hdist _ _) hroot r).trans (hrow.trans hDR)
  · intro r
    exact (abs_row_of_weighted hc (fun _ _ => hdist' _ _) hroot' r).trans (hrow.trans hDR)
  · intro r
    refine (abs_row_of_weighted hc (fun _ _ => hdist _ _) hfull r).trans ?_
    change (√I.c₀+B)*(2*Real.exp c)+B ≤ R
    have hDB : D + B ≤ R := by
      dsimp only [R]
      nlinarith only [sq_nonneg D, sq_nonneg B]
    exact (add_le_add hrow (le_refl B)).trans hDB
  · intro x
    exact (abs_col_of_weighted hc (fun _ _ => hdist _ _) hfull x).trans hDR
  · intro x
    exact (abs_row_of_weighted hc (fun _ _ => hdist _ _) h.cov x).trans hBR
  · intro r
    exact (abs_row_of_weighted hc (fun _ _ => hdist _ _) h.isoM r).trans hBR
  · intro r
    exact (abs_col_of_weighted hc (fun _ _ => hdist _ _) h.isoM r).trans hBR
  · intro r
    exact (abs_row_of_weighted hc (fun _ _ => hdist' _ _) h.isoN r).trans hBR
  · intro r
    exact (abs_col_of_weighted hc (fun _ _ => hdist' _ _) h.isoN r).trans hBR
  · intro Y
    exact (abs_row_of_weighted hc (fun _ _ => hdist _ _) h.avg Y).trans hBR
  · intro x
    exact (abs_row_of_weighted hc hdist hp x).trans hprec
  · intro y
    exact (abs_col_of_weighted hc hdist hp y).trans hprec

theorem StencilMass.mono {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    {I : SigmaModel.FormalInput X X'} {R R' : ℝ} (h : StencilMass I R) (hle : R ≤ R') :
    StencilMass I R' :=
  ⟨fun r => (h.rows r).trans hle, fun r => (h.rows' r).trans hle, fun r => (h.full r).trans hle,
    fun r => (h.fullT r).trans hle, fun r => (h.cov r).trans hle, fun r => (h.isoM r).trans hle,
    fun r => (h.isoMT r).trans hle, fun r => (h.isoN r).trans hle, fun r => (h.isoNT r).trans hle,
    fun r => (h.avg r).trans hle, fun r => (h.prec r).trans hle, fun r => (h.precT r).trans hle⟩

end SigmaModel.LowExpansionAux
