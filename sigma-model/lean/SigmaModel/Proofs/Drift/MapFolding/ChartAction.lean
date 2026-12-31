module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The chart action in `DriftMapFolding`

L2252–L2262. Smoothness at alignment lets the radial derivatives in
`driftChartTerm` be taken from the multivariable Taylor coefficients.
-/

public section

namespace SigmaModel.DriftMapFold

theorem chart_smooth_at_zero {d : ℕ} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (@driftChart d) 0 := by
  apply contDiffAt_piLp'
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiffAt ℝ n (fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)) 0
    exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by simp)
  · change ContDiffAt ℝ n (fun u : Amb d => u j) 0
    exact contDiffAt_piLp_apply (p := 2) (E := fun _ : Fin d => ℝ) (i := j)

private theorem chart_zero_coord {d : ℕ} : (@driftChart d 0) 0 = 1 := by
  change Real.sqrt (1 - ‖(0 : Amb d)‖ ^ 2) = 1
  simp

theorem chart_discrepancy_smooth {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {n : WithTop ℕ∞} (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0) :
    ContDiffAt ℝ n (fun z : (X → Amb d) × (Y → Amb d) =>
      driftChartDiscrepancy Q z.1 z.2) 0 := by
  let Z := (X → Amb d) × (Y → Amb d)
  let a (y : Y) (z : Z) : Amb (d + 1) := ∑ x, Q y x • driftChart (z.1 x)
  have hu (x : X) : ContDiffAt ℝ n (fun z : Z => driftChart (z.1 x)) 0 := by
    let L : Z →L[ℝ] Amb d := (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ _ _)
    have h : ContDiffAt ℝ n (@driftChart d) (L 0) := by
      rw [map_zero]
      exact chart_smooth_at_zero
    exact h.comp (0 : Z) L.contDiff.contDiffAt
  have hv (y : Y) : ContDiffAt ℝ n (fun z : Z => driftChart (z.2 y)) 0 := by
    let L : Z →L[ℝ] Amb d := (ContinuousLinearMap.proj y).comp (ContinuousLinearMap.snd ℝ _ _)
    have h : ContDiffAt ℝ n (@driftChart d) (L 0) := by
      rw [map_zero]
      exact chart_smooth_at_zero
    exact h.comp (0 : Z) L.contDiff.contDiffAt
  have ha (y : Y) : ContDiffAt ℝ n (a y) 0 :=
    ContDiffAt.sum fun x _ => (hu x).const_smul (Q y x)
  have ha₀ (y : Y) : a y 0 ≠ 0 := by
    intro h
    let p : Amb (d + 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (d + 1) => ℝ) 0
    have hp := congrArg (fun v => p v) h
    simp only [a, Prod.fst_zero, Pi.zero_apply, map_sum, map_smul, map_zero] at hp
    change (∑ x, Q y x • (@driftChart d 0) 0) = 0 at hp
    exact hQ y (by simpa only [chart_zero_coord, smul_eq_mul, mul_one] using hp)
  unfold driftChartDiscrepancy
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro y _
  have hnorm := (ha y).norm ℝ (ha₀ y)
  have hinv := hnorm.inv (norm_ne_zero_iff.mpr (ha₀ y))
  exact ((hv y).sub (hinv.smul (ha y))).norm_sq ℝ

private theorem radial_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (m : ℕ) (hf : ContDiffAt ℝ m f 0) (u : E) :
    iteratedFDeriv ℝ m (fun z : ℝ => f (z • u)) 0 (fun _ => 1) =
      iteratedFDeriv ℝ m f 0 (fun _ => u) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  obtain ⟨S, hS, hsf⟩ := hf.contDiffOn (le_refl (m : WithTop ℕ∞)) (by simp)
  obtain ⟨V, hVS, hV, hV₀⟩ := mem_nhds_iff.mp hS
  have h₀ : L 0 = 0 := L.map_zero
  have hpre : L 0 ∈ V := h₀ ▸ hV₀
  have hcont : ContDiffAt ℝ m f (L 0) := h₀ ▸ hf
  have hV' : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hsf.mono hVS)
    hV.uniqueDiffOn hV'.uniqueDiffOn hpre (le_refl (m : WithTop ℕ∞))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hV'.uniqueDiffOn
      (hcont.comp (0 : ℝ) L.contDiff.contDiffAt) hpre,
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hcont hpre, h₀] at he
  have happ := DFunLike.congr_fun he (fun _ => 1)
  simpa [L, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply] using happ

theorem chart_term_eq_diagonal {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (m : ℕ) (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m Q u v =
      iteratedFDeriv ℝ m
        (fun z : (X → Amb d) × (Y → Amb d) => driftChartDiscrepancy Q z.1 z.2)
        0 (fun _ => (u, v)) / (m.factorial : ℝ) := by
  unfold driftChartTerm
  congr 1
  exact radial_derivative m (chart_discrepancy_smooth Q hQ) (u, v)

theorem chart_term_sum_rows {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (m : ℕ) (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m Q u v = ∑ y, driftChartTerm m
      (fun (_ : Unit) x => Q y x) u (fun (_ : Unit) => v y) := by
  let f (y : Y) (t : ℝ) :=
    driftChartDiscrepancy (fun (_ : Unit) x => Q y x) (t • u) (fun (_ : Unit) => t • v y)
  have hsum : (fun t : ℝ => driftChartDiscrepancy Q (t • u) (t • v)) =
      fun t => ∑ y, f y t := by
    funext t
    simp [f, driftChartDiscrepancy, Finset.sum_div]
  have hf (y : Y) : ContDiffAt ℝ m (f y) 0 := by
    let L : ℝ →L[ℝ] (X → Amb d) × (Unit → Amb d) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (u, fun _ => v y)
    have h : ContDiffAt ℝ m
        (fun z : (X → Amb d) × (Unit → Amb d) =>
          driftChartDiscrepancy (fun _ x => Q y x) z.1 z.2) (L 0) := by
      rw [map_zero]
      exact chart_discrepancy_smooth _ (fun _ => hQ y)
    exact h.comp (0 : ℝ) L.contDiff.contDiffAt
  unfold driftChartTerm
  rw [hsum, iteratedFDeriv_fun_sum_apply (fun y _ => hf y)]
  simp only [sum_apply, Finset.sum_div]
  rfl

end SigmaModel.DriftMapFold
