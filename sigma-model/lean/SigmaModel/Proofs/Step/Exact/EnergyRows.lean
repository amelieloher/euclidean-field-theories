module

public import SigmaModel.Proofs.Step.Exact.Moments
import SigmaModel.Proofs.Step.FormalBounds.Energy
import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import SigmaModel.Proofs.Drift.FiniteSide.Moment

/-! The plane energy rows and their normalized affine moment (L1934, L1964). -/

public section

namespace SigmaModel.ExactMatch

open Classical FormalContraction ObsFold ObsTorus FormalBoundsEstimates

private theorem grad_mass (e : EdgeOf Lattice) : ∑' y, gradKer unitStep e y = 0 := by
  classical
  have hs (x : Lattice) : Summable (fun y : Lattice => if y = x then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {x}) fun y hy => by simpa using hy
  have he (y : Lattice) : gradKer unitStep e y =
      (if y = e.1 + unitStep e.2 then (1 : ℝ) else 0) -
      if y = e.1 then 1 else 0 := by
    by_cases h₁ : y = e.1 + unitStep e.2 <;> by_cases h₂ : y = e.1 <;>
      simp [gradKer, h₁, h₂]
  rw [tsum_congr he, (hs _).tsum_sub (hs _)]
  simp

theorem row_mass {c₀ : ℝ} {E : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hE : AbsBound E) (r : RowOf Lattice) : ∑' y, rowKer unitStep c₀ E r y = 0 := by
  by_cases hr : r.1 = 0
  · simp [rowKer, hr, tsum_mul_left, grad_mass]
  · simp only [rowKer, hr, ite_false, kerMul]
    have hs := (hE.rowProduct grad_abs r.2).of_norm
    change (∑' y, ∑' f, E r.2 f * gradKer unitStep f y) = 0
    rw [hs.tsum_comm]
    simp [tsum_mul_left, grad_mass]

theorem row_translation (c₀ : ℝ) (ε : EdgeCoef) (i μ : Fin 2) (x y : Lattice) :
    rowKer unitStep c₀ (edgeKer ε) (i,(x,μ)) y =
      rowKer unitStep c₀ (edgeKer ε) (i,(0,μ)) (y-x) := by
  classical
  by_cases hi : i = 0
  · simp only [rowKer, hi, ite_true, gradKer, zero_add]
    congr 1
    have h₁ : y = x + unitStep μ ↔ y-x = unitStep μ := by
      rw [sub_eq_iff_eq_add, add_comm]
    have h₂ : y = x ↔ y-x = 0 := by rw [sub_eq_zero]
    simp [h₁, h₂]
  · simp only [rowKer, hi, ite_false, kerMul]
    let e : EdgeOf Lattice ≃ EdgeOf Lattice :=
      Equiv.prodCongr (Equiv.addRight x) (Equiv.refl _)
    rw [← e.tsum_eq]
    apply tsum_congr
    rintro ⟨z,ν⟩
    change ε (z+x-x) μ ν * gradKer unitStep (z+x,ν) y =
      ε (z-0) μ ν * gradKer unitStep (z,ν) (y-x)
    simp only [add_sub_cancel_right, sub_zero]
    congr 1
    have h₁ : y = z+x+unitStep ν ↔ y-x = z+unitStep ν := by
      rw [sub_eq_iff_eq_add]
      abel_nf
    have h₂ : y = z+x ↔ y-x = z := by rw [sub_eq_iff_eq_add]
    by_cases ha : y-x = z+unitStep ν <;> by_cases hb : y-x = z <;>
      simp [gradKer, h₁, h₂, ha, hb]

theorem row_weighted {c₀ c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    {E : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hE : KernelLe (fun e f => euclNorm (e.1-f.1)) c E B B) (r : RowOf Lattice) :
    RowSummable (latticeWeight 0) (rowKer unitStep c₀ E r) := by
  have hd (e f : EdgeOf Lattice) :
      Periods.plane.dist e.1 f.1 = euclNorm (e.1-f.1) := by
    rw [plane_dist_eq, ← neg_sub e.1 f.1, ObsTorus.euclNorm_neg]
  have he : KernelLe (fun e f => Periods.plane.dist e.1 f.1) c E B B := by
    simpa only [hd] using hE
  have hs := (rowKernel_bound Periods.plane (c₀ := c₀) hc.le hB he r).1
  change Summable (fun y => Real.exp (c * Periods.plane.dist r.2.1 y) *
    |rowKer unitStep c₀ E r y|) at hs
  let K := (1 + 6 / c)^3 * Real.exp (c * euclNorm r.2.1)
  refine (hs.mul_left K).of_nonneg_of_le
    (fun y => mul_nonneg (abs_nonneg _) (latticeWeight_pos 0 y).le) fun y => ?_
  have hw := polyWeight_exp_le hc (by linarith : (0 : ℝ) ≤ c / 2) (toPlane y)
  change latticeWeight 0 y ≤ (1+6/c)^3 * Real.exp (c * euclNorm y) at hw
  have hd := ObsEnergy.dist_triangle Periods.plane 0 r.2.1 y
  rw [plane_dist_eq 0 y, sub_zero, plane_dist_eq 0 r.2.1, sub_zero] at hd
  have hex : Real.exp (c * euclNorm y) ≤
      Real.exp (c * euclNorm r.2.1) * Real.exp (c * Periods.plane.dist r.2.1 y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hd hc.le]
  calc
    _ ≤ |rowKer unitStep c₀ E r y| * ((1+6/c)^3 * Real.exp (c * euclNorm y)) :=
      mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ ≤ |rowKer unitStep c₀ E r y| * ((1+6/c)^3 *
        (Real.exp (c * euclNorm r.2.1) * Real.exp (c * Periods.plane.dist r.2.1 y))) := by
      gcongr
    _ = _ := by dsimp [K]; ring

/-- The first moment is independent of the base of a translation invariant row. -/
theorem moment_translate {f : Lattice → ℝ} (hf : RowSummable (latticeWeight 0) f)
    (hm : ∑' x, f x = 0) (x : Lattice) (i : Fin 2) :
    moment (fun y => f (y-x)) i = moment f i := by
  unfold moment
  let e : Lattice ≃ Lattice := Equiv.addRight x
  rw [← e.tsum_eq]
  have h (z : Lattice) : f (e z - x) * (e z i : ℝ) =
      f z * (z i : ℝ) + f z * (x i : ℝ) := by
    simp [e, mul_add, Int.cast_add]
  rw [tsum_congr h,
    (moment_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hf i).of_abs.tsum_add
      ((row_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hf).of_abs.mul_right _),
    tsum_mul_right, hm, zero_mul, add_zero]

private theorem gram_eq_form {c₀ c B : ℝ} {ε : EdgeCoef} {κ : Lattice → ℝ}
    (hc₀ : 0 ≤ c₀) (hR : ε.IsRoot κ c₀ c B) (hE : AbsBound (edgeKer ε)) :
    kerMul (kerT (rowKer unitStep c₀ (edgeKer ε))) (rowKer unitStep c₀ (edgeKer ε)) =
      convKer κ := by
  funext x z
  let D := rowKer unitStep c₀ (edgeKer ε)
  have hD := row_abs c₀ hE
  have hs : Summable (fun r : RowOf Lattice => D r x * D r z) :=
    ((hD.transpose.mul hD).1 x z).of_norm
  change (∑' r : RowOf Lattice, D r x * D r z) = _
  rw [hs.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  simp [D, rowKer]
  have he (f : EdgeOf Lattice) :
      √c₀ * gradKer unitStep f x * (√c₀ * gradKer unitStep f z) =
        c₀ * (gradKer unitStep f x * gradKer unitStep f z) := by
    calc
      _ = (√c₀)^2 * (gradKer unitStep f x * gradKer unitStep f z) := by ring
      _ = _ := by rw [Real.sq_sqrt hc₀]
  rw [tsum_congr he, tsum_mul_left]
  exact hR.form x z

private theorem gram_autocorrelation (c₀ : ℝ) (ε : EdgeCoef)
    (hE : AbsBound (edgeKer ε)) (z : Lattice) :
    let D := rowKer unitStep c₀ (edgeKer ε)
    kerMul (kerT D) D 0 z = ∑ p : Fin 2 × Fin 2,
      ∑' y, D (p.1,(0,p.2)) y * D (p.1,(0,p.2)) (y+z) := by
  let D := rowKer unitStep c₀ (edgeKer ε)
  let e : (Fin 2 × Fin 2) × Lattice ≃ RowOf Lattice :=
    ⟨fun p => (p.1.1,(-p.2,p.1.2)), fun r => ((r.1,r.2.2),-r.2.1),
      fun p => by simp, fun r => by simp⟩
  let f : RowOf Lattice → ℝ := fun r => D r 0 * D r z
  have hs : Summable f := ((row_abs c₀ hE).transpose.mul (row_abs c₀ hE)).1 0 z |>.of_norm
  have hs' : Summable (f ∘ e) := e.summable_iff.mpr hs
  change (∑' r, f r) = _
  calc
    _ = ∑' p, (f ∘ e) p := (e.tsum_eq f).symm
    _ = ∑' p, ∑' y, (f ∘ e) (p,y) := hs'.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro p _
      apply tsum_congr
      intro y
      change rowKer unitStep c₀ (edgeKer ε) (p.1,(-y,p.2)) 0 *
        rowKer unitStep c₀ (edgeKer ε) (p.1,(-y,p.2)) z = _
      rw [row_translation c₀ ε p.1 p.2 (-y) 0, row_translation c₀ ε p.1 p.2 (-y) z]
      simp [add_comm]

theorem row_trace_normalized {F : FormClass} {c₀ c B : ℝ} {ε : EdgeCoef} {κ : Lattice → ℝ}
    (hc₀ : 0 ≤ c₀) (hκ : IsForm F κ) (hR : ε.IsRoot κ c₀ c B)
    (hE : AbsBound (edgeKer ε))
    (hw : ∀ i μ, RowSummable (latticeWeight 0)
      (rowKer unitStep c₀ (edgeKer ε) (i,(0,μ)))) :
    let D := rowKer unitStep c₀ (edgeKer ε)
    (1 / 2 : ℝ) * ∑ p : Fin 2 × Fin 2,
      ((moment (D (p.1,(0,p.2))) 0)^2 + (moment (D (p.1,(0,p.2))) 1)^2) = 1 := by
  let D := rowKer unitStep c₀ (edgeKer ε)
  let f (p : Fin 2 × Fin 2) := D (p.1,(0,p.2))
  let A (p : Fin 2 × Fin 2) (z : Lattice) := ∑' y, f p y * f p (y+z)
  have hA (p : Fin 2 × Fin 2) : Summable (fun z => euclNorm z ^ 2 * A p z) ∧
      (∑' z, euclNorm z ^ 2 * A p z) = -2 * ((moment (f p) 0)^2 + (moment (f p) 1)^2) :=
    autocorrelation_trace (hw p.1 p.2) (row_mass hE (p.1,(0,p.2)))
  have hgram : kerMul (kerT D) D = convKer κ := gram_eq_form hc₀ hR hE
  have he (z : Lattice) : κ z = ∑ p : Fin 2 × Fin 2, A p z := by
    have hh : kerMul (kerT D) D 0 z = κ z := by
      rw [hgram, convKer, sub_zero]
    exact hh.symm.trans (gram_autocorrelation c₀ ε hE z)
  have ht := SigmaModel.DriftFiniteSide.form_trace_moment hκ
  simp_rw [he, Finset.mul_sum] at ht
  rw [Summable.tsum_finsetSum (fun p _ => (hA p).1)] at ht
  simp_rw [(hA _).2] at ht
  rw [← Finset.mul_sum] at ht
  change (1/2 : ℝ) * ∑ p, ((moment (f p) 0)^2 + (moment (f p) 1)^2) = 1
  linarith

end SigmaModel.ExactMatch
