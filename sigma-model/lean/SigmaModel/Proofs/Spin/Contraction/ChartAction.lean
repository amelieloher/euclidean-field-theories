module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ambient extension of the clipped action

L3297–L3301 and L3343. The truncated kinetic and polynomial terms admit
smooth formulas on the ambient configuration space.
-/

public section

namespace SigmaModel.SpinContraction

theorem contDiff_sum_finite {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) {F : ι → V → ℝ} (h : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun v => ∑ i ∈ s, F i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

open scoped RealInnerProductSpace

private noncomputable def ambientPoly {n m : ℕ} (sym : Finset (Bool × Bool × Bool))
    (v : Fin m → Site 0 0 × Site 0 0) (x : Site 0 0) (q : Site 0 0 → Amb n) : ℝ :=
  let y := fun z => tang (q x) (q z)
  (∑ g ∈ sym, ∏ i, inner ℝ (y (x + sqMap g (v i).1)) (y (x + sqMap g (v i).2))) /
    sym.card - if m = 1 then (∑ i, dispInner (v i).1 (v i).2) *
      ((∑ j, (‖y (x + step 0 0 j)‖ ^ 2 + ‖y (x - step 0 0 j)‖ ^ 2)) / 4) else 0

private theorem ambientPoly_smooth {n m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (sym : Finset (Bool × Bool × Bool))
    (v : Fin m → Site 0 0 × Site 0 0) (x : Site 0 0) (q : V → Site 0 0 → Amb n)
    (hq : ∀ z, ContDiff ℝ 1 (fun t => q t z)) :
    ContDiff ℝ 1 (fun t => ambientPoly sym v x (q t)) := by
  have hy (z : Site 0 0) : ContDiff ℝ 1 (fun t => tang (q t x) (q t z)) := by
    unfold tang
    exact (hq z).sub (((hq x).inner ℝ (hq z)).smul (hq x))
  have hy₂ (z : Site 0 0) : ContDiff ℝ 1 (fun t => ‖tang (q t x) (q t z)‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using (hy z).inner ℝ (hy z)
  unfold ambientPoly
  dsimp only
  apply ContDiff.sub
  · apply ContDiff.div_const
    exact contDiff_sum_finite _ fun g _ => contDiff_prod fun j _ => (hy _).inner ℝ (hy _)
  · split_ifs
    · exact contDiff_const.mul ((contDiff_sum_finite (Finset.univ : Finset (Fin 2))
        (fun j _ => (hy₂ (x + step 0 0 j)).add (hy₂ (x - step 0 0 j)))).div_const 4)
    · exact contDiff_const

private theorem plane_mem_box {y : Site 0 0} {R : ℝ} (hy : euclNorm (toLattice y) ≤ R) :
    y ∈ (spinWindow 0 ⌈R⌉₊).image toPlane := by
  refine Finset.mem_image.mpr ⟨toLattice y, ?_, ?_⟩
  · simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply,
      zero_sub, zero_add]
    intro i
    have h := (ObsTorus.coord_abs_le (toLattice y) i).trans (hy.trans (Nat.le_ceil R))
    exact_mod_cast (abs_le.mp h)
  · rcases y with ⟨a, b⟩
    rfl

private noncomputable def displacementBox (R : ℝ) (m : ℕ) :
    Finset (Fin m → Site 0 0 × Site 0 0) :=
  let B := (spinWindow 0 ⌈R⌉₊).image toPlane
  Fintype.piFinset (fun _ => B ×ˢ B)

private theorem mem_displacementBox {R : ℝ} {m : ℕ} {v : Fin m → Site 0 0 × Site 0 0}
    (h : (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ R) :
    v ∈ displacementBox R m := by
  simp only [displacementBox, Fintype.mem_piFinset, Finset.mem_product]
  intro j
  have h₀ (k : Fin m) : 0 ≤ euclNorm (toLattice (v k).1) + euclNorm (toLattice (v k).2) :=
    add_nonneg (ObsTorus.euclNorm_nonneg _) (ObsTorus.euclNorm_nonneg _)
  have hj := (Finset.single_le_sum (fun k _ => h₀ k) (Finset.mem_univ j)).trans h
  exact ⟨plane_mem_box ((le_add_of_nonneg_right (ObsTorus.euclNorm_nonneg _)).trans hj),
    plane_mem_box ((le_add_of_nonneg_left (ObsTorus.euclNorm_nonneg _)).trans hj)⟩

private noncomputable def ambientMain {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (x : Lattice) (q : Lattice → Amb n) : ℝ :=
  b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * inner ℝ (q x) (q (x + z)) +
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ v ∈ displacementBox (σ ^ 5) p.2,
    if (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ σ ^ 5 then
      K.poly i p.1 p.2 v * ambientPoly K.sym v (toPlane x) (fun y => q (toLattice y))
    else 0

private theorem ambientMain_eq {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (x : Lattice) (q : Config Lattice n) :
    ambientMain K i σ b κ x (Bg.ambientConfig q) = spinActionMain K i σ b κ x q := by
  unfold ambientMain spinActionMain
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  symm
  apply tsum_eq_sum
  intro v hv
  exact ite_eq_right (fun h => hv (mem_displacementBox h))

private theorem ambientMain_smooth {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (x : Lattice) (q : V → Lattice → Amb n)
    (hq : ∀ y, ContDiff ℝ 1 (fun t => q t y)) :
    ContDiff ℝ 1 (fun t => ambientMain K i σ b κ x (q t)) := by
  unfold ambientMain
  refine (contDiff_const.mul (contDiff_sum_finite _ fun z _ =>
    contDiff_const.mul ((hq x).inner ℝ (hq (x + z))))).add ?_
  refine contDiff_sum_finite _ fun p _ => contDiff_const.mul ?_
  refine contDiff_sum_finite _ fun v _ => ?_
  by_cases hv : (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ σ ^ 5
  · simp only [ite_eq_left hv]
    exact contDiff_const.mul (ambientPoly_smooth K.sym v (toPlane x) _ fun y => hq (toLattice y))
  · simp only [ite_eq_right hv]
    exact contDiff_const

/-- The realized local action has a continuously differentiable ambient extension. -/
theorem realized_action_continuation {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : StepRules} {i : ℕ} {A : ℕ → ℝ} {F : FormClass} {c C : ℝ}
    {κ : Lattice → ℝ} {O : StepOps Lattice Lattice} {C₀ : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A F c C κ O C₀ ε ε' d A₀) :
    ∃ U : ((spinAux L r).Grp 0 → Amb n) → ℝ, ContDiff ℝ 1 U ∧
      ∀ q, U (Bg.ambientConfig q) = D.action q := by
  obtain ⟨_, _, R, hR, _, _, hA⟩ := hD
  let T := (spinAux L r).per 0
  let U : ((spinAux L r).Grp 0 → Amb n) → ℝ :=
    fun q => ∑ x, (ambientMain K i D.σ D.b κ (T.lift x) (fun y => q (T.proj y)) +
      R (fun y => q (T.proj (T.lift x + y.1))))
  refine ⟨U, ?_, fun q => ?_⟩
  · refine contDiff_sum_finite _ fun x _ => ContDiff.add ?_ ?_
    · exact ambientMain_smooth K i D.σ D.b κ (T.lift x) _
        (fun y => contDiff_apply ℝ _ (T.proj y))
    · exact (hR.of_le (by simp)).comp
        (contDiff_pi.mpr fun y => contDiff_apply ℝ _ (T.proj (T.lift x + y.1)))
  · rw [hA]
    unfold U spinActionFold spinActionTranslate
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    exact ambientMain_eq K i D.σ D.b κ (T.lift x) (fun y => q (T.proj y))

private theorem tang_rotate {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (u v : Amb n) :
    tang (R u) (R v) = R (tang u v) := by
  simp [tang, R.inner_map_map]

private theorem ambientPoly_rotate {n m : ℕ} (sym : Finset (Bool × Bool × Bool))
    (v : Fin m → Site 0 0 × Site 0 0) (x : Site 0 0) (q : Site 0 0 → Amb n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    ambientPoly sym v x (fun y => R (q y)) = ambientPoly sym v x q := by
  simp only [ambientPoly, tang_rotate, R.inner_map_map, R.norm_map]

private theorem ambientMain_rotate {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (x : Lattice) (q : Lattice → Amb n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    ambientMain K i σ b κ x (fun y => R (q y)) = ambientMain K i σ b κ x q := by
  simp only [ambientMain, R.inner_map_map, ambientPoly_rotate]

/-- The realized action is invariant under a common spin rotation. -/
theorem realized_action_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : StepRules} {i : ℕ} {A : ℕ → ℝ} {F : FormClass} {c C : ℝ}
    {κ : Lattice → ℝ} {O : StepOps Lattice Lattice} {C₀ : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A F c C κ O C₀ ε ε' d A₀)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ((spinAux L r).Grp 0) n) :
    D.action (rotConfig R q) = D.action q := by
  obtain ⟨_, _, F₀, _, hrot, _, hact⟩ := hD
  rw [hact]
  unfold spinActionFold
  refine Finset.sum_congr rfl fun x _ => ?_
  let T := (spinAux L r).per 0
  let Q : Config Lattice n := fun y => q (T.proj y)
  have hQ : (fun y => rotConfig R q (T.proj y)) = rotConfig R Q := rfl
  rw [hQ]
  apply congrArg₂ (· + ·)
  · rw [← ambientMain_eq, ← ambientMain_eq]
    exact ambientMain_rotate K i D.σ D.b κ (T.lift x) (Bg.ambientConfig Q) R
  · exact hrot (fun y => Q (T.lift x + y.1)) R

end SigmaModel.SpinContraction

