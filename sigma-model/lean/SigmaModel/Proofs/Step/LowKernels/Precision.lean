module

public import SigmaModel.Proofs.Step.LowKernels.Cut
public import SigmaModel.Proofs.Exp.WeightLaw.PrecisionDifference
public import SigmaModel.Proofs.Exp.WeightFactor.Gram

/-! Precision bounds and precision perturbations for LowKernelRows (L2040–L2048). -/

public section

namespace SigmaModel.LowKernelEstimates

open FormalContraction ObsEnergy WeightLaw

/-- Forget the exponential weight, retaining the original row and column bounds. -/
theorem kernel_unweighted {I J : Type} {d : I → J → ℝ} {A : I → J → ℝ} {a B C : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a A B C) :
    KernelLe (fun _ _ => 0) 0 A B C := by
  simpa using kernel_reweight (q := 0) (a := 0) (e := fun _ _ => 0) h
    (fun i j => by simp; exact mul_nonneg ha (hd i j))

private theorem gram_symm (O : StepOps Lattice Lattice) (c₀ : ℝ) (x y : Lattice) :
    O.gram unitStep c₀ x y = O.gram unitStep c₀ y x := by
  unfold StepOps.gram kerMul kerT
  congr 1 <;> apply tsum_congr <;> intro z <;> ring

/-- The exact inverse also obeys the right normal equation. -/
theorem exact_normal_right {O : StepOps Lattice Lattice} {c₀ : ℝ}
    (h : O.IsExact unitStep unitStep c₀) : kerMul (O.gram unitStep c₀) O.cov = kerOne := by
  funext x y
  have he := congrFun (congrFun h.cov_left y) x
  unfold kerMul at he ⊢
  rw [← show kerOne y x = kerOne x y by simp [kerOne, eq_comm], ← he]
  apply tsum_congr
  intro z
  rw [gram_symm O c₀ x z, h.cov_symm z y, mul_comm]

private theorem grad_unweighted :
    KernelLe (fun _ _ => 0) 0 (gradKer unitStep) 4 4 := by
  have h := grad_bound Periods.plane (a := 0) le_rfl
  have hs : Periods.plane.step = unitStep := by
    funext i
    simp [Periods.step, Periods.plane]
  rw [hs] at h
  have h' : KernelLe (fun _ _ => 0) 0 (gradKer unitStep) 2 4 := by
    simpa only [KernelLe, Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using h
  exact kernel_bound_mono h' (by norm_num) le_rfl

private theorem rows_unweighted (U : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    {B c₀ : ℝ} (hB : 0 ≤ B) (hU : KernelLe (fun _ _ => 0) 0 U B B) :
    KernelLe (fun _ _ => 0) 0 (rowKer unitStep c₀ U)
      ((√c₀+B)*4) ((√c₀+B)*4) := by
  have h := row_kernel_bound unitStep c₀ U (R := 4) (C := 4)
    (by norm_num) (by norm_num) hB grad_unweighted hU
  apply kernel_bound_mono h <;> linarith

private theorem gram_unweighted {I : Type} {F : I → Lattice → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hF : KernelLe (fun _ _ => 0) 0 F p p) :
    KernelLe (fun _ _ => 0) 0 (kerMul (kerT F) F) (p*p) (p*p) :=
  (Bg.KernelProduct.proof Lattice I Lattice ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (kerT F) F p p p p
    le_rfl hp hp hp hp (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) ⟨hF.2, hF.1⟩ hF).2

private theorem precision_full {O : StepOps Lattice Lattice} {B c₀ : ℝ}
    (hB : 0 ≤ B) (hroot : KernelLe (fun _ _ => 0) 0 O.root B B)
    (havg : KernelLe (fun _ _ => 0) 0 O.avg B B) :
    let R := (√c₀+B)*4
    KernelLe (fun _ _ => 0) 0 (O.gram unitStep c₀) (R*R+B*B) (R*R+B*B) := by
  have hR : 0 ≤ (√c₀+B)*4 := by positivity
  exact kernel_add (gram_unweighted hR (rows_unweighted O.root hB hroot))
    (gram_unweighted hB havg)

private theorem precision_diff {O : StepOps Lattice Lattice} {g : StepGrid} {B c₀ s t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hroot : KernelLe (fun _ _ => 0) 0 O.root B B)
    (hcut : KernelLe (fun _ _ => 0) 0 (fun e f => (O.cut g s).root e f - O.root e f) t t) :
    ∀ x y, |(O.cut g s).gram unitStep c₀ x y - O.gram unitStep c₀ x y| ≤
      8 * ((√c₀+B)*4) * t := by
  have hroot' : KernelLe (fun _ _ => 0) 0 (O.cut g s).root B B := by
    apply EnergyLowerAt.kernel_bound_of_domination hroot
    intro e f
    simp only [StepOps.cut]
    split <;> simp
  have hD := rows_unweighted O.root (c₀ := c₀) hB hroot
  have hD' := rows_unweighted (O.cut g s).root (c₀ := c₀) hB hroot'
  have hdiff := row_kernel_difference unitStep c₀ (O.cut g s).root O.root
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 4) hB ht
    grad_unweighted hroot' hroot hcut
  have hcol (F : RowOf Lattice → Lattice → ℝ) (b : ℝ)
      (h : KernelLe (fun _ _ => 0) 0 F b b) (j : Lattice) :
      Summable (fun i => |F i j|) ∧ ∑' i, |F i j| ≤ b := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.2 j
  have hentry (i : RowOf Lattice) (j : Lattice) :
      |rowKer unitStep c₀ (O.cut g s).root i j - rowKer unitStep c₀ O.root i j| ≤ t*4 := by
    simpa using kernel_entry hdiff i j
  intro x y
  exact (WeightFactor.step_gram_difference (O.cut g s) O unitStep c₀ rfl
    (hcol _ _ hD') (hcol _ _ hD) (by positivity) hentry x y).trans_eq (by ring)

/-- The full precision has a uniform absolute budget, and perturbing the root
by a small absolute budget perturbs its entries by a fixed multiple of it. -/
theorem precision_error {g : StepGrid} {O : StepOps Lattice Lattice}
    {a B s c₀ t : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h : O.SmallOn g Periods.plane Periods.plane a B)
    (hcut : KernelLe (fun _ _ => 0) 0 (fun e f => (O.cut g s).root e f - O.root e f) t t) :
    let R := (√c₀ + B) * 4
    KernelLe (fun _ _ => 0) 0 (O.gram unitStep c₀) (R * R + B * B) (R * R + B * B) ∧
    ∀ x y, |(O.cut g s).gram unitStep c₀ x y - O.gram unitStep c₀ x y| ≤ 8 * R * t := by
  have hroot : KernelLe (fun _ _ => 0) 0 O.root B B :=
    kernel_unweighted (d := fun e f : EdgeOf Lattice => Periods.plane.dist e.1 f.1)
      ha (fun e f => plane_dist_nonneg e.1 f.1) h.root
  have havg : KernelLe (fun _ _ => 0) 0 O.avg B B :=
    kernel_unweighted (d := fun Y x => Periods.plane.dist
      (Periods.plane.blockBase g Periods.plane Y) x)
      ha (fun _ _ => plane_dist_nonneg _ _) h.avg
  exact ⟨precision_full (c₀ := c₀) hB hroot havg,
    precision_diff (g := g) (s := s) (c₀ := c₀) hB ht hroot hcut⟩

end SigmaModel.LowKernelEstimates
