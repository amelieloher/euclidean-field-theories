module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Resolvent

/-! Weighted covariance and prediction differences on the reference grid, P2:L3240. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact SigmaModel.Pred ObsFold

noncomputable section

abbrev exponentialMass (a : ℝ) : ℝ := ∑' z : Lattice, Real.exp (-a * stepNorm z)

theorem exponentialMass_nonneg (a : ℝ) : 0 ≤ exponentialMass a :=
  tsum_nonneg fun _ => Real.exp_nonneg _

private theorem mul_unweighted {K J : Lattice → Lattice → ℝ} {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (h : KernelLe latticeDistance 0 K R R)
    (hj : KernelLe latticeDistance 0 J S S) :
    KernelLe latticeDistance 0 (kerMul K J) (R*S) (R*S) :=
  (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ latticeDistance latticeDistance
    latticeDistance 0 K J R R S S le_rfl hR hR hS hS latticeDistance_nonneg
    latticeDistance_nonneg latticeDistance_triangle h hj).2

private theorem remove_weight {K : Lattice → Lattice → ℝ} {r R : ℝ} (hr : 0 ≤ r)
    (h : KernelLe latticeDistance r K R R) : KernelLe latticeDistance 0 K R R := by
  simpa only [Real.exp_zero, one_mul] using reweight (e := latticeDistance) (b := 0) (c := 0)
    h (fun x y => by
      simpa only [zero_mul, zero_add] using mul_nonneg hr (latticeDistance_nonneg x y))

theorem covariance_prediction_bounds (L : ℕ) (hL : 2 ≤ L)
    (a B h r E M : ℝ) (hB : 0 < B) (hr : 0 < r) (hra : r < a)
    (hrh : r < h) (hE : 0 < E) (hM : 0 < M) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (A : ℕ → ℝ) (κ κ₀ : Lattice → ℝ)
      (C C₀ : Lattice → Lattice → ℝ) (t : ℝ), 0 ≤ t →
      g.Legal → g.L = L → g.remainder = 0 → (ordinaryGrid φ g.L).IsRegular A →
      Summable (fun x => |κ x|) → Summable (fun x => |κ₀ x|) →
      g.IsLiftInverse φ (convKer κ) C → (ordinaryGrid φ g.L).IsCovariance κ₀ C₀ →
      (∀ x y, |C x y| ≤ B * (g.L : ℝ)^2 * Real.exp (-a*stepNorm (x-y)/g.L)) →
      (∀ x y, |κ₀ (y-x)-κ (y-x)| ≤ E*t*Real.exp (-(h/2)*latticeDistance x y)) →
      KernelLe latticeDistance 0 C₀ M M →
      KernelLe (blockDistance g) r (g.liftP φ C₀) M ((g.L : ℝ)^2*M) →
      KernelLe latticeDistance 0 C U U ∧
      KernelLe latticeDistance 0 (fun x y => C x y-C₀ x y) (V*t) (V*t) ∧
      KernelLe (blockDistance g) r (fun x y => g.liftP φ C x y-g.liftP φ C₀ x y)
        (V*t) ((g.L : ℝ)^2*(V*t)) := by
  let U := B*(L : ℝ)^2*exponentialMass (a/L-r/L)
  let K := E*exponentialMass (h/2-r/L)
  let J := Real.exp (2*r)
  have hLp : (0 : ℝ) < L := by positivity
  have hU : 0 ≤ U := by dsimp [U]; exact mul_nonneg (by positivity) (exponentialMass_nonneg _)
  have hK : 0 ≤ K := mul_nonneg hE.le (exponentialMass_nonneg _)
  have hJ : 0 ≤ J := Real.exp_nonneg _
  let V := U*K*M + (J*U)*(J*K)*M + 1
  refine ⟨U+1, V, by linarith, by dsimp [V]; positivity, ?_⟩
  intro g φ A κ κ₀ C C₀ t ht hg hgL hgR hreg hk hk₀ hc hc₀ hdec hdiff hc₀b hp₀
  let Δ := fun x y : Lattice => κ₀ (y-x)-κ (y-x)
  have ha' : r / L < a / L := div_lt_div_of_pos_right hra hLp
  have hh' : r / L < h/2 := by
    rw [div_lt_iff₀ hLp]
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hhp : 0 ≤ h := by linarith
    nlinarith [mul_nonneg hhp (sub_nonneg.mpr hL')]
  have hbC : KernelLe latticeDistance (r/L) C U U := by
    apply exp_kernel ha'
    intro x y
    have hh := hdec x y
    rw [hgL, show -a * (stepNorm (x-y) : ℝ) / L = -(a/L) * stepNorm (x-y) by ring] at hh
    exact hh
  have hbΔ : KernelLe latticeDistance (r/L) Δ (K*t) (K*t) := by
    have H := exp_kernel hh' hdiff
    convert H using 1 <;> dsimp [K, exponentialMass] <;> ring
  have hfC := remove_weight (div_nonneg hr.le hLp.le) hbC
  have hfΔ := remove_weight (div_nonneg hr.le hLp.le) hbΔ
  obtain ⟨h1,h2⟩ := comparison_identities hg hgR hreg hk hk₀ hc hc₀
    (AbsBound.of_weighted le_rfl latticeDistance_nonneg hfC)
    (AbsBound.of_weighted le_rfl latticeDistance_nonneg hfΔ)
  refine ⟨ObsEnergy.kernel_mono hfC (by linarith) (by linarith), ?_, ?_⟩
  · rw [h1]
    have hbound := mul_unweighted hU (by positivity)
      hfC (mul_unweighted (mul_nonneg hK ht) hM.le hfΔ hc₀b)
    apply ObsEnergy.kernel_mono hbound <;> dsimp [V] <;>
      nlinarith [mul_nonneg (show 0 ≤ (J*U)*(J*K)*M by positivity) ht]
  · rw [h2]
    have hcI := indexed_kernel hg hr.le (by rw [hgL]) hbC
    have hdI := indexed_kernel hg hr.le (by rw [hgL]) hbΔ
    have hp₀' : KernelLe (fun x Y => blockDistance g x (id Y)) r (g.liftP φ C₀)
        M ((g.L : ℝ)^2*M) := hp₀
    have hdP := index_mul hr.le (show 0 ≤ J*(K*t) by positivity) (by positivity)
      hM.le (by positivity) hdI hp₀'
    have hP := index_mul hr.le (show 0 ≤ J*U by positivity) (by positivity)
      (show 0 ≤ (J*(K*t))*M by positivity) (by positivity) hcI hdP
    apply ObsEnergy.kernel_mono hP
    · dsimp [V]
      nlinarith [mul_nonneg (show 0 ≤ U*K*M by positivity) ht]
    · calc
        _ = (g.L : ℝ)^2 * ((J*U)*(J*K)*M*t) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          dsimp [V]
          nlinarith [mul_nonneg (show 0 ≤ U*K*M by positivity) ht]

end
end SigmaModel.GradReferenceWeights
