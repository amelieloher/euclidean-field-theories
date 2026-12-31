module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S8b.Fixed.KernelComparison
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8b.Zstep.MassKernelMove
import Phi44.Proofs.S8b.Zstep.WindowBounds

/-! Localized continuity of the precision and mass-projection kernels
needed for the fixed-level fitting equations (paper lines 2424–2428). -/

open Filter Set Matrix
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

private theorem fixed_parameter_jet_stiff {F : ℝ × ℝ → ℝ} {ν t : ℝ}
    (h : DifferentiableAt ℝ F (ν, t)) :
    parameterJet F [(1, 0)] (ν, t) = deriv (fun v => F (v, t)) ν :=
  ((h.hasFDerivAt.comp_hasDerivAt ν
    ((hasDerivAt_id ν).prodMk (hasDerivAt_const ν t))).deriv).symm

private theorem fixed_parameter_jet_mass {F : ℝ × ℝ → ℝ} {ν t : ℝ}
    (h : DifferentiableAt ℝ F (ν, t)) :
    parameterJet F [(0, 1)] (ν, t) = deriv (fun v => F (ν, v)) t :=
  ((h.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t ν).prodMk (hasDerivAt_id t))).deriv).symm

private theorem precision_smooth {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) (ν, t) :=
  (((referenceMatricesContDiff b N m).1 x y).2).contDiffAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hν, ht⟩)

private theorem paramJet_stiffMass {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    parameterJet (fun z : ℝ × ℝ => (refCov b m N z.1 z.2)⁻¹ x y) [(1, 0), (0, 1)] (ν, t) =
      deriv (fun v => refInvDerivT b m N v t x y) ν := by
  let Q (z : ℝ × ℝ) := (refCov b m N z.1 z.2)⁻¹ x y
  let P := parameterJet Q [(0, 1)]
  have hs : ContDiffAt ℝ ∞ P (ν, t) :=
    ((precision_smooth m hν ht x y).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  change parameterJet P [(1, 0)] (ν, t) = _
  rw [fixed_parameter_jet_stiff (hs.differentiableAt (by simp))]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hν] with u hu
  exact fixed_parameter_jet_mass ((precision_smooth m hu ht x y).differentiableAt (by simp))

private theorem abs_difference_decay {c D L h d u v : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hh : 0 ≤ h)
    (hu : |u| ≤ D * Real.exp (-c * d)) (hv : |v| ≤ D * Real.exp (-c * d))
    (hchange : |u - v| ≤ L * h) :
    |u - v| ≤ √(2 * D * L) * √h * Real.exp (-(c / 2) * d) := by
  have he := (abs_sub u v).trans (add_le_add hu hv)
  have he' : |u - v| ≤ 2 * D * Real.exp (-c * d) := by linarith only [he]
  have hs := mul_le_mul hchange he' (abs_nonneg _) (mul_nonneg hL hh)
  have hh' : (|u - v|) ^ 2 ≤ (2 * D * L) * h * Real.exp (-c * d) := by
    nlinarith only [hs]
  calc
    _ ≤ √((2 * D * L) * h * Real.exp (-c * d)) :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 hh'
    _ = _ := by
      have he : √(Real.exp (-c * d)) = Real.exp (-(c / 2) * d) := by
        apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).2
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [Real.sqrt_mul (by positivity : 0 ≤ (2 * D * L) * h),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * D * L), he]

/-- At fixed level the four kernels read in the fit and its derivative
have a common exponential bound and a common square-root modulus in
the two reference parameters, uniformly in the torus side. -/
public theorem ref_fit_kernel_moves (ha : GaussianReference.alias.Stmt) (hG : GaussianReference.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) :
    ∃ c > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
    ∀ x y : TorusSite N, ∀ {ν ν' t t' : ℝ},
      ν ∈ Ioo (1 / 2 : ℝ) 2 → ν' ∈ Ioo (1 / 2 : ℝ) 2 →
      t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
      let h := √(|ν' - ν| + |t' - t|)
      let U := (refCov b m N ν t)⁻¹ x y
      let U' := (refCov b m N ν' t')⁻¹ x y
      let V := refInvDerivT b m N ν t x y
      let V' := refInvDerivT b m N ν' t' x y
      let S := refInvDerivNu b m N ν t x y
      let S' := refInvDerivNu b m N ν' t' x y
      let T := deriv (fun u => refInvDerivT b m N u t x y) ν
      let T' := deriv (fun u => refInvDerivT b m N u t' x y) ν'
      (∀ a ∈ [U, V, S, T], |a| ≤ L * Real.exp (-c * torusDist x y)) ∧
      (∀ a ∈ [U' - U, V' - V, S' - S, T' - T], |a| ≤ L * h * Real.exp (-c * torusDist x y)) := by
  obtain ⟨c₀, hc₀, D₀, hD₀, hRef⟩ := hG
  obtain ⟨c₁, hc₁, D₁, hD₁, hLip⟩ := zstep_massKernel_move ⟨c₀, hc₀, D₀, hD₀, hRef⟩
  obtain ⟨L₀, hL₀, hQ⟩ := precision_jet_move ha hb ho m []
  obtain ⟨L₁, hL₁, hP⟩ := precision_jet_move ha hb ho m [(0, 1)]
  obtain ⟨L₂, hL₂, hS⟩ := precision_jet_move ha hb ho m [(1, 0)]
  obtain ⟨L₃, hL₃, hT⟩ := precision_jet_move ha hb ho m [(1, 0), (0, 1)]
  let c := min c₀ c₁
  let D := D₀ + D₁
  let C := L₀ + L₁ + L₂ + L₃
  let L := D + √(2 * D * C)
  have hc : 0 < c := lt_min hc₀ hc₁
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c / 2, by positivity, L, by dsimp [L]; positivity, ?_⟩
  intro N _ hN x y ν ν' t t' hν hν' ht ht'
  let d := torusDist x y
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  let f (z : ℝ × ℝ) := (refCov b m N z.1 z.2)⁻¹ x y
  have hdecay (v s : ℝ) (hv : v ∈ Ioo (1 / 2 : ℝ) 2) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∀ a ∈ [f (v, s), refInvDerivT b m N v s x y, refInvDerivNu b m N v s x y,
        deriv (fun u => refInvDerivT b m N u s x y) v], |a| ≤ D * Real.exp (-c * d) := by
    have hh := ((hRef b hb ho).1 N hN m v (Ioo_subset_Icc_self hv) s ⟨hs.1, hs.2.le⟩).2.2.2.2.2.1 x y
    change |f (v, s)| + |refInvDerivNu b m N v s x y| + |refInvDerivT b m N v s x y| ≤
      D₀ * Real.exp (-c₀ * d) at hh
    have h₀ : D₀ * Real.exp (-c₀ * d) ≤ D * Real.exp (-c * d) :=
      mul_le_mul (by dsimp [D]; linarith) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hd)) (Real.exp_nonneg _) hD.le
    have hdV : |deriv (fun u => refInvDerivT b m N u s x y) v| ≤ D₁ * Real.exp (-c₁ * d) := by
      rw [← Real.norm_eq_abs]
      refine norm_deriv_le_of_lip' (by positivity) ?_
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [d, mul_right_comm D₁] using hLip b N hb ho hN m s ⟨hs.1, hs.2.le⟩ v
        (Ioo_subset_Icc_self hv) w (Ioo_subset_Icc_self hw) x y
    have h₁ : D₁ * Real.exp (-c₁ * d) ≤ D * Real.exp (-c * d) :=
      mul_le_mul (by dsimp [D]; linarith) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd)) (Real.exp_nonneg _) hD.le
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl)
    · exact (show |f (v, s)| ≤ D₀ * Real.exp (-c₀ * d) by
        linarith only [hh, abs_nonneg (refInvDerivNu b m N v s x y),
          abs_nonneg (refInvDerivT b m N v s x y)]).trans h₀
    · exact (show |refInvDerivT b m N v s x y| ≤ D₀ * Real.exp (-c₀ * d) by
        linarith only [hh, abs_nonneg (f (v, s)),
          abs_nonneg (refInvDerivNu b m N v s x y)]).trans h₀
    · exact (show |refInvDerivNu b m N v s x y| ≤ D₀ * Real.exp (-c₀ * d) by
        linarith only [hh, abs_nonneg (f (v, s)),
          abs_nonneg (refInvDerivT b m N v s x y)]).trans h₀
    · exact hdV.trans h₁
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans hν.1
  have hvpos : 0 < ν' := (by norm_num : (0 : ℝ) < 1 / 2).trans hν'.1
  have hreg := (precision_smooth (b := b) m hνpos ht.1 x y).differentiableAt (by simp)
  have hreg' := (precision_smooth (b := b) m hvpos ht'.1 x y).differentiableAt (by simp)
  have hQ' := hQ N hN x y (ν, t) (ν', t') ⟨hν, ht⟩ ⟨hν', ht'⟩
  have hP' := hP N hN x y (ν, t) (ν', t') ⟨hν, ht⟩ ⟨hν', ht'⟩
  have hS' := hS N hN x y (ν, t) (ν', t') ⟨hν, ht⟩ ⟨hν', ht'⟩
  have hT' := hT N hN x y (ν, t) (ν', t') ⟨hν, ht⟩ ⟨hν', ht'⟩
  rw [fixed_parameter_jet_mass hreg, fixed_parameter_jet_mass hreg'] at hP'
  rw [fixed_parameter_jet_stiff hreg, fixed_parameter_jet_stiff hreg'] at hS'
  rw [paramJet_stiffMass m hνpos ht.1 x y, paramJet_stiffMass m hvpos ht'.1 x y] at hT'
  dsimp only
  constructor
  · intro a ha'
    refine (hdecay ν t hν ht a ha').trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc]) hd))
      (Real.exp_nonneg _) (by dsimp [L]; positivity)
  · let Δ := |ν' - ν| + |t' - t|
    have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
    have hn : ‖(ν', t') - (ν, t)‖ ≤ Δ := by
      simpa only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs] using
        max_le (le_add_of_nonneg_right (abs_nonneg (t' - t))) (le_add_of_nonneg_left (abs_nonneg (ν' - ν)))
    have get {X Y A : ℝ}
        (hX : |X| ≤ D * Real.exp (-c * d)) (hY : |Y| ≤ D * Real.exp (-c * d))
        (hXY : |X - Y| ≤ A * ‖(ν', t') - (ν, t)‖) (hA : 0 ≤ A) (hAC : A ≤ C) :
        |X - Y| ≤ L * √Δ * Real.exp (-(c / 2) * d) :=
      (abs_difference_decay hD.le hC.le hΔ hX hY
        (hXY.trans (mul_le_mul hAC hn (norm_nonneg _) hC.le))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hD.le) (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
    intro a ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl
    · exact get (hdecay ν' t' hν' ht' _ (by simp [f])) (hdecay ν t hν ht _ (by simp [f]))
        hQ' hL₀.le (by dsimp [C]; linarith)
    · exact get (hdecay ν' t' hν' ht' _ (by simp)) (hdecay ν t hν ht _ (by simp))
        hP' hL₁.le (by dsimp [C]; linarith)
    · exact get (hdecay ν' t' hν' ht' _ (by simp)) (hdecay ν t hν ht _ (by simp))
        hS' hL₂.le (by dsimp [C]; linarith)
    · exact get (hdecay ν' t' hν' ht' _ (by simp)) (hdecay ν t hν ht _ (by simp))
        hT' hL₃.le (by dsimp [C]; linarith)

end Phi44.Proofs.Fixed
