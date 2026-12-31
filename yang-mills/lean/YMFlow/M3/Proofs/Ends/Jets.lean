module

public import YMFlow.M3.Proofs.Ends.CutWeight
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Misc.RS1
public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Misc.PI1

/-!
# l.ends, helper: the derivatives of the cutoff at the cell points (B:630-637)

`j1 χ R k` and `j2 χ R k l` are the first and second partial derivatives of `χ_R` for `R ≥ 4`, zero for `R < 4`. They are at most `C R⁻¹` and `C R⁻²`
and vanish outside `R ≤ |x| ≤ 2R`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology
open scoped ContDiff

open YMFlow YMFlow.M3

variable {χ : ℝ → ℝ}

/-- The derivatives of `χ_R` vanish off the annulus. -/
theorem jet_supp (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : q ≠ 0) {x : Dir → ℝ} (h : iteratedFDeriv ℝ q (chiR χ R) x ≠ 0) :
    R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  have hc := YMFlow.Lib.Misc.continuous_enorm4
  constructor
  · by_contra hn
    refine h ?_
    have e : chiR χ R =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (not_le.1 hn)] with y hy
      exact YMFlow.Lib.Misc.chiR_one hχ hR hy.le
    rw [(e.iteratedFDeriv ℝ q).eq_of_nhds, iteratedFDeriv_const_of_ne hq]; rfl
  · by_contra hn
    refine h ?_
    have e : chiR χ R =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (not_le.1 hn)] with y hy
      exact YMFlow.Lib.Misc.chiR_zero hχ hR hy.le
    rw [(e.iteratedFDeriv ℝ q).eq_of_nhds, iteratedFDeriv_const_of_ne hq]; rfl

/-- The first partial derivatives. -/
@[expose] def j1 (χ : ℝ → ℝ) (R : ℝ) (k : Dir) (x : Dir → ℝ) : ℝ := if 4 ≤ R then iteratedFDeriv ℝ 1 (chiR χ R) x (fun _ => Pi.single k 1) else 0

/-- The second partial derivatives. -/
@[expose] def j2 (χ : ℝ → ℝ) (R : ℝ) (k l : Dir) (x : Dir → ℝ) : ℝ := if 4 ≤ R then iteratedFDeriv ℝ 2 (chiR χ R) x ![Pi.single k 1, Pi.single l 1] else 0

theorem vec_sum (v : Dir → ℝ) : v = ∑ k, v k • (Pi.single k (1 : ℝ) : Dir → ℝ) := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem j1_sum {R : ℝ} (hR : 4 ≤ R) (x v : Dir → ℝ) : iteratedFDeriv ℝ 1 (chiR χ R) x (fun _ => v) = ∑ k, j1 χ R k x * v k := by
  rw [iteratedFDeriv_one_apply]
  conv_lhs => rw [vec_sum v, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold j1
  rw [if_pos hR, iteratedFDeriv_one_apply, map_smul, smul_eq_mul, mul_comm]

theorem j2_sum {R : ℝ} (hR : 4 ≤ R) (x u v : Dir → ℝ) : iteratedFDeriv ℝ 2 (chiR χ R) x ![u, v] = ∑ k, ∑ l, j2 χ R k l x * (u k * v l) := by
  rw [iteratedFDeriv_two_apply]
  show fderiv ℝ (fderiv ℝ (chiR χ R)) x u v = _
  conv_lhs => rw [vec_sum u, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [vec_sum v, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold j2
  rw [if_pos hR, iteratedFDeriv_two_apply, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  show _ = fderiv ℝ (fderiv ℝ (chiR χ R)) x (Pi.single k 1) (Pi.single l 1) * _
  ring

theorem single_norm (k : Dir) : ‖(Pi.single k (1 : ℝ) : Dir → ℝ)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

/-- The bounds of the derivatives. -/
theorem jets_le (hχ : IsCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ x, (∀ k, |j1 χ R k x| ≤ C * R⁻¹) ∧ ∀ k l, |j2 χ R k l x| ≤ C * R⁻¹ ^ 2 := by
  obtain ⟨C₁, h₁, b₁⟩ := chiR_deriv_bound hχ 1
  obtain ⟨C₂, h₂, b₂⟩ := chiR_deriv_bound hχ 2
  refine ⟨C₁ + C₂, by positivity, fun R hR x => ⟨fun k => ?_, fun k l => ?_⟩⟩
  · have hR0 : 0 < R := by linarith
    unfold j1
    split_ifs
    · refine ((iteratedFDeriv ℝ 1 (chiR χ R) x).le_opNorm _).trans ?_
      rw [Fin.prod_univ_one, single_norm, mul_one]
      refine (b₁ R hR0 x).trans ?_
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [abs_zero]; positivity
  · have hR0 : 0 < R := by linarith
    unfold j2
    split_ifs
    · refine ((iteratedFDeriv ℝ 2 (chiR χ R) x).le_opNorm _).trans ?_
      rw [Fin.prod_univ_two]
      show _ * (‖(Pi.single k (1 : ℝ) : Dir → ℝ)‖ * ‖(Pi.single l (1 : ℝ) : Dir → ℝ)‖) ≤ _
      rw [single_norm, single_norm, mul_one, mul_one]
      exact (b₂ R hR0 x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [abs_zero]; positivity

theorem j1_supp (hχ : IsCutoff χ) {R : ℝ} {k : Dir} {x : Dir → ℝ} (h : j1 χ R k x ≠ 0) : 4 ≤ R ∧ R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  unfold j1 at h
  split_ifs at h with hR
  · exact ⟨hR, jet_supp hχ (by linarith) one_ne_zero fun q => h (by rw [q]; rfl)⟩
  · exact absurd rfl h

theorem j2_supp (hχ : IsCutoff χ) {R : ℝ} {k l : Dir} {x : Dir → ℝ} (h : j2 χ R k l x ≠ 0) : 4 ≤ R ∧ R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  unfold j2 at h
  split_ifs at h with hR
  · exact ⟨hR, jet_supp hχ (by linarith) two_ne_zero fun q => h (by rw [q]; rfl)⟩
  · exact absurd rfl h

end YMFlow.M3.Proofs.Ends
