module

public import YMFlow.M2.Proofs.TreePolyN.Wexp
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: the coordinates of `𝒲^s(A)` as series of word polynomials (12:52, 12:77-79)

`Lco α M = ⟪u_α, skewPart M⟫` is a linear functional on the matrices; `theta x k` (`x = (e, α)`) is the
real word polynomial `Lco α (logW e (k+1))`, homogeneous of degree `k + 1`, with letters on the loop of
`e`, and `⟪u_α, 𝒲^s(A)_e⟫ = Σ_k s^k ev A (theta x k)` (`coord_Wfill_hasSum`) when the loop of `e` is
short enough for `|s| A`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The bound of one coordinate functional. -/
def CLα (α : LieIdx N) : ℝ :=
  ∑ i, ∑ j, (|Lib.Misc.Lco α (Matrix.single i j 1)| + |Lib.Misc.Lco α (Matrix.single i j Complex.I)|)

/-- A bound of the coordinate functionals. -/
def CL (N : ℕ) : ℝ := ∑ α : LieIdx N, CLα (N := N) α

theorem CLα_nonneg (α : LieIdx N) : 0 ≤ CLα α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem CL_nonneg : 0 ≤ CL N := Finset.sum_nonneg fun α _ => CLα_nonneg α

theorem abs_Lco_le (α : LieIdx N) (M : Lib.SUChart.Mat N) : |Lib.Misc.Lco α M| ≤ CL N * ‖M‖ :=
  (Lib.Misc.abs_lin_le (Lib.Misc.Lco α) M).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun α => CLα (N := N) α) (fun α _ => CLα_nonneg α) (Finset.mem_univ α))
    (norm_nonneg _))

theorem Lco_continuous (α : LieIdx N) : Continuous (Lib.Misc.Lco α) :=
  AddMonoidHomClass.continuous_of_bound (Lib.Misc.Lco α) (CL N) fun M => by
    rw [Real.norm_eq_abs]; exact abs_Lco_le α M

/-! ## Word polynomials with real coefficients from matrix ones -/

/-- The coefficientwise image under a linear functional. -/
def mapK (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) (κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)) : MonoidAlgebra ℝ (Word N) :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange (f := L) L.map_zero κ.coeff)

theorem mapK_coeff (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) (κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)) (w : Word N) :
    (mapK L κ).coeff w = L (κ.coeff w) := rfl

theorem support_mapK (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) (κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)) :
    (mapK L κ).coeff.support ⊆ κ.coeff.support := Finsupp.support_mapRange (hf := L.map_zero)

theorem ev_mapK (ψ : Lib.Taylor.Slot N → ℝ) (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) (κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)) :
    ev ψ (mapK L κ) = L (ev ψ κ) := by
  rw [ev_eq_of_subset ψ _ (support_mapK L κ), ev_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mapK_coeff, map_smul]

theorem Nw_mapK_le {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (α : LieIdx N)
    (κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)) : Nw φ (mapK (Lib.Misc.Lco α) κ) ≤ CL N * Nw φ κ := by
  rw [Nw_eq_of_subset _ (support_mapK _ κ), Nw, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mapK_coeff, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_Lco_le α _) (wt_nonneg hφ w)

theorem Hom.mapK {m : ℕ} {κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)} (h : Hom m κ) (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) :
    Hom m (mapK L κ) := fun w hw => h w (support_mapK L κ hw)

theorem Lett.mapK {S : Set (Lib.Taylor.Slot N)} {κ : MonoidAlgebra (Lib.SUChart.Mat N) (Word N)} (h : Lett S κ)
    (L : Lib.SUChart.Mat N →ₗ[ℝ] ℝ) : Lett S (mapK L κ) := fun w hw => h w (support_mapK L κ hw)

/-! ## The coefficients `θ_{x,k}` -/

/-- `θ_{x,k}`, `x = (e, α)`: the coefficient of `s^k` of `⟪u_α, 𝒲^s(A)_e⟫` as a word polynomial. -/
def theta (x : Lib.Taylor.Slot N) (k : ℕ) : MonoidAlgebra ℝ (Word N) :=
  mapK (Lib.Misc.Lco x.2) (logW x.1.1 x.1.2 (k + 1))

theorem theta_hom (x : Lib.Taylor.Slot N) (k : ℕ) : Hom (k + 1) (theta x k) := (logW_hom _ _ _).mapK _

theorem theta_lett (x : Lib.Taylor.Slot N) (k : ℕ) :
    Lett {y : Lib.Taylor.Slot N | ∃ a ∈ Lib.OneStep.loopL x.1.1 x.1.2, y.1 = a.1} (theta x k) := (logW_lett _ _ _).mapK _

theorem W0_mat (A : Field ℤ (Lie N)) (z : Pt ℤ) (i : Dir) :
    (W0 A (z, i)).mat = ev (Lib.Taylor.coord A) (logW z i 1) := by
  rw [logW_one, map_list_sum, List.map_map, Lib.OneStep.W0_eq_loop]
  change matL _ = _
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, ev_letter, map_smul]
  rfl

theorem coord_W0 (A : Field ℤ (Lie N)) (x : Lib.Taylor.Slot N) :
    Lib.Taylor.coord (W0 A) x = ev (Lib.Taylor.coord A) (theta x 0) := by
  rw [theta, ev_mapK, ← W0_mat, Lib.Misc.Lco_mat]
  rfl

/-- The expansion of the coordinates of `𝒲^s(A)` in powers of `s`. -/
theorem coord_Wfill_hasSum (A : Field ℤ (Lie N)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) (s : ℝ) (x : Lib.Taylor.Slot N)
    (hσ : sigL (fun y => |s| * φ y) x.1.1 x.1.2 ≤ 1 / 4) :
    HasSum (fun k => s ^ k * ev (Lib.Taylor.coord A) (theta x k)) (Lib.Taylor.coord (Wfill s A) x) := by
  by_cases hs : s = 0
  · subst hs
    have e : Lib.Taylor.coord (Wfill 0 A) x = ev (Lib.Taylor.coord A) (theta x 0) := by
      rw [← coord_W0]; simp [Lib.Taylor.coord, Wfill]
    rw [e]
    convert hasSum_single (f := fun k => (0 : ℝ) ^ k * ev (Lib.Taylor.coord A) (theta x k)) 0
      (fun k hk => by simp [zero_pow hk]) using 1
    simp
  · have hB : ∀ y, |Lib.Taylor.coord (s • A) y| ≤ |s| * φ y := by
      intro y
      rw [coord_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hA y) (abs_nonneg s)
    have hφ' : ∀ y, 0 ≤ |s| * φ y := fun y => mul_nonneg (abs_nonneg s) (hφ y)
    obtain ⟨h1, -⟩ := hol_log (s • A) hφ' hB x.1.1 x.1.2 hσ
    have e1 : ∀ m, ev (Lib.Taylor.coord (s • A)) (logW x.1.1 x.1.2 m) =
        s ^ m • ev (Lib.Taylor.coord A) (logW x.1.1 x.1.2 m) := by
      intro m
      rw [coord_smul]
      exact ev_scale (logW_hom _ _ m) s
    simp only [e1] at h1
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, logW_zero, map_zero, smul_zero,
      sub_zero] at h2
    have h3 := (h2.const_smul s⁻¹).map (Lib.Misc.Lco x.2) (Lco_continuous _)
    convert h3 using 1
    · funext k
      simp only [Function.comp_apply, theta, ev_mapK, smul_smul, map_smul, smul_eq_mul]
      rw [show s⁻¹ * s ^ (k + 1) = s ^ k by field_simp; ring]
    · simp only [Lib.Taylor.coord, Wfill, if_neg hs, logSU, inner_smul_right, map_smul, Lib.Misc.Lco_apply,
        smul_eq_mul]

/-! ## Sizes -/

theorem sigL_le {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) {g : Link ℤ → ℝ}
    (hg : ∀ e β, φ (e, β) ≤ g e) (z : Pt ℤ) (i : Dir) :
    sigL φ z i ≤ K0 N * ((Lib.OneStep.loopL z i).map fun a => g a.1).sum := by
  unfold sigL
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun a _ => Nw_letter_le hφ a (hg a.1)

/-- The loop of a link at distance at most `r`, with weights at most `c`. -/
theorem sigL_const {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x, φ x ≤ c)
    (z : Pt ℤ) (i : Dir) (r : ℕ) (hz : ∀ a, |z a| ≤ r) : sigL φ z i ≤ K0 N * (c * (8 * r + 9)) := by
  refine (sigL_le hφ (g := fun _ => c) (fun e β => hc _) z i).trans ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hl : ((Lib.OneStep.loopL z i).length : ℝ) ≤ 8 * r + 9 := by exact_mod_cast (loopL_near z i r hz).1
  refine mul_le_mul_of_nonneg_left ?_ K0_nonneg
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hl hc0

/-- The sizes of the coefficients `θ_{x,k}`. -/
theorem theta_sum_le {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) {t : ℝ} (ht : 0 < t) (x : Lib.Taylor.Slot N)
    (hσ : sigL (fun y => t * φ y) x.1.1 x.1.2 ≤ 1 / 4) :
    Summable (fun k => t ^ k * Nw φ (theta x k)) ∧ ∑' k, t ^ k * Nw φ (theta x k) ≤ CL N / t := by
  have hφ' : ∀ y, 0 ≤ t * φ y := fun y => mul_nonneg ht.le (hφ y)
  obtain ⟨hs, hle⟩ := logW_Nw hφ' x.1.1 x.1.2 hσ
  have e : ∀ m, Nw (fun y => t * φ y) (logW x.1.1 x.1.2 m) = t ^ m * Nw φ (logW x.1.1 x.1.2 m) :=
    fun m => Nw_scale (logW_hom _ _ m) t
  have hs1 : Summable fun k => t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1)) := by
    have := (summable_nat_add_iff 1).mpr hs
    simpa only [e] using this
  have hb : ∀ k, t ^ k * Nw φ (theta x k) ≤
      CL N / t * (t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1))) := by
    intro k
    have h := Nw_mapK_le hφ x.2 (logW x.1.1 x.1.2 (k + 1))
    calc t ^ k * Nw φ (theta x k) ≤ t ^ k * (CL N * Nw φ (logW x.1.1 x.1.2 (k + 1))) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg ht.le k)
      _ = CL N / t * (t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1))) := by
          field_simp
          ring
  have hsum : Summable fun k => t ^ k * Nw φ (theta x k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg ht.le k) (Nw_nonneg hφ _)) hb
      (hs1.mul_left _)
  refine ⟨hsum, ?_⟩
  have h1 : ∑' k, t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1)) ≤ 1 := by
    have h0 := hs.tsum_eq_zero_add
    rw [logW_zero, Nw_zero, zero_add] at h0
    simp only [e] at h0 hle
    rw [← h0]
    exact hle
  calc ∑' k, t ^ k * Nw φ (theta x k)
      ≤ ∑' k, CL N / t * (t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1))) :=
        hsum.tsum_le_tsum hb (hs1.mul_left _)
    _ = CL N / t * ∑' k, t ^ (k + 1) * Nw φ (logW x.1.1 x.1.2 (k + 1)) := tsum_mul_left
    _ ≤ CL N / t * 1 := mul_le_mul_of_nonneg_left h1 (div_nonneg CL_nonneg ht.le)
    _ = CL N / t := mul_one _

end YMFlow.M2.Proofs.TreePolyN
