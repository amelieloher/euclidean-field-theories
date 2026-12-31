module
public import SigmaModel.Proofs.Obs.Isometry.StepBounds
public import SigmaModel.Proofs.Obs.Isometry.StepCovariance
public import SigmaModel.Proofs.Obs.Isometry.CoarseFactor
public import SigmaModel.Proofs.Obs.Isometry.MixedFactor

/-! Uniform scalar transverse coefficients a and v in L992–L999 (Isometry). -/
public section
namespace SigmaModel.ObsIsometry
open Bg ObsFold ObsEdgeLift
open scoped Matrix
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

theorem form_dist_mono {f f' : Lattice → ℝ} {a b M N : ℝ}
    (h : FormDistLe f f' a M) (hab : b ≤ a) (hMN : M ≤ N) :
    FormDistLe f f' b N := by
  intro S
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)))
    (abs_nonneg _)).trans ((h S).trans hMN)

theorem form_dist_of_kernel {f f' : Lattice → ℝ} {a B C : ℝ}
    (h : KernelLe (fun x y : Lattice => euclNorm (x - y)) a
      (fun x y => convKer f x y - convKer f' x y) B C) : FormDistLe f f' a B := by
  intro S
  have hs := (h.1 0).1.sum_le_tsum S (fun _ _ => by positivity)
  exact (by simpa only [convKer, sub_zero, zero_sub, euclNorm_neg, Real.norm_eq_abs]
    using hs.trans (h.1 0).2)

namespace StepInput
variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : StepInput A p a B)
@[expose] noncomputable def Hcoef : EdgeCoef := fun z i j => d.H (0, i) (z, j)

theorem Hcoef_kernel : edgeKer d.Hcoef = d.H := by
  funext e f
  have h := d.H_shift (0, e.2) (f.1 - e.1, f.2) e.1
  change d.H (0, e.2) (f.1 - e.1, f.2) = d.H e f
  simpa only [zero_add, sub_add_cancel] using h.symm

theorem Hcoef_bound {r : ℝ} (hr : 0 < r) (hra : r ≤ a) (hrc : r ≤ p.c) (hB : 0 < B) :
    d.Hcoef.DistLe 0 r (2 * (p.B ^ 2 * (p.B + 2 * B ^ 2 * p.B + 8 * Real.exp (2 * r)))) := by
  have hh := d.H_budget hr hra hrc hB
  rw [← d.Hcoef_kernel] at hh
  have he : (fun e f => edgeKer d.Hcoef e f - edgeKer 0 e f) = edgeKer d.Hcoef := by
    funext e f; simp [edgeKer]
  rw [← he] at hh
  exact coef_bound_of_kernel hh
end StepInput

/-- Scalar factors of the preliminary transverse terms with uniform budgets. -/
structure DefectFamily (A : ℕ → ℝ) {F : FormClass} (p : PreliminaryFamily F)
    (a B : ℝ) where
  acoef : StepInput A p a B → Lattice → ℝ
  vcoef : StepInput A p a B → Lattice → ℝ
  lift : StepInput A p a B → Lattice → Lattice → ℝ
  b : ℝ
  M : ℝ
  N : ℝ
  b_pos : 0 < b
  M_pos : 0 < M
  N_pos : 0 < N
  a_bound : ∀ d, FormDistLe (acoef d) 0 b M
  v_bound : ∀ d, FormDistLe (vcoef d) 0 b (N / (d.g.side : ℝ)^2)
  lift_bound : ∀ d, KernelLe (fun x Y => d.g.centreDist x Y / d.g.side) b (lift d)
      (N / (d.g.side : ℝ)^2) N
  factor_a : ∀ d, d.H = curlKerᵀₖ ⬝ (convKer (acoef d) ⬝ curlKer)
  factor_lift : ∀ d, lift d ⬝ curlKer = d.W
  factor_v : ∀ d, (lift d)ᵀₖ ⬝ lift d = convKer (vcoef d)
  lift_shift : ∀ d x Y Z, lift d (x + d.g.mat *ᵥ Z) (Y + Z) = lift d x Y

theorem exists_defect_family (A : ℕ → ℝ) {F : FormClass} (p : PreliminaryFamily F)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B) : Nonempty (DefectFamily A p a B) := by
  let r := min a p.c
  have hr : 0 < r := lt_min ha p.c_pos
  have hra : r ≤ a := min_le_left _ _
  have hrc : r ≤ p.c := min_le_right _ _
  let M₀ := 2 * (p.B ^ 2 * (p.B + 2 * B ^ 2 * p.B + 8 * Real.exp (2 * r)))
  have hpB := p.B_pos
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨DA, b₁, C₁, hb₁, hC₁, hDA, _⟩ := coarse_curl_factor r hr
  obtain ⟨DL, b₂, C₂, hb₂, hC₂, hDL⟩ := mixed_curl_factor r hr
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  let ac (d : StepInput A p a B) := DA d.Hcoef
  let L (d : StepInput A p a B) (x Y : Lattice) :=
    DL (fun z i => d.W x (d.g.index x + z, i)) (Y - d.g.index x)
  let vc (d : StepInput A p a B) (z : Lattice) := kerMul (kerT (L d)) (L d) 0 z
  let M := C₁ * M₀
  let N₀ := C₂ * (2 * (p.B ^ 2 * B))
  let N := max (25 * N₀) (25 * N₀ ^ 2)
  have hN₀ : 0 < N₀ := by dsimp [N₀]; positivity
  have hN : 0 < N := (by positivity : 0 < 25 * N₀).trans_le (le_max_left _ _)
  have hA (d : StepInput A p a B) := hDA M₀ d.Hcoef (d.Hcoef_bound hr hra hrc hB)
    (by rw [d.Hcoef_kernel]; exact d.H_symm ha.le)
    (by rw [d.Hcoef_kernel]; exact d.H_zero ha.le)
  have hL (d : StepInput A p a B) := hDL d.g d.grid.lawful d.W
    (2 * (p.B ^ 2 * B / (d.g.side : ℝ)^2)) (by positivity)
    (d.W_abs ha.le) (d.W_row_budget hr hra hrc hB) (d.W_zero ha.le) d.W_shift
  have hLb (d : StepInput A p a B) :
      KernelLe (fun x Y => d.g.centreDist x Y / d.g.side) b (L d)
        (N₀ / (d.g.side : ℝ)^2) (25 * N₀) := by
    have hh := (hL d).2.1
    have he := cost_weaken hh (fun x Y =>
      mul_le_mul_of_nonneg_right (min_le_right b₁ b₂)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
    have hside : 0 < (d.g.side : ℝ) := by exact_mod_cast d.grid.lawful.side_pos
    convert he using 1 <;> dsimp [N₀] <;> field_simp
  have hVeq (d : StepInput A p a B) : convKer (vc d) = (L d)ᵀₖ ⬝ L d := by
    funext Y Z
    unfold convKer vc
    let E := Equiv.addRight (d.g.mat *ᵥ Y)
    change (∑' x, L d x 0 * L d x (Z - Y)) = ∑' x, L d x Y * L d x Z
    rw [← E.tsum_eq (fun x => L d x Y * L d x Z)]
    apply tsum_congr
    intro x
    have he₁ := (hL d).2.2 x 0 Y
    have he₂ := (hL d).2.2 x (Z - Y) Y
    simp only [zero_add, sub_add_cancel] at he₁ he₂
    exact congrArg₂ (· * ·) he₁.symm he₂.symm
  have hVb (d : StepInput A p a B) : FormDistLe (vc d) 0 b (N / (d.g.side : ℝ)^2) := by
    let x := finePlace d.g
    let y := coarsePlace d.g
    have h := hLb d
    have h₁ : KernelLe (fun i j => ‖x i - y j‖) b (L d)
        (N₀ / (d.g.side : ℝ)^2) (25 * N₀) := by
      have he : (fun i j => ‖x i - y j‖) =
          (fun i j => d.g.centreDist i j / d.g.side) :=
        funext fun i => funext fun j => mixedPlace_dist d.grid.lawful i j
      rw [he]
      exact h
    have h₂ : KernelLe (fun i j => ‖y i - x j‖) b (L d)ᵀₖ
        (25 * N₀) (N₀ / (d.g.side : ℝ)^2) := by
      have he (i j : Lattice) : ‖y i - x j‖ = ‖x j - y i‖ := norm_sub_rev _ _
      exact ⟨fun i => by simpa only [kerT, he] using h₁.2 i,
        fun j => by simpa only [kerT, he] using h₁.1 j⟩
    have hh := position_mul y x y hb.le (by positivity) (by positivity) (by positivity)
      (by positivity) h₂ h₁
    have hv : KernelLe (fun x y : Lattice => euclNorm (x - y)) b (convKer (vc d))
        (25 * N₀ ^ 2 / (d.g.side : ℝ)^2) (25 * N₀ ^ 2 / (d.g.side : ℝ)^2) := by
      rw [← hVeq d] at hh
      have he : (fun i j => ‖y i - y j‖) = (fun i j => euclNorm (i - j)) :=
        funext fun i => funext fun j => coarsePlace_dist d.grid.lawful i j
      rw [he] at hh
      convert hh using 1 <;> ring
    have he := form_dist_of_kernel (f' := 0) (f := vc d) (by
      change KernelLe _ _ (fun x y => convKer (vc d) x y - 0) _ _
      simpa only [sub_zero] using hv)
    exact form_dist_mono he le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨⟨ac, vc, L, b, M, N, hb, by dsimp [M]; positivity, hN,
    ?_, hVb, ?_, ?_, ?_, fun d => (hVeq d).symm, ?_⟩⟩
  · intro d
    exact form_dist_mono (hA d).1 (min_le_left _ _) le_rfl
  · intro d
    exact ObsEnergy.kernel_mono (hLb d)
      (div_le_div_of_nonneg_right (by
        have he : N₀ ≤ 25 * N₀ := by linarith
        exact he.trans (le_max_left _ _)) (by positivity)) (le_max_left _ _)
  · intro d
    rw [← d.Hcoef_kernel]
    exact (hA d).2
  · intro d
    exact (hL d).1
  · intro d
    exact (hL d).2.2
end SigmaModel.ObsIsometry
