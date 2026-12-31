module

public import SigmaModel.Proofs.Obs.Isometry.DefectSymmetry
public import SigmaModel.Proofs.Obs.Isometry.StepComparison

/-!
# Comparisons of the uniquely determined scalar transverse factors
(Isometry, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift
open scoped Matrix

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

namespace DefectFamily
variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (D : DefectFamily A p a B)

/-- A fixed-side estimate. The constants can be chosen before the two
steps. The scalar defect is linear in H; the second one is a Gram of the
fine curl coefficient. -/
theorem comparison {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (ell : ℕ) (hell : 0 < ell) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ b ≤ D.b ∧
      ∀ (d d' : StepInput A p a B) (t : ℝ),
        d.g = d'.g → d.g.side = ell → 0 ≤ t → 0 ≤ a →
        KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) r
          (d.H - d'.H) (L*t) (L*t) →
        KernelLe (fun x f => d.g.centreDist x f.1 / d.g.side) r
          (d.W - d'.W) (L*t) (L*t) →
        FormDistLe (D.acoef d) (D.acoef d') b (C*t) ∧
          FormDistLe (D.vcoef d) (D.vcoef d') b (C*t) := by
  obtain ⟨DA, b₁, C₁, hb₁, hC₁, hDA, _⟩ := coarse_curl_factor r hr
  obtain ⟨DL, b₂, C₂, hb₂, hC₂, hDL⟩ := mixed_curl_factor r hr
  let b := min D.b (min b₁ b₂)
  have hb : 0 < b := lt_min D.b_pos (lt_min hb₁ hb₂)
  have hb₁' : b ≤ b₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₂' : b ≤ b₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hbD : b ≤ D.b := min_le_left _ _
  let K := 25 * (ell : ℝ)^2 * (C₂ * L) + C₂ * L
  let C := 1 + 2 * C₁ * L + 2 * D.N * K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN := D.N_pos
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨b, C, hb, hC, hbD, ?_⟩
  intro d d' t hgrid hside ht ha hH hW
  have hside' : d'.g.side = ell := hgrid ▸ hside
  have hL' : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
  have hc₁ : 0 ≤ 2 * C₁ * L := by positivity
  have hc₂ : 0 ≤ 2 * D.N * K := by positivity
  have hC₁b : 2 * C₁ * L ≤ C := by dsimp [C]; linarith
  have hC₂b : 2 * D.N * K ≤ C := by dsimp [C]; linarith
  have hHc : (d.Hcoef - d'.Hcoef).DistLe 0 r (2 * (L*t)) := by
    have he : (fun e f => edgeKer d.Hcoef e f - edgeKer d'.Hcoef e f) =
        d.H - d'.H := by rw [d.Hcoef_kernel, d'.Hcoef_kernel]; rfl
    rw [← he] at hH
    exact dist_sub_zero (coef_bound_of_kernel hH)
  have hHs : kerT (edgeKer (d.Hcoef - d'.Hcoef)) =
      edgeKer (d.Hcoef - d'.Hcoef) := by
    funext x y
    have h₁ := congrFun (congrFun (d.H_symm ha) x) y
    have h₂ := congrFun (congrFun (d'.H_symm ha) x) y
    change edgeKer d.Hcoef y x - edgeKer d'.Hcoef y x = _
    change edgeKer d.Hcoef y x - edgeKer d'.Hcoef y x =
      edgeKer d.Hcoef x y - edgeKer d'.Hcoef x y
    rw [d.Hcoef_kernel, d'.Hcoef_kernel, show d.H y x = d.H x y from h₁,
      show d'.H y x = d'.H x y from h₂]
  have hHz : edgeKer (d.Hcoef - d'.Hcoef) ⬝ gradKer unitStep = 0 := by
    change (edgeKer d.Hcoef - edgeKer d'.Hcoef) ⬝ gradKer unitStep = 0
    rw [d.Hcoef_kernel, d'.Hcoef_kernel,
      kernel_sub_mul (d.H_abs ha) (d'.H_abs ha) ObsTorus.grad_abs, d.H_zero ha, d'.H_zero ha,
      sub_self]
  obtain ⟨hAb, hAe⟩ := hDA _ _ hHc hHs hHz
  let V := convKer (DA (d.Hcoef - d'.Hcoef))
  let U := convKer (D.acoef d) - convKer (D.acoef d')
  have hVa : AbsBound V := AbsBound.of_weighted hb₁.le (fun _ _ => Real.sqrt_nonneg _)
    (scalar_kernel_bound hAb)
  have hUa : AbsBound U := abs_sub (D.a_abs d) (D.a_abs d')
  have heq : U = V := by
    apply double_factor_unique hUa hVa curl_abs
    have h₁ := D.factor_a d
    have h₂ := D.factor_a d'
    rw [kernel_sub_mul (D.a_abs d) (D.a_abs d') curl_abs,
      kernel_mul_sub curl_abs.transpose ((D.a_abs d).mul curl_abs).2
        ((D.a_abs d').mul curl_abs).2, ← h₁, ← h₂, ← hAe]
    change d.H - d'.H = edgeKer d.Hcoef - edgeKer d'.Hcoef
    rw [d.Hcoef_kernel, d'.Hcoef_kernel]
  have hAd : FormDistLe (D.acoef d) (D.acoef d') b (C*t) := by
    have he (z : Lattice) : D.acoef d z - D.acoef d' z = DA (d.Hcoef - d'.Hcoef) z := by
      have h := congrFun (congrFun heq 0) z
      simpa only [U, V, convKer, Pi.sub_apply, sub_zero] using h
    intro S
    simp_rw [he]
    have hh := form_dist_mono (N := C*t) hAb hb₁' (by
      rw [show C₁ * (2 * (L * t)) = (2*C₁*L)*t by ring]
      exact mul_le_mul_of_nonneg_right hC₁b ht) S
    simpa only [Pi.zero_apply, sub_zero] using hh
  let W := d.W - d'.W
  have hWa : AbsBound W := abs_sub (d.W_abs ha) (d'.W_abs ha)
  have hWz : W ⬝ gradKer unitStep = 0 := by
    change (d.W - d'.W) ⬝ gradKer unitStep = 0
    rw [kernel_sub_mul (d.W_abs ha) (d'.W_abs ha) ObsTorus.grad_abs,
      d.W_zero ha, d'.W_zero ha, sub_self]
  have hWcov (x : Lattice) (e : EdgeOf Lattice) (Z : Lattice) :
      W (x + d.g.mat *ᵥ Z) (e.1 + Z, e.2) = W x e := by
    change d.W (x + d.g.mat *ᵥ Z) (e.1 + Z, e.2) -
      d'.W (x + d.g.mat *ᵥ Z) (e.1 + Z, e.2) = d.W x e - d'.W x e
    rw [d.W_shift, hgrid, d'.W_shift]
  obtain ⟨hLf, hLb, _⟩ := hDL d.g d.grid.lawful W (L*t) (mul_nonneg hL ht)
    hWa hW.1 hWz hWcov
  let J (x y : Lattice) := DL (fun z i => W x (d.g.index x + z, i)) (y - d.g.index x)
  have hJa : AbsBound J := AbsBound.of_weighted hb₂.le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hLb
  have hJ : D.lift d - D.lift d' = J := by
    apply curl_factor_unique (fun x => ((abs_sub (D.lift_abs d) (D.lift_abs d')).row x).of_norm)
      (fun x => (hJa.row x).of_norm)
    rw [kernel_sub_mul (D.lift_abs d) (D.lift_abs d') curl_abs,
      D.factor_lift d, D.factor_lift d', hLf]
  have hJr : KernelLe (fun x Y => d.g.centreDist x Y / d.g.side) b
      (D.lift d - D.lift d') (K*t) (K*t) := by
    rw [hJ]
    apply ObsEnergy.kernel_mono (cost_weaken hLb (fun _ _ =>
      mul_le_mul_of_nonneg_right hb₂' (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht
    · rw [hside]
      calc
        _ = (25 * (ell : ℝ)^2 * (C₂ * L)) * t := by ring
        _ ≤ K*t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht
  let x := finePlace d.g
  let y := coarsePlace d.g
  have hbase (s : StepInput A p a B) (hg : s.g = d.g) :
      KernelLe (fun i j => ‖x i - y j‖) b (D.lift s) D.N D.N := by
    have hh := D.lift_bound s
    rw [hg, hside] at hh
    have hside2 : 1 ≤ (ell : ℝ)^2 := by nlinarith only [sq_nonneg ((ell : ℝ)-1), hL']
    have hh' := ObsEnergy.kernel_mono hh (div_le_self hN.le hside2) le_rfl
    apply cost_weaken hh'
    intro i j
    change b * ‖finePlace d.g i - coarsePlace d.g j‖ ≤ _
    rw [mixedPlace_dist d.grid.lawful, hside]
    exact mul_le_mul_of_nonneg_right hbD
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  have hjp : KernelPair x y b t (D.lift d) (D.lift d') D.N D.N K K :=
    ⟨hb.le, ht, hN.le, hN.le, hK, hK, hbase d rfl, hbase d' hgrid.symm,
      by
        have he : (fun i j => ‖x i - y j‖) =
            (fun i j => d.g.centreDist i j / d.g.side) :=
          funext fun i => funext fun j => mixedPlace_dist d.grid.lawful i j
        rw [he]
        exact hJr⟩
  have hh := (hjp.transpose.mul hjp).difference
  rw [D.factor_v d, D.factor_v d'] at hh
  have hh' : KernelLe (fun x y : Lattice => euclNorm (x - y)) b
      (fun x y => convKer (D.vcoef d) x y - convKer (D.vcoef d') x y)
      (C*t) (C*t) := by
    have he : K * D.N + D.N * K = 2 * D.N * K := by ring
    rw [he] at hh
    have hd : (fun i j => ‖y i - y j‖) = (fun i j => euclNorm (i-j)) :=
      funext fun i => funext fun j => coarsePlace_dist d.grid.lawful i j
    rw [hd] at hh
    exact ObsEnergy.kernel_mono hh (mul_le_mul_of_nonneg_right hC₂b ht)
        (mul_le_mul_of_nonneg_right hC₂b ht)
  exact ⟨hAd, form_dist_of_kernel hh'⟩

end DefectFamily
end SigmaModel.ObsIsometry
