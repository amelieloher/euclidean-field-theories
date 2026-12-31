module

public import SigmaModel.Proofs.Obs.Isometry.StepInput
public import SigmaModel.Proofs.Obs.Isometry.FineCurl
public import SigmaModel.Proofs.Obs.Isometry.CoefficientBounds

/-!
# Uniform defect and fine curl budgets (Isometry, L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

theorem kernel_sub_bound {X Y : Type} {K J : X → Y → ℝ} {d : X → Y → ℝ}
    {a r c s t : ℝ} (hK : KernelLe d a K r c) (hJ : KernelLe d a J s t) :
    KernelLe d a (K - J) (r + s) (c + t) := by
  have he : KernelLe d a (fun x y => -J x y) s t := by
    simpa only [Bg.KernelBound, norm_neg] using hJ
  exact ObsEnergy.kernel_add hK he

namespace StepInput

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : StepInput A p a B)

theorem map_bound_narrow {r : ℝ} (hr : r ≤ a) : EdgeMapBound d.g d.T r B := by
  intro ds hd i
  apply cost_weaken (d.map_bound ds hd i)
  intro x e
  exact mul_le_mul_of_nonneg_right hr (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))

theorem H_budget {r : ℝ} (hr : 0 < r) (hra : r ≤ a) (hrc : r ≤ p.c) (hB : 0 < B) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) r d.H
      (p.B ^ 2 * (p.B + 2 * B ^ 2 * p.B + 8 * Real.exp (2 * r)))
      (p.B ^ 2 * (p.B + 2 * B ^ 2 * p.B + 8 * Real.exp (2 * r))) := by
  let g := d.g
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast d.grid.lawful.side_pos
  have hL' : (1 : ℝ) ≤ g.side := by exact_mod_cast d.grid.lawful.side_pos
  have hpB := p.B_pos
  let x (e : EdgeOf Lattice) := finePlace g e.1
  let y (e : EdgeOf Lattice) := coarsePlace g e.1
  have hT₀ := edgeMap_full (d.map_bound_narrow hra) [] (by simp)
  have hT : KernelLe (fun e f : EdgeOf Lattice => ‖x e - y f‖) r d.T
      (B / g.side) (2 * (B * g.side)) := by
    have he : (fun e f : EdgeOf Lattice => d.T (e.1, e.2) f) = d.T := by
      funext e f; cases e; rfl
    have hd : (fun e f : EdgeOf Lattice => ‖x e - y f‖) =
        (fun e f => d.g.centreDist e.1 f.1 / d.g.side) :=
      funext fun e => funext fun f => mixedPlace_dist d.grid.lawful e.1 f.1
    rw [hd]
    simpa only [latticeDiff, List.length_nil, Nat.add_zero, pow_one, he] using hT₀
  have hTt : KernelLe (fun e f : EdgeOf Lattice => ‖y e - x f‖) r d.Tᵀₖ
      (2 * (B * g.side)) (B / g.side) := by
    have he (e f : EdgeOf Lattice) : ‖y e - x f‖ = ‖x f - y e‖ := norm_sub_rev _ _
    exact ⟨fun e => by simpa only [kerT, he] using hT.2 e,
      fun f => by simpa only [kerT, he] using hT.1 f⟩
  have hI : KernelLe (fun e f : EdgeOf Lattice => ‖x e - x f‖) r (edgeKer d.J) p.B p.B := by
    apply cost_weaken (kernel_bound (p.inverse _ d.form).1)
    intro e f
    change r * ‖finePlace g e.1 - finePlace g f.1‖ ≤ p.c * euclNorm (e.1 - f.1)
    rw [finePlace_dist d.grid.lawful]
    exact (mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hL') hr.le).trans
      (mul_le_mul_of_nonneg_right hrc (Real.sqrt_nonneg _))
  have hI' : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) r (edgeKer d.J') p.B p.B := by
    apply cost_weaken (kernel_bound (p.inverse _ d.form').1)
    intro e f
    change r * ‖coarsePlace g e.1 - coarsePlace g f.1‖ ≤ _
    rw [coarsePlace_dist d.grid.lawful]
    exact mul_le_mul_of_nonneg_right hrc (Real.sqrt_nonneg _)
  have hB' : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) r (edgeKer d.β') p.B p.B := by
    apply cost_weaken (kernel_bound (p.lift _ d.form').bound)
    intro e f
    change r * ‖coarsePlace g e.1 - coarsePlace g f.1‖ ≤ _
    rw [coarsePlace_dist d.grid.lawful]
    exact mul_le_mul_of_nonneg_right hrc (Real.sqrt_nonneg _)
  have hprod : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) r
      (d.Tᵀₖ ⬝ (edgeKer d.J ⬝ d.T)) (2 * B ^ 2 * p.B) (2 * B ^ 2 * p.B) := by
    have hh := position_mul y x y hr.le (by positivity : 0 ≤ 2 * (B * g.side))
      (by positivity : 0 ≤ B / (g.side : ℝ))
      (by positivity : 0 ≤ p.B * (B / (g.side : ℝ)))
      (by positivity : 0 ≤ p.B * (2 * (B * g.side))) hTt
      (position_mul x x y hr.le hpB.le hpB.le (by positivity) (by positivity) hI hT)
    convert hh using 1 <;> field_simp
  have hd : KernelLe (fun (e : EdgeOf Lattice) z => euclNorm (e.1 - z)) r (gradKer unitStep)
      (2 * Real.exp r) (4 * Real.exp r) := by
    have hh := ObsEnergy.grad_bound Periods.plane hr.le
    have he : (fun (e : EdgeOf Lattice) z => Periods.plane.dist e.1 z) =
        (fun e z => euclNorm (e.1 - z)) :=
      funext fun e => funext fun z => (plane_dist _ _).trans (euclNorm_sub_comm _ _)
    rw [he] at hh
    exact hh
  have hdt : KernelLe (fun z e => euclNorm (z - e.1)) r (gradKer unitStep)ᵀₖ
      (4 * Real.exp r) (2 * Real.exp r) := by
    exact ⟨fun z => by simpa only [kerT, euclNorm_sub_comm] using hd.2 z,
      fun e => by simpa only [kerT, euclNorm_sub_comm] using hd.1 e⟩
  have hdprod : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) r
      (gradKer unitStep ⬝ (gradKer unitStep)ᵀₖ) (8 * Real.exp (2 * r))
      (8 * Real.exp (2 * r)) := by
    have hd₁ : KernelLe (fun e z => ‖y e - coarsePlace g z‖) r (gradKer unitStep)
        (2 * Real.exp r) (4 * Real.exp r) := by
      have he : (fun e z => ‖y e - coarsePlace g z‖) =
          (fun e z => euclNorm (e.1 - z)) :=
        funext fun e => funext fun z => coarsePlace_dist d.grid.lawful e.1 z
      rw [he]
      exact hd
    have hd₂ : KernelLe (fun z e => ‖coarsePlace g z - y e‖) r (gradKer unitStep)ᵀₖ
        (4 * Real.exp r) (2 * Real.exp r) := by
      have he : (fun z e => ‖coarsePlace g z - y e‖) =
          (fun z e => euclNorm (z - e.1)) :=
        funext fun z => funext fun e => coarsePlace_dist d.grid.lawful z e.1
      rw [he]
      exact hdt
    have hh := position_mul y (coarsePlace g) y hr.le
      (by positivity) (by positivity) (by positivity) (by positivity) hd₁ hd₂
    convert hh using 1 <;> rw [two_mul, Real.exp_add] <;> ring
  let M := p.B + 2 * B ^ 2 * p.B + 8 * Real.exp (2 * r)
  have hU : KernelLe (fun e f : EdgeOf Lattice => ‖y e - y f‖) r d.U M M :=
    kernel_sub_bound (kernel_sub_bound hI' hprod) hdprod
  have hH := position_mul y y y hr.le hpB.le hpB.le
    (by positivity : 0 ≤ M * p.B) (by positivity : 0 ≤ M * p.B) hB'
    (position_mul y y y hr.le (by dsimp [M]; positivity) (by dsimp [M]; positivity)
      hpB.le hpB.le hU hB')
  have he : (fun e f => ‖y e - y f‖) = (fun e f => euclNorm (e.1 - f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist d.grid.lawful e.1 f.1
  rw [he] at hH
  simpa only [H, M, mul_comm, mul_left_comm, mul_assoc, pow_two] using hH

theorem W_row_budget {r : ℝ} (hr : 0 < r) (hra : r ≤ a) (hrc : r ≤ p.c) (hB : 0 < B) :
    ∀ x, Summable (fun f => Real.exp (r * (d.g.centreDist x f.1 / d.g.side)) * ‖d.W x f‖) ∧
      (∑' f, Real.exp (r * (d.g.centreDist x f.1 / d.g.side)) * ‖d.W x f‖) ≤
        2 * (p.B ^ 2 * B / (d.g.side : ℝ) ^ 2) := by
  let K := edgeKer d.J ⬝ (d.T ⬝ edgeKer d.β')
  have hK := (d.J_abs.mul ((d.absT (hr.le.trans hra)).mul d.β'_abs).2).2
  have hd₁ := composed_derivative_bound d.grid.lawful hr p.B_pos hB
    (dist_mono (p.inverse _ d.form).1 hrc le_rfl)
    (dist_mono (p.lift _ d.form').bound hrc le_rfl) (d.map_bound_narrow hra) 1
  have hd₀ := composed_derivative_bound d.grid.lawful hr p.B_pos hB
    (dist_mono (p.inverse _ d.form).1 hrc le_rfl)
    (dist_mono (p.lift _ d.form').bound hrc le_rfl) (d.map_bound_narrow hra) 0
  intro x
  let v (f : EdgeOf Lattice) := Real.exp (r * (d.g.centreDist x f.1 / d.g.side))
  have hpoint (f : EdgeOf Lattice) : v f * ‖d.W x f‖ ≤
      v f * ‖fineDiff 1 K (x, 0) f‖ + v f * ‖fineDiff 0 K (x, 1) f‖ := by
    change v f * ‖kerMul curlKer K x f‖ ≤ _
    rw [curl_left hK]
    have he : K (x, 0) f - K (x + unitStep 1, 0) f +
        (K (x + unitStep 0, 1) f - K (x, 1) f) =
      -fineDiff 1 K (x, 0) f + fineDiff 0 K (x, 1) f := by
      simp only [fineDiff]; ring
    rw [he, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
      (Real.exp_pos _).le
  have h₁ := hd₁.1 (x, 0)
  have h₀ := hd₀.1 (x, 1)
  have hs := (h₁.1.add h₀.1).of_nonneg_of_le (fun _ => by dsimp [v]; positivity) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint (h₁.1.add h₀.1)).trans ?_⟩
  rw [h₁.1.tsum_add h₀.1, two_mul]
  exact add_le_add h₁.2 h₀.2

end StepInput

end SigmaModel.ObsIsometry
