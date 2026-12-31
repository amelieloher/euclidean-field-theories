module

public import SigmaModel.Proofs.Obs.Window.Finite
public import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas

/-!
# Resolvent decay on principal restrictions
For `WindowBounds`, paper L1179–L1187.
-/

public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel.ObsWindow

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem restrict_row {d A : V → V → ℝ} {a B C : ℝ}
    (h : Bg.KernelBound d a A B C) (S : Finset V) (x : V) :
    ∑ y ∈ S, Real.exp (a * d x y) * |A x y| ≤ B := by
  simpa only [Real.norm_eq_abs] using
    ((h.1 x).1.sum_le_tsum S (fun y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans
      (h.1 x).2

omit [DecidableEq V] in
theorem exponential_ball_budget (K a : ℝ) (hK : 0 < K) (ha : 0 < a) :
    ∃ H : ℝ, 0 < H ∧ ∀ (V : Type) (d : V → V → ℝ), IsSiteDist d K →
      ∀ (S : Finset V) (x : V), ∑ y ∈ S, Real.exp (-a * d y x) ≤ H := by
  classical
  let q := Real.exp (-a)
  let b := fun n : ℕ => K * ((n : ℝ) + 2) ^ 2 * q ^ n
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le, Real.exp_lt_one_iff]
    linarith
  have hs : Summable b := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hq₁
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq₁).mul_left (4 : ℝ)
    have h0 := (summable_geometric_of_norm_lt_one hq₁).mul_left (4 : ℝ)
    convert (((h2.add h1).add h0).mul_left K) using 1
    ext n
    dsimp [b]
    ring
  have hn : 0 ≤ ∑' n, b n := tsum_nonneg fun _ => by positivity
  refine ⟨1 + ∑' n, b n, by linarith, ?_⟩
  intro W d hd S x
  let g (y : W) := ⌊d y x⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S.image g)
    (fun y hy => Finset.mem_image_of_mem g hy)]
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    ((hs.sum_le_tsum (S.image g) (fun n _ => by positivity)).trans (by linarith))
  have hterm (y : W) (hy : y ∈ S.filter fun z => g z = n) : d y x ≤ (n : ℝ) + 1 := by
    have he := (Finset.mem_filter.mp hy).2
    have ht := Nat.lt_floor_add_one (d y x)
    exact he ▸ ht.le
  have hcard := hd.growth x ((n : ℝ) + 1) (S.filter fun y => g y = n)
    (by positivity) hterm
  calc
    _ ≤ ∑ y ∈ S.filter (fun y => g y = n), q ^ n := by
      apply Finset.sum_le_sum
      intro y hy
      have hn := Nat.floor_le (hd.nonneg y x)
      change (g y : ℝ) ≤ _ at hn
      rw [(Finset.mem_filter.mp hy).2] at hn
      change _ ≤ Real.exp (-a) ^ n
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ b n := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      convert hcard using 1
      ring

private theorem complex_coercive {A d : V → V → ℝ} {cs Cs a₀ r : ℝ}
    (hA : IsWindowPrecision A d cs Cs a₀ r) (S : Finset V) :
    Bg.IsKernelCoercive (Matrix.of fun x y : S => (A x y : ℂ)) cs := by
  intro z
  have hre := precision_coercive hA S 0 (fun x => (z x).re)
  have him := precision_coercive hA S 0 (fun x => (z x).im)
  simp only [precision, zero_smul, add_zero, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Finset.mul_sum] at hre him
  simp only [Complex.sq_norm, Complex.normSq_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Matrix.of_apply, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  rw [← Finset.mul_sum] at hre him
  simp only [← pow_two]
  rw [mul_add]
  exact add_le_add hre him

omit [DecidableEq V] in
private theorem second_moment {A d : V → V → ℝ} {cs Cs a₀ K r : ℝ}
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hd : IsSiteDist d K) (ha₀ : 0 < a₀)
    (S : Finset V) (x : S) :
    ∑ y : S, d x y ^ 2 * Real.exp ((a₀ / 2) * d x y) * |A x y| ≤
      (2 / (a₀ / 2) ^ 2) * Cs := by
  let a := a₀ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  rw [sum_sites S (fun y => d x y ^ 2 * Real.exp (a * d x y) * |A x y|)]
  calc
    _ ≤ ∑ y ∈ S, (2 / a ^ 2) * (Real.exp (a₀ * d x y) * |A x y|) := by
      apply Finset.sum_le_sum
      intro y _
      have hh := Real.pow_div_factorial_le_exp (a * d x y)
        (mul_nonneg ha.le (hd.nonneg x y)) 2
      have h₂ : d x y ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * d x y) := by
        norm_num [Nat.factorial] at hh
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
        convert (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hh using 1 <;> ring
      rw [show a₀ * d x y = a * d x y + a * d x y by dsimp [a]; ring, Real.exp_add]
      calc
        _ ≤ ((2 / a ^ 2) * Real.exp (a * d x y)) * Real.exp (a * d x y) * |A x y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (restrict_row hA.bound S x) (by positivity)

omit [DecidableEq V] in
private theorem complete_complex_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : IsUnit B) :
    (Complex.ofRealHom.mapMatrix B)⁻¹ = Complex.ofRealHom.mapMatrix B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), map_one]

omit [DecidableEq V] in
theorem principal_decay (cs Cs a₀ : ℝ) (hcs : 0 < cs) (hCs : 0 < Cs) (ha₀ : 0 < a₀) :
    ∃ b M : ℝ, 0 < b ∧ b ≤ a₀ ∧ 0 < M ∧
      ∀ (V : Type) [DecidableEq V] (A d : V → V → ℝ) (r K : ℝ),
        IsWindowPrecision A d cs Cs a₀ r → IsSiteDist d K →
        ∀ S : Finset V, ∀ v : ℝ, 0 ≤ v → ∀ x y : S,
          |(precision A S v)⁻¹ x y| ≤ M / (1 + v) * Real.exp (-b * d x y) := by
  let a := a₀ / 2
  let N := (2 / a ^ 2) * Cs
  let b := min a (Real.sqrt (cs / (2 * (N + 1))))
  let M := 2 / min cs 1
  obtain ⟨hb, hCT⟩ := Bg.SymmetricCombesThomas.proof a cs N (by dsimp [a]; positivity)
    hcs (by dsimp [N]; positivity)
  refine ⟨b, M, hb, (min_le_left _ _).trans (by dsimp [a]; linarith), by positivity, ?_⟩
  intro V _ A d r K hA hd S v hv x y
  let : PseudoMetricSpace S :=
    { dist := fun x y => d x y
      dist_self := fun x => hd.self x
      dist_comm := fun x y => hd.symm x y
      dist_triangle := fun x y z => hd.triangle x y z }
  let Z : Matrix S S ℂ := Matrix.of fun x y : S => (A x y : ℂ)
  have hZ : Z.IsHermitian := by
    ext i j
    simp [Z, Matrix.conjTranspose_apply, hA.symm j i]
  have hm (x : S) : ∑ y : S, dist x y ^ 2 * Real.exp (a * dist x y) * ‖Z x y‖ ≤ N := by
    change ∑ y : S, d x y ^ 2 * Real.exp (a * d x y) * ‖Z x y‖ ≤ N
    simpa only [Z, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs] using
      second_moment hA hd ha₀ S x
  obtain ⟨_, hentry⟩ := hCT S Z hZ (complex_coercive hA S) hm v hv
  have hshift : Z + (v : ℂ) • (1 : Matrix S S ℂ) =
      Complex.ofRealHom.mapMatrix (precision A S v) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Z, RingHom.mapMatrix_apply, precision_apply, Matrix.smul_apply]
    · have hval : (i : V) ≠ j := fun he => hij (Subtype.ext he)
      simp [Z, RingHom.mapMatrix_apply, precision_apply, Matrix.smul_apply, hij, hval]
  have he := hentry x y
  rw [hshift, complete_complex_shift _ (precision_posDef hA hcs S v hv).isUnit] at he
  change ‖((precision A S v)⁻¹ x y : ℂ)‖ ≤
    2 * (cs + v)⁻¹ * Real.exp (-b * d x y) at he
  rw [Complex.norm_real, Real.norm_eq_abs] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hmin : 0 < min cs 1 := lt_min hcs zero_lt_one
  have hv' : 0 < 1 + v := by linarith
  have hden : min cs 1 * (1 + v) ≤ cs + v := by
    nlinarith [min_le_left cs 1, mul_le_mul_of_nonneg_right (min_le_right cs 1) hv]
  change 2 * (cs + v)⁻¹ ≤ (2 / min cs 1) / (1 + v)
  rw [div_div, div_eq_mul_inv]
  gcongr

end SigmaModel.ObsWindow
