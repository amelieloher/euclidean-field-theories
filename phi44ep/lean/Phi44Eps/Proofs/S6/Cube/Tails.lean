module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Statements.S6.Cube
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S6.Monotone.Axes
import Phi44Eps.Proofs.S6.Monotone.Reflection
import Mathlib.Algebra.Order.Chebyshev

/-!
# Tails of the interaction and of the two-point function (paper, e.bubble.tails, line 1571)

* `HasTail J C`: the sum of `J` over any finite set of sites at the distance `≥ d` from the origin is at most `C d^{-3/2}`, for every integer `d ≥ 1`.
* `exists_hasTail`: this holds for `J_R` with an absolute constant. The sum of `|x|_∞^{-9/2}` over the shells is compared with a telescoping sum.
* `exists_twoPoint_tail`: `G_R(x) ≤ C_θ d^{-3/2}` at the distance `≥ d`, and `G_R ≤ C_θ`.
* `HasTail.sum_cube_le`: the bound of line 1626.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.CubeSet

/-! ### Powers -/

theorem rpow_neg_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b ^ (-(3 / 2) : ℝ) ≤ a ^ (-(3 / 2) : ℝ) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)

/-- `(d/2)^{-3/2} ≤ 4 d^{-3/2}`. -/
theorem half_rpow_le {a d : ℝ} (hd : 0 < d) (h : d / 2 ≤ a) : a ^ (-(3 / 2) : ℝ) ≤ 4 * d ^ (-(3 / 2) : ℝ) := by
  refine (rpow_neg_mono (half_pos hd) h).trans ?_
  rw [div_eq_mul_inv, Real.mul_rpow hd.le (by norm_num), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd.le _)
  rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 4 := by norm_num

/-- One step of the telescoping sum. -/
private theorem shell_step {t : ℝ} (ht : 1 ≤ t) : 26 * t ^ 2 * t ^ (-(9 / 2) : ℝ) ≤ 52 * (t ^ (-(3 / 2) : ℝ) - (t + 1) ^ (-(3 / 2) : ℝ)) := by
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have h1 : 0 < t + 1 := by linarith
  set a := t ^ (-(3 / 2) : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos h0 _
  have e1 : t ^ 2 * t ^ (-(9 / 2) : ℝ) = a * t⁻¹ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add h0, ← Real.rpow_add h0]
    norm_num
  have e2 : (t + 1) ^ (-(3 / 2) : ℝ) ≤ a * (t / (t + 1)) := by
    have h2 : (t + 1) ^ (-(3 / 2) : ℝ) = a * (t / (t + 1)) ^ (3 / 2 : ℝ) := by
      rw [ha, Real.div_rpow h0.le h1.le, Real.rpow_neg h0.le, Real.rpow_neg h1.le]
      have := (Real.rpow_pos_of_pos h0 (3 / 2 : ℝ)).ne'
      field_simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    calc (t / (t + 1)) ^ (3 / 2 : ℝ) ≤ (t / (t + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos h0 h1) ((div_le_one h1).2 (by linarith)) (by norm_num)
      _ = t / (t + 1) := Real.rpow_one _
  have e3 : t⁻¹ / 2 ≤ 1 - t / (t + 1) := by
    have e4 : 1 - t / (t + 1) = (t + 1)⁻¹ := by field_simp; ring
    have e5 : t⁻¹ / 2 = (2 * t)⁻¹ := by field_simp
    rw [e4, e5]
    exact inv_anti₀ h1 (by linarith)
  have e6 := mul_le_mul_of_nonneg_left e3 ha0.le
  rw [mul_assoc, e1]
  nlinarith

/-! ### Shells -/

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  simp [box, Fintype.mem_piFinset, abs_le]

private theorem abs_le_norm (x : Site) (i : Fin 3) : ((|x i| : ℤ) : ℝ) ≤ ‖x‖ := by
  have := norm_le_pi_norm x i
  rwa [Int.norm_eq_abs, ← Int.cast_abs] at this

private theorem sum_shells (m k : ℕ) : ∑ w ∈ box (m + k) \ box m, ‖w‖ ^ (-(9 / 2) : ℝ) ≤
    52 * (((m : ℝ) + 1) ^ (-(3 / 2) : ℝ) - ((m : ℝ) + k + 1) ^ (-(3 / 2) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set M := m + k with hM
    have hs1 : box m ⊆ box M := fun x hx => mem_box.2 fun i => (mem_box.1 hx i).trans (by omega)
    have hs2 : box M ⊆ box (M + 1) := fun x hx => mem_box.2 fun i => (mem_box.1 hx i).trans (by omega)
    have hd : box (M + 1) \ box m = (box (M + 1) \ box M) ∪ (box M \ box m) := (sdiff_union_sdiff_cancel hs2 hs1).symm
    have hdj : Disjoint (box (M + 1) \ box M) (box M \ box m) := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1
    have hcard : ((#(box (M + 1) \ box M) : ℕ) : ℝ) ≤ 26 * ((M : ℝ) + 1) ^ 2 := by
      rw [card_sdiff_of_subset hs2, Nat.cast_sub (card_le_card hs2), Pressure.card_box, Pressure.card_box]
      push_cast
      nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have hshell : ∑ w ∈ box (M + 1) \ box M, ‖w‖ ^ (-(9 / 2) : ℝ) ≤ 26 * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ (-(9 / 2) : ℝ) := by
      refine (sum_le_card_nsmul _ _ (((M : ℝ) + 1) ^ (-(9 / 2) : ℝ)) fun w hw => ?_).trans ?_
      · refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        obtain ⟨i, hi⟩ := not_forall.1 fun h => (mem_sdiff.1 hw).2 (mem_box.2 h)
        refine le_trans ?_ (abs_le_norm w i)
        exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hi)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
    have hstep := shell_step (t := (M : ℝ) + 1) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have hMc : (M : ℝ) = m + k := by rw [hM]; push_cast; ring
    rw [show m + (k + 1) = M + 1 from rfl, hd, sum_union hdj]
    rw [hMc] at hshell hstep
    have e : ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) = m + k + 1 + 1 := by push_cast; ring
    rw [e]
    linarith

/-- The sum of `|w|_∞^{-9/2}` at the distance at least `d` from the origin. -/
private theorem sum_norm_rpow_le {d : ℤ} (hd : 1 ≤ d) (F : Finset Site) (hF : ∀ w ∈ F, ∃ i, d ≤ |w i|) :
    ∑ w ∈ F, ‖w‖ ^ (-(9 / 2) : ℝ) ≤ 52 * (d : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨(d - 1).toNat, by omega⟩
  let k : ℕ := ∑ w ∈ F, ∑ i, (w i).natAbs
  have hsub : F ⊆ box (m + k) \ box m := fun w hw => by
    refine mem_sdiff.2 ⟨mem_box.2 fun i => ?_, fun h => ?_⟩
    · have h1 : (w i).natAbs ≤ ∑ i, (w i).natAbs := single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h2 : ∑ i, (w i).natAbs ≤ k := single_le_sum (f := fun w : Site => ∑ i, (w i).natAbs) (fun _ _ => Nat.zero_le _) hw
      rw [Int.abs_eq_natAbs]
      omega
    · obtain ⟨i, hi⟩ := hF w hw
      have := mem_box.1 h i
      omega
  have h0 (w : Site) : 0 ≤ ‖w‖ ^ (-(9 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg w) _
  refine (sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => h0 w).trans ((sum_shells m k).trans ?_)
  have hdc : (d : ℝ) = m + 1 := by rw [hm]; push_cast; ring
  rw [hdc]
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + k + 1) (-(3 / 2))
  linarith

/-! ### The interaction -/

/-- The sum of `J` over a finite set of sites at the distance at least `d` from the origin is at most `C d^{-3/2}`. -/
def HasTail (J : Site → ℝ) (C : ℝ) : Prop :=
  ∀ d : ℤ, 1 ≤ d → ∀ F : Finset Site, (∀ w ∈ F, ∃ i, d ≤ |w i|) → ∑ w ∈ F, J w ≤ C * (d : ℝ) ^ (-(3 / 2) : ℝ)

/-- The same for a sum over distinct sites `f a`. -/
theorem HasTail.sum_le {J : Site → ℝ} {C : ℝ} (h : HasTail J C) {ι : Type*} {F : Finset ι} {f : ι → Site} (hf : Set.InjOn f F) {d : ℤ} (hd : 1 ≤ d)
    (hF : ∀ a ∈ F, ∃ i, d ≤ |f a i|) : ∑ a ∈ F, J (f a) ≤ C * (d : ℝ) ^ (-(3 / 2) : ℝ) := by
  classical
  rw [← sum_image (f := J) hf]
  refine h d hd _ fun w hw => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
  exact hF a ha

/-- The sum of `J` over distinct sites that are not the origin. -/
theorem HasTail.sum_le_of_ne {J : Site → ℝ} {C : ℝ} (h : HasTail J C) {ι : Type*} {F : Finset ι} {f : ι → Site} (hf : Set.InjOn f F)
    (hF : ∀ a ∈ F, f a ≠ 0) : ∑ a ∈ F, J (f a) ≤ C := by
  have := h.sum_le hf le_rfl fun a ha => (Function.ne_iff.1 (hF a ha)).imp fun _ hk => Int.one_le_abs hk
  rwa [Int.cast_one, Real.one_rpow, mul_one] at this

/-- The second bound of (e.bubble.tails), with an absolute constant. -/
theorem exists_hasTail : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ lam R : ℝ, 0 < R → HasTail (interactionKernel ε lam (cutKernel ε R)) C := by
  obtain ⟨c, hc, C, h⟩ := kineticKernelBounds
  have hC : 0 < C := by
    obtain ⟨-, h1, h2, -⟩ := h 0 ⟨le_rfl, by norm_num⟩
    linarith
  refine ⟨C * 52, by positivity, fun ε hε lam R hR d hd F hF => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_norm_rpow_le hd F hF) hC.le)
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨i, hi⟩ := hF w hw
  have hw1 : 1 ≤ ‖w‖ := by
    refine le_trans ?_ (abs_le_norm w i)
    exact_mod_cast hd.trans hi
  have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw1; linarith
  have hsite : ‖w‖ ≤ siteNorm w := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := EuclideanSpace.norm_eq (siteToSpace w) ▸ Real.abs_le_sqrt (single_le_sum (f := fun k => ‖siteToSpace w k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    rw [abs_norm] at this
    exact this
  have h1 := ((h ε hε).1 w hw0).2.1
  have h2 := ((kernelRowSums ε hε).2.2.1 R hR).1 w
  rw [Interaction.interactionKernel_of_ne hw0]
  have h3 : siteNorm w ^ (-3 - alphaExp ε) ≤ ‖w‖ ^ (-(9 / 2) : ℝ) := by
    have hα : -3 - alphaExp ε ≤ -(9 / 2) := by unfold alphaExp; linarith [hε.1]
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) hsite (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hw1 hα)
  linarith [mul_le_mul_of_nonneg_left h3 hC.le]

/-! ### The two-point function -/

/-- `G_R ≥ 0`. -/
theorem twoPoint_cutLaw_nonneg {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hgb : IsFerroParam g (-lam)) {R : ℝ} (hR : 0 < R) (x : Site) :
    0 ≤ twoPoint (cutLaw ε g lam R 0) x :=
  Sources.pairMoment_freeState_nonneg hgb (TwoPointFold.isInteractionKernel_of_isCutoff hε lam (Or.inr ⟨R, hR, rfl⟩)) 0 x

theorem summable_twoPoint {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hgb : IsFerroParam g (-lam)) {R : ℝ} (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) : Summable fun x => twoPoint (cutLaw ε g lam R 0) x :=
  (ENNReal.summable_toReal hχ.ne).congr fun x => ENNReal.toReal_ofReal (twoPoint_cutLaw_nonneg hε hgb hR x)

/-- `G_R(0)² ≤ 1/θ`, `G_R ≤ G_R(0)` and the first bound of (e.bubble.tails). The constant depends only on `θ`. -/
theorem exists_twoPoint_tail (θ : ℝ) (hθ : 0 < θ) : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, 0 < R →
    cutSusceptibility ε g lam R < ⊤ → bubbleSum ε g lam R ≤ 1 / θ →
      (∀ x, twoPoint (cutLaw ε g lam R 0) x ≤ C) ∧
      ∀ (d : ℤ) (x : Site), 1 ≤ d → (∃ i, d ≤ |x i|) → twoPoint (cutLaw ε g lam R 0) x ≤ C * (d : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨K, hK⟩ := twoPointMonotone
  refine ⟨√(1 / θ) + |K| * √(27 / θ), by positivity, fun ε hε g lam hgb R hR hχ hB => ?_⟩
  obtain ⟨-, h1, -, h3⟩ := hK ε hε.1 hε.2 g hgb.1 lam (fun h => neg_pos.1 (hgb.2 h)) (cutKernel ε R) (Or.inr ⟨R, hR, rfl⟩)
  set G := twoPoint (cutLaw ε g lam R 0) with hG
  have h0 (x : Site) : 0 ≤ G x := twoPoint_cutLaw_nonneg hε hgb hR x
  have hle (x : Site) : G x ≤ G 0 := h1 0 x fun i => by simp
  have hs2 : Summable fun x => G x ^ 2 :=
    Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => by rw [sq]; exact mul_le_mul_of_nonneg_right (hle x) (h0 x))
      ((summable_twoPoint hε hgb hR hχ).mul_left (G 0))
  have hsum (F : Finset Site) : ∑ x ∈ F, G x ^ 2 ≤ 1 / θ := (hs2.sum_le_tsum F fun x _ => sq_nonneg _).trans hB
  have hθ0 : 0 ≤ |K| * √(27 / θ) := by positivity
  refine ⟨fun x => (hle x).trans ?_, fun d x hd hx => ?_⟩
  · have := Real.le_sqrt_of_sq_le ((sum_singleton (fun x => G x ^ 2) 0).symm.trans_le (hsum {0}))
    linarith
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, d = l := ⟨d.toNat, by omega⟩
  have hl : 1 ≤ l := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨i, hi⟩ := hx
  have h4 := h3 l x hl (le_trans (by exact_mod_cast hi) (abs_le_norm x i))
  have hq : 0 < (l : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hq2 : ((l : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (l : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_natCast]
    norm_num
  have h5 : ∑ y ∈ box l, G y ≤ √(27 / θ) * (l : ℝ) ^ (3 / 2 : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), hq2]
    refine (sq_sum_le_card_mul_sum_sq (s := box l) (f := G)).trans ?_
    rw [Pressure.card_box]
    calc (((2 * l + 1) ^ 3 : ℕ) : ℝ) * ∑ y ∈ box l, G y ^ 2 ≤ (27 * (l : ℝ) ^ 3) * (1 / θ) := by
          refine mul_le_mul ?_ (hsum _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          have : (1 : ℝ) ≤ l := by exact_mod_cast hl
          push_cast
          calc (2 * (l : ℝ) + 1) ^ 3 ≤ (3 * (l : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
            _ = _ := by ring
      _ = _ := by ring
  have h6 : K / (l : ℝ) ^ 3 * ∑ y ∈ box l, G y ≤ |K| / (l : ℝ) ^ 3 * (√(27 / θ) * (l : ℝ) ^ (3 / 2 : ℝ)) :=
    mul_le_mul (div_le_div_of_nonneg_right (le_abs_self K) (by positivity)) h5 (sum_nonneg fun y _ => h0 y) (by positivity)
  refine h4.trans (h6.trans ?_)
  have h7 : |K| / (l : ℝ) ^ 3 * (√(27 / θ) * (l : ℝ) ^ (3 / 2 : ℝ)) = |K| * √(27 / θ) * (l : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← hq2, Real.rpow_neg hl0.le]
    field_simp
  rw [h7]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 / θ)]) (Real.rpow_nonneg (by positivity) _)

/-! ### Distances to the faces -/

theorem abs_unit_mul (s : ℤˣ) (a : ℤ) : |(s : ℤ) * a| = |a| := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

theorem one_le_faceDist {n : ℕ} {x : Site} (hx : x ∈ cube n) (i : CubeFace) : 1 ≤ faceDist n i x := by
  have h1 := mem_cube.1 hx i.1
  have h2 := (abs_lt.1 ((abs_unit_mul i.2 (x i.1)).trans_lt h1)).2
  simp only [faceDist]
  omega

/-- The difference of two distances is a difference of coordinates. -/
theorem faceDist_sub_le (n : ℕ) (i : CubeFace) (x y : Site) : faceDist n i x - faceDist n i y ≤ |(x - y) i.1| := by
  rw [← abs_unit_mul i.2]
  refine le_trans (le_of_eq ?_) (neg_le_abs _)
  simp only [faceDist, Pi.sub_apply]
  ring

/-- `δ_i(ϑ_i y) = -δ_i(y)`. -/
theorem faceDist_reflect (n : ℕ) (i : CubeFace) (y : Site) : faceDist n i ((facePlane n i).reflect y) = -faceDist n i y := by
  have h : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  simp only [facePlane, LatticePlane.reflect, faceDist, ite_true]
  linear_combination (-2 * (n : ℤ)) * h

/-- `∑_{y ∈ 𝒬_n ∖ {x}} J(x,y) δ_i(y)^{-3/2} ≤ C δ_i(x)^{-3/2}` (line 1626). -/
theorem HasTail.sum_cube_le {J : Site → ℝ} {C : ℝ} (h : HasTail J C) (hC : 0 ≤ C) (hJ : ∀ w, w ≠ 0 → 0 ≤ J w) {n : ℕ} {x : Site} (hx : x ∈ cube n) (i : CubeFace) :
    ∑ y ∈ cube n \ {x}, J (x - y) * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) ≤ 8 * C * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ) := by
  classical
  have hinj : Function.Injective fun y : Site => x - y := fun y y' e => sub_right_injective e
  have hdx := one_le_faceDist hx i
  have hdx0 : (0 : ℝ) < faceDist n i x := by exact_mod_cast hdx
  have hne {y : Site} (hy : y ∈ cube n \ {x}) : x - y ≠ 0 := fun e => (mem_sdiff.1 hy).2 (mem_singleton.2 (sub_eq_zero.1 e).symm)
  rw [← sum_filter_add_sum_filter_not _ fun y => faceDist n i x ≤ 2 * faceDist n i y]
  have h1 : ∑ y ∈ (cube n \ {x}).filter (fun y => faceDist n i x ≤ 2 * faceDist n i y), J (x - y) * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) ≤
      C * (4 * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) := by
    calc _ ≤ ∑ y ∈ (cube n \ {x}).filter (fun y => faceDist n i x ≤ 2 * faceDist n i y), J (x - y) * (4 * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) := by
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (half_rpow_le hdx0 ?_) (hJ _ (hne (mem_filter.1 hy).1))
          have : (faceDist n i x : ℝ) ≤ 2 * faceDist n i y := by exact_mod_cast (mem_filter.1 hy).2
          linarith
      _ ≤ _ := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact h.sum_le_of_ne hinj.injOn fun y hy => hne (mem_filter.1 hy).1
  have h2 : ∑ y ∈ (cube n \ {x}).filter (fun y => ¬faceDist n i x ≤ 2 * faceDist n i y), J (x - y) * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) ≤
      C * (4 * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)) := by
    calc _ ≤ ∑ y ∈ (cube n \ {x}).filter (fun y => ¬faceDist n i x ≤ 2 * faceDist n i y), J (x - y) := by
          refine sum_le_sum fun y hy => mul_le_of_le_one_right (hJ _ (hne (mem_filter.1 hy).1)) ?_
          have : (1 : ℝ) ≤ faceDist n i y := by exact_mod_cast one_le_faceDist (mem_sdiff.1 (mem_filter.1 hy).1).1 i
          exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
      _ ≤ C * (((faceDist n i x + 1) / 2 : ℤ) : ℝ) ^ (-(3 / 2) : ℝ) := by
          refine h.sum_le hinj.injOn (by omega) fun y hy => ⟨i.1, ?_⟩
          have h3 := faceDist_sub_le n i x y
          have h4 := (mem_filter.1 hy).2
          omega
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (half_rpow_le hdx0 ?_) hC
          have : faceDist n i x ≤ 2 * ((faceDist n i x + 1) / 2) := by omega
          have : (faceDist n i x : ℝ) ≤ 2 * (((faceDist n i x + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast this
          linarith
  linarith

end Phi44Eps.Proofs.CubeSet
