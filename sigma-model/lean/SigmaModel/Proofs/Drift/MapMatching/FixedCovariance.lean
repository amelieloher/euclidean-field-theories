module

public import SigmaModel.Proofs.Drift.Schur.Covariance
import SigmaModel.Proofs.Drift.FiniteSide.Grid

/-!
# Fixed-side covariance, L2334–L2339

Coercivity for an elliptic convolution on each ordinary grid. The proof is
adapted from sigma-model, SigmaModel/Proofs/Drift/Schur/Covariance.lean.

-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapMatching

open DriftSchur FreeStep

theorem ordinary_coercivity_of_elliptic {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : (ordinaryGrid φ (L + 1)).IsRegular A) (hA : 0 ≤ A 0) {b h : ℝ}
    (hb : 0 < b) (hh : 0 < h)
    (hw : Summable (fun x => Real.exp (h * latticeSize x) * |κ x|))
    (he : ∀ x, κ (-x) = κ x)
    (hell : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → b * latticeSymbol p ≤ formSymbol κ p)
    (s : Finset Lattice) :
    Bg.IsKernelCoercive (Matrix.of fun x y : s => ((ordinaryGrid φ (L + 1)).precision κ x y : ℂ))
      ((min b 1 / (4 * A 0 + 2)) / (L + 1 : ℝ) ^ 2) := by
  classical
  intro v
  let g := ordinaryGrid φ (L + 1)
  let u (x : Lattice) := if h : x ∈ s then v ⟨x, h⟩ else 0
  have hu (x : Lattice) (hx : x ∉ s) : u x = 0 := by simp [u, hx]
  have hs : Summable (fun x => ‖u x‖ ^ 2) :=
    summable_of_ne_finset_zero (s := s) fun x hx => by simp [hu x hx]
  have hd (i : Fin 2) : Summable (fun x => ‖u (x + unitStep i) - u x‖ ^ 2) := by
    let T := s ∪ s.map (Equiv.subRight (unitStep i)).toEmbedding
    apply summable_of_ne_finset_zero (s := T)
    intro x hx
    have hx₀ : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
    have hxi : x + unitStep i ∉ s := by
      intro h
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩)
    simp [hu x hx₀, hu _ hxi]
  have hd' : Summable (fun x => ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2) :=
    summable_sum (fun i _ => hd i)
  obtain ⟨hm, hG⟩ := ordinaryGramEnergy hg.lawful s v
  have hP := ordinaryGridPoincare hg hA u hs hd' hm
  have hS : (∑' x, ‖u x‖ ^ 2) = ∑ x : s, ‖v x‖ ^ 2 := by
    rw [tsum_eq_sum (s := s) (fun x hx => by simp [hu x hx]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by simp [u, x.property]
  let E := ∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2
  let Q := ∑' Y, ‖ordinaryMean φ hg.lawful u Y‖ ^ 2
  have hE : 0 ≤ E := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => sq_nonneg _
  have hL : (0 : ℝ) < L + 1 := by positivity
  let η := min b 1 / (4 * A 0 + 2)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hM : (∑ x : s, ‖v x‖ ^ 2) ≤ ((4 * A 0 + 2) * (L + 1 : ℝ) ^ 2) * (E + Q) := by
    calc
      _ = ∑' x, ‖u x‖ ^ 2 := hS.symm
      _ ≤ 4 * A 0 * (L + 1 : ℝ) ^ 2 * E + 2 * (L + 1 : ℝ) ^ 2 * Q := hP
      _ ≤ _ := by
        have h1 := mul_nonneg hE (sq_nonneg (L + 1 : ℝ))
        have h2 := mul_nonneg hQ (sq_nonneg (L + 1 : ℝ))
        nlinarith [mul_nonneg hA h2]
  have hcontrol : (η / (L + 1 : ℝ) ^ 2) * (∑ x : s, ‖v x‖ ^ 2) ≤ b * E + Q := by
    calc
      _ ≤ (η / (L + 1 : ℝ) ^ 2) * (((4 * A 0 + 2) * (L + 1 : ℝ) ^ 2) * (E + Q)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = min b 1 * E + min b 1 * Q := by
        have hn : (4 * A 0 + 2) ≠ 0 := by positivity
        dsimp [η]
        field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hE)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right b 1) hQ)
  have hlap := convolution_compare hh hw
    (laplace_scaled_summable b (fun z => Real.exp (h * latticeSize z))) he
    (laplace_scaled_even b) (fun p hp => (laplace_scaled_symbol b p).trans_le (hell p hp)) s v
  rw [laplace_scaledEnergy] at hlap
  have hmatrix :
      (∑ x : s, star (v x) *
        ((Matrix.of fun x y : s => (g.precision κ x y : ℂ)) *ᵥ v) x).re =
        (∑ x : s, ∑ y : s, star (v x) * (κ (y.val - x.val) : ℂ) * v y).re + Q := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.of_apply, StepGrid.precision,
      convKer, Complex.ofReal_add, add_mul, mul_add, Finset.sum_add_distrib, Complex.add_re]
    have hG' : (∑ x : s, ∑ y : s, (star (v x) *
        (((if g.index x.val = g.index y.val then g.avg (g.index x.val) x *
          g.avg (g.index x.val) y else 0 : ℝ) : ℂ) * v y)).re) = Q := by
      simpa only [Complex.re_sum, mul_assoc] using hG
    simp only [Complex.re_sum, mul_assoc]
    rw [hG']
  change (η / (L + 1 : ℝ) ^ 2) * _ ≤
    (∑ x : s, star (v x) * ((Matrix.of fun x y : s => (g.precision κ x y : ℂ)) *ᵥ v) x).re
  rw [hmatrix]
  exact hcontrol.trans (add_le_add hlap le_rfl)

private theorem precision_even {g : StepGrid} {κ : Lattice → ℝ} (he : ∀ x, κ (-x) = κ x)
    (x y : Lattice) : g.precision κ x y = g.precision κ y x := by
  unfold StepGrid.precision convKer
  rw [show x - y = -(y - x) by abel, he]
  congr 1
  by_cases h : g.index x = g.index y
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]


private theorem precision_moment_small_rate {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    {κ : Lattice → ℝ} (hg : (ordinaryGrid φ L).IsRegular A) (hA : 0 ≤ A 0)
    {a r B : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (haL : a ≤ (L : ℝ)⁻¹)
    (hκ : Summable (fun z => |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))))
    (hB : (∑' z, |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))) ≤ B)
    (x : Lattice) (s : Finset Lattice) :
    ∑ y ∈ s, euclNorm (x - y) ^ 2 * Real.exp (a * euclNorm (x - y)) *
        |(ordinaryGrid φ L).precision κ x y| ≤ B + 4 * A 0 * Real.exp 2 := by
  let g := ordinaryGrid φ L
  let w (y : Lattice) := euclNorm (x - y) ^ 2 * Real.exp (a * euclNorm (x - y))
  let f (z : Lattice) := |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))
  have hk (y : Lattice) : w y * |κ (y - x)| ≤ f (y - x) := by
    have he : euclNorm (x - y) = euclNorm (y - x) := by
      simp only [euclNorm, Pi.sub_apply, Int.cast_sub]
      congr 1
      ring
    have hd := he.trans_le (euclNorm_le_latticeSize (y - x))
    rw [mul_comm (w y)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold w
    refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    exact (mul_le_mul_of_nonneg_left hd ha).trans
      (mul_le_mul_of_nonneg_right har ((Real.sqrt_nonneg _).trans hd))
  have hsum := (Equiv.subRight x).summable_iff.mpr hκ
  have hk' : ∑ y ∈ s, w y * |κ (y - x)| ≤ B := by
    refine (Finset.sum_le_sum fun y _ => hk y).trans ?_
    refine (hsum.sum_le_tsum s (fun _ _ => by dsimp [f]; positivity)).trans ?_
    exact ((Equiv.subRight x).tsum_eq f).le.trans hB
  have hq := ordinaryPrecisionMoment (κ := 0) hg hA (r := (L : ℝ)⁻¹) le_rfl
    (by simp) (M := 0) (by simp) x s
  have hq' : ∑ y ∈ s, w y * |g.precision 0 x y| ≤ 4 * A 0 * Real.exp 2 := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans (by simpa only [zero_add] using hq)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right haL (Real.sqrt_nonneg _))) (sq_nonneg _)
  calc
    _ ≤ ∑ y ∈ s, (w y * |κ (y - x)| + w y * |g.precision 0 x y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [g, StepGrid.precision, convKer] using
        abs_add_le (κ (y - x)) (g.precision 0 x y)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hk' hq'

private theorem fixed_coercivity {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    {κ : Lattice → ℝ} (hg : (ordinaryGrid φ L).IsRegular A) (hA : 0 ≤ A 0)
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hw : Summable (fun x => Real.exp (h * latticeSize x) * |κ x|))
    (he : ∀ x, κ (-x) = κ x)
    (hell : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → b * latticeSymbol p ≤ formSymbol κ p)
    (s : Finset Lattice) :
    Bg.IsKernelCoercive (Matrix.of fun x y : s => ((ordinaryGrid φ L).precision κ x y : ℂ))
      ((min b 1 / (4 * A 0 + 2)) / (L : ℝ)^2) := by
  cases L with
  | zero => have := hg.lawful.side_pos; simp [ordinaryGrid] at this
  | succ L =>
    simpa only [Nat.cast_succ] using ordinary_coercivity_of_elliptic hg hA hb hh hw he hell s

private theorem fixed_covariance_of_elliptic {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hA : 0 ≤ A 0)
    {h b D : ℝ} (hh : 0 < h) (hb : 0 < b) (hD : 0 ≤ D) :
    ∃ cs B : ℝ, 0 < cs ∧ 0 < B ∧ cs < h * L / 6 ∧
      ∀ κ : Lattice → ℝ,
        Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
        (∀ x, κ (-x) = κ x) →
        (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → b * latticeSymbol p ≤ formSymbol κ p) →
        Summable (fun x => |κ x| * (latticeSize x ^ 2 * Real.exp (h / 4 * latticeSize x))) →
        (∑' x, |κ x| * (latticeSize x ^ 2 * Real.exp (h / 4 * latticeSize x))) ≤ D →
        ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
          ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-(cs / L) * euclNorm (y - x)) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  let a := min (h / 4) (L : ℝ)⁻¹
  have ha : 0 < a := lt_min (by positivity) (inv_pos.mpr hL)
  let γ := (min (b) 1 / (4 * A 0 + 2)) / (L : ℝ)^2
  have hγ : 0 < γ := by
    dsimp [γ]
    exact div_pos (div_pos (lt_min (hb) zero_lt_one) (by positivity))
      (by positivity)
  let M := D + 4 * A 0 * Real.exp 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let r := min a (Real.sqrt (γ / (2 * (M + 1))))
  have hr : 0 < r := lt_min ha (Real.sqrt_pos_of_pos (by positivity))
  let cs := min (r * L) (h * L / 12)
  have hcs : 0 < cs := lt_min (by positivity) (by positivity)
  let B := 2 * γ⁻¹ / (L : ℝ)^2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨cs, B, hcs, hB, (min_le_right _ _).trans_lt (by nlinarith [mul_pos hh hL]), ?_⟩
  intro κ hκ he hEll hm hbound
  have hplain : Summable (fun x => |κ x|) := hκ.of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
  have hw : Summable (fun x => Real.exp (h * latticeSize x) * |κ x|) := by
    simpa only [mul_comm] using hκ
  have hco := fixed_coercivity hg hA hb hh hw he hEll
  obtain ⟨C, hC, hCb⟩ := covarianceOfCoercivity ha hγ hM
    (ordinaryPrecisionSummable hg hplain) (precision_even he) hco
    (precision_moment_small_rate hg hA ha.le (min_le_left _ _) (min_le_right _ _) hm hbound)
  refine ⟨C, hC, fun x y => (hCb x y).trans ?_⟩
  have hrate : cs / L ≤ r := (div_le_iff₀ hL).mpr (min_le_left _ _)
  have heq : euclNorm (x - y) = euclNorm (y - x) := by
    simp only [euclNorm, Pi.sub_apply, Int.cast_sub]
    congr 1
    ring
  rw [heq, show B * (L : ℝ)^2 = 2 * γ⁻¹ by dsimp [B]; field_simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Real.sqrt_nonneg _))) (by positivity)


/-- At fixed side, the scalar neighbourhood has exponential inverse bounds
with a rate allowed to depend on that side and on the input strip. -/
theorem fixed_scalar_parameters {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (F : FormClass)
    {h : ℝ} (hh : 0 < h) (hhF : h ≤ F.rate) :
    ∃ ε cs B : ℝ, 0 < ε ∧ 0 < cs ∧ 0 < B ∧ cs < h * L / 6 ∧
      ∀ κ, IsDriftScalar F h ε κ →
        (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
        ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
          ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-(cs / L) * euclNorm (y - x)) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have hA : 0 ≤ A 0 := by
    have hw : 0 ≤ (ordinaryGrid φ L).weight 0 := by
      unfold StepGrid.weight StepGrid.rawWeight
      apply div_nonneg _ hg.mass_pos.le
      split_ifs
      · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
      · exact le_rfl
    have h := (le_div_iff₀ (show 0 < ((ordinaryGrid φ L).side : ℝ)^2 from
      sq_pos_of_pos hL)).mp (hw.trans (hg.weight_le 0))
    simpa only [zero_mul] using h
  obtain ⟨ε₁, hε₁, hell⟩ := inputElliptic F hh
  obtain ⟨D, hD, hMom⟩ := inputMomentBound F 2
  obtain ⟨ε₂, hε₂, hMoment⟩ := hMom h hh hhF
  obtain ⟨cs, B, hcs, hB, hcsL, hcov⟩ := fixed_covariance_of_elliptic hg hA hh
    (half_pos F.lower_pos) hD.le
  refine ⟨min ε₁ ε₂, cs, B, lt_min hε₁ hε₂, hcs, hB, hcsL, ?_⟩
  intro κ hκ
  have hradius (ε : ℝ) (hle : min ε₁ ε₂ ≤ ε) : IsDriftScalar F h ε κ := by
    obtain ⟨hs, hz, ht, κ₀, h₀, hsum, hclose⟩ := hκ
    exact ⟨hs, hz, ht, κ₀, h₀, hsum, hclose.trans (ENNReal.ofReal_le_ofReal hle)⟩
  have hκ₁ := hradius ε₁ (min_le_left _ _)
  have hκ₂ := hradius ε₂ (min_le_right _ _)
  have hEll p hp := (hell κ hκ₁ p hp).1
  refine ⟨fun p hp => (mul_nonneg (half_pos F.lower_pos).le
    (Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)])).trans (hEll p hp), ?_⟩
  obtain ⟨hm, hb⟩ := hMoment κ hκ₂
  exact hcov κ hκ.1 (even_of_turn fun x => (hκ.2.2.1 x).1) hEll hm hb

end SigmaModel.DriftMapMatching
