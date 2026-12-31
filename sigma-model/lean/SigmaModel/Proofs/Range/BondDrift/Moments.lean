module

public import SigmaModel.Proofs.Range.BondDrift.Generator
public import SigmaModel.Proofs.FieldLimit.RefinedWeights.WeightedMoment

/-! # Moment estimates for the bond generator (P2:L6381–6419, L6424). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.BondDrift

noncomputable section

variable {n R : ℕ} [NeZero R]

local notation "State" => Config (Site R R) n
local notation "Array" => Site R R → ℝ

/-- The positive nearest-neighbour lattice Laplacian on real coefficients. -/
@[expose] def arrayDelta (f : Array) : Array :=
  fun x => 4 * (f x - relaxBondAverage f x)

/-- The error in the scaled linear generator. -/
@[expose] def bondError (β : ℝ) (f : Array) (q : State) : Amb n :=
  √β • ∑ x, f x • bondCorrection β q x

theorem bondV_continuous (β : ℝ) (f : Array) : Continuous (relaxBondV (n := n) β f) := by
  unfold relaxBondV
  fun_prop

theorem bondError_continuous (β : ℝ) (f : Array) :
    Continuous (bondError (n := n) β f) := by
  unfold bondError bondCorrection
  fun_prop

omit [NeZero R] in
private theorem bondCorrection_continuous (β : ℝ) (x : Site R R) :
    Continuous (fun q : State => bondCorrection β q x) := by
  unfold bondCorrection
  fun_prop

/-- A uniform bound on the two signs of each nearest-neighbour chord. -/
structure ChordBudget (μ : Measure State) (β M N : ℝ) : Prop where
  nonnegM : 0 ≤ M
  nonnegN : 0 ≤ N
  four : ∀ x : Site R R, ∀ i : Fin 2,
    eLpNorm (fun q : State => √β • ((q x : Amb n) - (q (x + step R R i) : Amb n)))
      4 μ ≤ ENNReal.ofReal M
  eight : ∀ x : Site R R, ∀ i : Fin 2,
    eLpNorm (fun q : State => √β • ((q x : Amb n) - (q (x + step R R i) : Amb n)))
      8 μ ≤ ENNReal.ofReal N

omit [NeZero R] in
private theorem neg_chord {μ : Measure State} {β N : ℝ}
    (h : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (fun q : State => √β • ((q x : Amb n) - (q (x + step R R i) : Amb n)))
        8 μ ≤ ENNReal.ofReal N)
    (x : Site R R) (i : Fin 2) :
    eLpNorm (fun q : State => √β • ((q x : Amb n) - (q (x - step R R i) : Amb n)))
      8 μ ≤ ENNReal.ofReal N := by
  have he : (fun q : State => √β • ((q x : Amb n) - (q (x - step R R i) : Amb n))) =
    -(fun q : State => √β • ((q (x - step R R i) : Amb n) -
      (q (x - step R R i + step R R i) : Amb n))) := by
    funext q
    simp [smul_sub]
  rw [he, eLpNorm_neg]
  exact h _ _

omit [NeZero R] in
private theorem chord_square_bound {μ : Measure State} {β N : ℝ} (hN : 0 ≤ N)
    (x y : Site R R)
    (h : eLpNorm (fun q : State => √β • ((q x : Amb n) - (q y : Amb n)))
      8 μ ≤ ENNReal.ofReal N) :
    eLpNorm (fun q : State => ‖√β • ((q x : Amb n) - (q y : Amb n))‖ ^ 2)
      4 μ ≤ ENNReal.ofReal (N ^ 2) := by
  let u := fun q : State => √β • ((q x : Amb n) - (q y : Amb n))
  have hu : Continuous u := by unfold u; fun_prop
  have he := eLpNorm_norm_rpow (p := 4) u hu.measurable.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (μ := μ)
  norm_num [Real.rpow_natCast, ENNReal.rpow_two] at he
  rw [show (fun q : State => ‖√β • ((q x : Amb n) - (q y : Amb n))‖ ^ 2) =
      (fun q => ‖u q‖ ^ 2) from rfl, he, ENNReal.ofReal_pow hN]
  exact pow_le_pow_left' h 2

omit [NeZero R] in
private theorem scaled_correction_eq (β : ℝ) (hβ : 0 < β) (q : State) (x : Site R R) :
    β • bondCorrection β q x =
      (((n : ℝ) - 1) - (∑ i : Fin 2,
        (‖√β • ((q x : Amb n) - (q (x + step R R i) : Amb n))‖ ^ 2 +
          ‖√β • ((q x : Amb n) - (q (x - step R R i) : Amb n))‖ ^ 2)) / 2) • (q x : Amb n) := by
  simp only [bondCorrection, smul_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hβ.le, ← Finset.mul_sum, ← mul_add]
  congr 1
  field_simp

omit [NeZero R] in
private theorem correction_moment {μ : Measure State} [IsProbabilityMeasure μ]
    {β M N : ℝ} (hβ : 0 < β) (hn : 1 ≤ n) (H : ChordBudget μ β M N) (x : Site R R) :
    eLpNorm (fun q : State => β • bondCorrection β q x) 4 μ ≤
      ENNReal.ofReal ((n : ℝ) - 1 + 2 * N ^ 2) := by
  let u (i : Fin 2) (q : State) := ‖√β • ((q x : Amb n) -
    (q (x + step R R i) : Amb n))‖ ^ 2
  let v (i : Fin 2) (q : State) := ‖√β • ((q x : Amb n) -
    (q (x - step R R i) : Amb n))‖ ^ 2
  let s (q : State) := ∑ i, (u i q + v i q)
  have hu (i) : eLpNorm (u i) 4 μ ≤ ENNReal.ofReal (N ^ 2) :=
    chord_square_bound H.nonnegN _ _ (H.eight x i)
  have hv (i) : eLpNorm (v i) 4 μ ≤ ENNReal.ofReal (N ^ 2) :=
    chord_square_bound H.nonnegN _ _ (neg_chord H.eight x i)
  have hs : eLpNorm s 4 μ ≤ ENNReal.ofReal (4 * N ^ 2) := by
    change eLpNorm (fun q => ∑ i, (u i q + v i q)) 4 μ ≤ _
    rw [show (fun q => ∑ i, (u i q + v i q)) = ∑ i, (u i + v i) by
      funext q; simp [Finset.sum_apply]]
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    calc
      _ ≤ ∑ i : Fin 2, (ENNReal.ofReal (N ^ 2) + ENNReal.ofReal (N ^ 2)) :=
        Finset.sum_le_sum fun i _ => (eLpNorm_add_le (by norm_num)).trans (add_le_add (hu i) (hv i))
      _ = _ := by
        simp only [Fin.sum_univ_two]
        rw [← ENNReal.ofReal_add (sq_nonneg N) (sq_nonneg N),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  let a := fun q : State => (n : ℝ) - 1 - (1 / 2 : ℝ) * s q
  have ha : Continuous a := by unfold a s u v; fun_prop
  have hvec : Continuous (fun q : State => β • bondCorrection β q x) :=
    (bondCorrection_continuous β x).const_smul β
  have he : eLpNorm (fun q : State => β • bondCorrection β q x) 4 μ =
      eLpNorm a 4 μ := by
    refine eLpNorm_congr_norm_ae hvec.measurable.aestronglyMeasurable
      ha.measurable.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [scaled_correction_eq β hβ, norm_smul, norm_eq_of_mem_sphere, mul_one]
    congr 1
    simp [a, s, u, v, div_eq_mul_inv, mul_comm]
  rw [he]
  have hnp : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  change eLpNorm ((fun _ : State => (n : ℝ) - 1) - (1 / 2 : ℝ) • s) 4 μ ≤ _
  refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
  rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
    ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnp,
    eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  refine (add_le_add_right (mul_le_mul' le_rfl hs) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add hnp (by positivity)]
  ring_nf

/-- For an array with bounded absolute mass, the error is small in L⁴. -/
theorem bondError_bound {μ : Measure State} [IsProbabilityMeasure μ]
    {β M N : ℝ} (hβ : 0 < β) (hn : 1 ≤ n) (H : ChordBudget μ β M N)
    (f : Array) :
    eLpNorm (bondError β f) 4 μ ≤
      ENNReal.ofReal ((∑ x, |f x|) * ((n : ℝ) - 1 + 2 * N ^ 2) / √β) := by
  have he : bondError (n := n) β f =
      (√β)⁻¹ • (fun q : State => ∑ x, f x • (β • bondCorrection β q x)) := by
    funext q
    simp only [bondError, Pi.smul_apply, smul_comm (f _) β]
    rw [← Finset.smul_sum, smul_smul]
    congr 1
    symm
    apply (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hβ).ne').2
    rw [Real.mul_self_sqrt hβ.le]
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine (mul_le_mul' le_rfl (RefinedWeights.weighted_finset_moment
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) Finset.univ f _
    (ENNReal.ofReal ((n : ℝ) - 1 + 2 * N ^ 2))
    (fun x _ => correction_moment hβ hn H x))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => abs_nonneg (f x)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  ring_nf

/-- A translated difference array is the corresponding vertical bond. -/
theorem translate_value (β : ℝ) (b : Site R R) (q : State) :
    relaxBondV β (fun x => relaxBondF R (x - b)) q =
      √β • ((q b : Amb n) - (q (b + step R R 1) : Amb n)) := by
  classical
  unfold relaxBondV relaxBondF
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_iff_eq_add,
    add_comm (step R R 1) b]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, zero_add]

theorem translate_moment {μ : Measure State} {β M N : ℝ}
    (H : ChordBudget μ β M N) (b : Site R R) :
    eLpNorm (relaxBondV (n := n) β (fun x => relaxBondF R (x - b))) 4 μ ≤
      ENNReal.ofReal M := by
  rw [funext (translate_value (n := n) β b)]
  exact H.four b 1

theorem abs_mass_translate (b : Site R R) :
    (∑ x, |relaxBondF R (x - b)|) ≤ 2 := by
  unfold relaxBondF
  calc
    _ ≤ ∑ x : Site R R, (|(if x - b = 0 then (1 : ℝ) else 0)| +
      |(if x - b = step R R 1 then (1 : ℝ) else 0)|) :=
      Finset.sum_le_sum fun x _ => abs_sub _ _
    _ = _ := by
      norm_num [abs_ite, Finset.sum_add_distrib, sub_eq_iff_eq_add]

private theorem convolution_V (β : ℝ) (p : Array) (q : State) :
    relaxBondV β (fun x => ∑ y, p y * relaxBondF R (x - y)) q =
      ∑ y, p y • relaxBondV β (fun x => relaxBondF R (x - y)) q := by
  simp only [relaxBondV, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => smul_comm _ _ _

theorem heatV_moment (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    {μ : Measure State} {β M N : ℝ} (H : ChordBudget μ β M N)
    (t : ℝ) (ht : 0 ≤ t) :
    eLpNorm (relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R))) 4 μ ≤
      ENNReal.ofReal M := by
  let p := relaxBondHeat (R := R) t (fun x => if x = 0 then 1 else 0)
  obtain ⟨_, ⟨hp, hm, hf⟩, _, _⟩ := hk R hR t ht (relaxBondF R)
  have he : relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R)) =
      fun q => ∑ y, p y • relaxBondV β (fun x => relaxBondF R (x - y)) q := by
    funext q
    rw [funext hf, convolution_V]
  rw [he]
  refine (RefinedWeights.weighted_finset_moment (by norm_num) Finset.univ p
    (fun y => relaxBondV β (fun x => relaxBondF R (x - y))) _
    (fun y _ => translate_moment H y)).trans_eq ?_
  have hp' : ∀ y, |p y| = p y := fun y => abs_of_nonneg (hp y)
  simp_rw [hp']
  change ENNReal.ofReal (∑ y, p y) * ENNReal.ofReal M = _
  rw [hm, ENNReal.ofReal_one, one_mul]

private theorem delta_translate_value (β : ℝ) (b : Site R R) (q : State) :
    relaxBondV β (arrayDelta (fun x => relaxBondF R (x - b))) q =
      (4 : ℝ) • relaxBondV β (fun x => relaxBondF R (x - b)) q -
        ∑ i : Fin 2, (relaxBondV β (fun x => relaxBondF R (x - (b - step R R i))) q +
          relaxBondV β (fun x => relaxBondF R (x - (b + step R R i))) q) := by
  have h (x : Site R R) :
      4 * (relaxBondF R (x - b) -
        (∑ i : Fin 2, (relaxBondF R (x + step R R i - b) +
          relaxBondF R (x - step R R i - b))) / 4) =
      4 * relaxBondF R (x - b) -
        ∑ i : Fin 2, (relaxBondF R (x - (b - step R R i)) +
          relaxBondF R (x - (b + step R R i))) := by
    have h₁ (i : Fin 2) : x + step R R i - b = x - (b - step R R i) := by abel
    have h₂ (i : Fin 2) : x - step R R i - b = x - (b + step R R i) := by abel
    simp_rw [h₁, h₂]
    ring
  rw [show arrayDelta (fun x => relaxBondF R (x - b)) =
    (fun x => 4 * relaxBondF R (x - b) -
      ∑ i : Fin 2, (relaxBondF R (x - (b - step R R i)) +
        relaxBondF R (x - (b + step R R i)))) from funext h]
  simp only [relaxBondV, Fin.sum_univ_two, sub_smul, add_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_sub, smul_add]
  simp only [smul_comm (√β) (4 : ℝ)]

theorem delta_translate_moment {μ : Measure State} {β M N : ℝ}
    (H : ChordBudget μ β M N) (b : Site R R) :
    eLpNorm (relaxBondV (n := n) β (arrayDelta (fun x => relaxBondF R (x - b)))) 4 μ ≤
      ENNReal.ofReal (8 * M) := by
  let v (y : Site R R) := relaxBondV (n := n) β (fun x => relaxBondF R (x - y))
  have he : relaxBondV (n := n) β (arrayDelta (fun x => relaxBondF R (x - b))) =
      (4 : ℝ) • v b - ∑ i : Fin 2, (v (b - step R R i) + v (b + step R R i)) := by
    funext q
    simpa [v, Finset.sum_apply] using delta_translate_value β b q
  rw [he]
  refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
  have h₁ : eLpNorm ((4 : ℝ) • v b) 4 μ ≤ ENNReal.ofReal (4 * M) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul' le_rfl (translate_moment H b)
  have h₂ : eLpNorm (∑ i : Fin 2, (v (b - step R R i) + v (b + step R R i))) 4 μ ≤
      ENNReal.ofReal (4 * M) := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    calc
      _ ≤ ∑ i : Fin 2, (ENNReal.ofReal M + ENNReal.ofReal M) :=
        Finset.sum_le_sum fun i _ => (eLpNorm_add_le (by norm_num)).trans
          (add_le_add (translate_moment H _) (translate_moment H _))
      _ = _ := by
        simp only [Fin.sum_univ_two]
        rw [← ENNReal.ofReal_add H.nonnegM H.nonnegM,
          ← ENNReal.ofReal_add (add_nonneg H.nonnegM H.nonnegM)
            (add_nonneg H.nonnegM H.nonnegM)]
        congr 1
        ring
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) H.nonnegM)
    (mul_nonneg (by norm_num) H.nonnegM)]
  congr 1
  ring


end

end SigmaModel.BondDrift
