module

public import KPZ.Defs.Heights
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Plane lattice covers and the finite maximum estimate used in Step 1 of the proof of Theorem
11.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace KPZ.LimitHeights

/-- Two integer coordinates between `-N` and `N`, with spatial mesh `a`. -/
@[expose] def gridPoint (N : ℕ) (a : ℝ) (i : Fin 2 → Fin (2 * N + 1)) : Plane :=
  WithLp.toLp 2 fun j => a * ((i j : ℕ) - (N : ℝ))

theorem grid_near {a M : ℝ} (ha : 0 < a) {x : Plane} (hx : ‖x‖ ≤ M) :
    ∃ i, ‖x - gridPoint ⌈M / a⌉₊ a i‖ ≤ 2 * a := by
  let N := ⌈M / a⌉₊
  let k (j : Fin 2) : ℤ := ⌊x j / a⌋
  have hxj (j : Fin 2) : |x j| ≤ M := by
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j : |x j| ≤ ‖x‖).trans hx
  have hk (j : Fin 2) : -(N : ℤ) ≤ k j ∧ k j ≤ N := by
    constructor
    · apply Int.le_floor.mpr
      push_cast
      have hh := div_le_div_of_nonneg_right (abs_le.mp (hxj j)).1 ha.le
      rw [neg_div] at hh
      exact (neg_le_neg (Nat.le_ceil _)).trans hh
    · have hh := div_le_div_of_nonneg_right (abs_le.mp (hxj j)).2 ha.le
      have hc : (k j : ℝ) ≤ (N : ℝ) :=
        (Int.floor_le (x j / a)).trans (hh.trans (Nat.le_ceil _))
      exact_mod_cast hc
  have hval (j : Fin 2) : ((k j + N).toNat : ℤ) = k j + N :=
    Int.toNat_of_nonneg (by linarith only [(hk j).1])
  have hi (j : Fin 2) : (k j + N).toNat < 2 * N + 1 := by
    have hh : ((k j + N).toNat : ℤ) < 2 * (N : ℤ) + 1 := by
      rw [hval]
      linarith only [(hk j).2]
    exact_mod_cast hh
  let i (j : Fin 2) : Fin (2 * N + 1) := ⟨(k j + N).toNat, hi j⟩
  refine ⟨i, ?_⟩
  have habs (j : Fin 2) : |(x - gridPoint N a i) j| ≤ a := by
    change |x j - a * (((k j + N).toNat : ℝ) - N)| ≤ a
    have he := congrArg (fun m : ℤ => (m : ℝ)) (hval j)
    push_cast at he
    rw [show ((k j + N).toNat : ℝ) - N = (k j : ℝ) by linarith only [he]]
    have hlow := (le_div_iff₀ ha).mp (Int.floor_le (x j / a))
    have hhigh := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x j / a))
    apply abs_le.mpr
    constructor <;> dsimp only [k] <;> nlinarith only [hlow, hhigh, ha]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (habs 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (habs 1) 2
  rw [sq_abs] at h₀ h₁
  nlinarith only [h₀, h₁, sq_nonneg a]

theorem grid_card_le {m : ℝ} (hm : 1 ≤ m) :
    (Fintype.card (Fin 2 → Fin (2 * ⌈m⌉₊ + 1)) : ℝ) ≤ (5 * m) ^ 2 := by
  have hh := Nat.ceil_lt_add_one (zero_le_one.trans hm)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem finite_max_norm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ≥0∞} {q D : ℝ} (hq : 0 < q)
    (hX : ∀ i, MemLp (X i) (ENNReal.ofReal q) P ∧
      eLpNorm (X i) (ENNReal.ofReal q) P ≤ ENNReal.ofReal D) :
    let Y := fun ω => ⨆ i, X i ω
    MemLp Y (ENNReal.ofReal q) P ∧
      eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ q⁻¹ * D) := by
  classical
  dsimp only
  let Y := fun ω => ⨆ i, X i ω
  have hmeas : AEMeasurable Y P := AEMeasurable.iSup fun i => (hX i).1.aemeasurable
  have hpow (i : ι) :
      ∫⁻ ω, (X i ω) ^ q ∂P ≤ (ENNReal.ofReal D) ^ q := by
    have hh := (hX i).2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top (hX i).1.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      one_div] at hh
    exact (ENNReal.rpow_inv_le_iff hq).mp hh
  have hs : ∫⁻ ω, Y ω ^ q ∂P ≤ (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal D) ^ q := by
    calc
      _ ≤ ∫⁻ ω, ∑ i, X i ω ^ q ∂P := by
        apply lintegral_mono
        intro ω
        change (⨆ i, X i ω) ^ q ≤ _
        rw [← ENNReal.le_rpow_inv_iff hq]
        exact iSup_le fun i => (ENNReal.le_rpow_inv_iff hq).mpr
          (Finset.single_le_sum (f := fun i => X i ω ^ q) (fun _ _ => zero_le) (Finset.mem_univ _))
      _ = ∑ i, ∫⁻ ω, X i ω ^ q ∂P :=
        lintegral_finsetSum' _ (fun i _ => (hX i).1.aemeasurable.pow_const _)
      _ ≤ ∑ _ : ι, (ENNReal.ofReal D) ^ q := Finset.sum_le_sum fun i _ => hpow i
      _ = _ := by simp
  have hn : eLpNorm Y (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ q⁻¹ * D) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, one_div]
    simp only [enorm_eq_self]
    refine (ENNReal.rpow_le_rpow hs (inv_nonneg.mpr hq.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hq.ne', ENNReal.rpow_one, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hq.le), ENNReal.ofReal_natCast]
  exact ⟨hn.trans_lt ENNReal.ofReal_lt_top, hn⟩

end KPZ.LimitHeights
