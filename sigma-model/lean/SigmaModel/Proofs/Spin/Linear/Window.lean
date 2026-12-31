module

public import SigmaModel.Defs.Spin.Window
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chords in the lifted square

Window estimates for `SpinLinear.Stmt` and `SpinValue.Stmt` (L3389–L3404).
-/

public section

namespace SigmaModel.SpinLinearBounds

open Filter

private theorem interval_chord {E : Type} [NormedAddCommGroup E]
    (f : ℤ → E) {a z : ℤ} {D : ℝ}
    (edge : ∀ k : ℤ, a ≤ k → k + 1 ≤ z → ‖f (k + 1) - f k‖ ≤ D)
    {x y : ℤ} (hx : x ∈ Set.Icc a z) (hy : y ∈ Set.Icc a z) :
    ‖f y - f x‖ ≤ D * |(y : ℝ) - x| := by
  have forward (u : ℤ) (hu : a ≤ u) (v : ℤ) (huv : u ≤ v) :
      v ≤ z → ‖f v - f u‖ ≤ D * ((v : ℝ) - u) := by
    induction v, huv using Int.leInduction with
    | base => simp
    | succ k hk ih =>
      intro hkz
      calc
        _ ≤ ‖f (k + 1) - f k‖ + ‖f k - f u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D + D * ((k : ℝ) - u) := add_le_add (edge k (hu.trans hk) hkz) (ih (by omega))
        _ = _ := by push_cast; ring
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact forward x hx.1 y h hy.2
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    exact forward y hy.1 x h hx.2

private theorem window_coord {o : Lattice} {r : ℕ} {x : Lattice} (hx : x ∈ spinWindow o r)
    (i : Fin 2) : x i ∈ Set.Icc (o i - (r : ℤ)) (o i + r) := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  exact hx i

private theorem update_chord {E : Type} [NormedAddCommGroup E]
    {o : Lattice} {r : ℕ} (f : Lattice → E) {D : ℝ}
    (edge : ∀ x i, x ∈ spinWindow o r → x + unitStep i ∈ spinWindow o r →
      ‖f (x + unitStep i) - f x‖ ≤ D)
    {x y : Lattice} (hx : x ∈ spinWindow o r) (hy : y ∈ spinWindow o r) (i : Fin 2) :
    ‖f (Function.update x i (y i)) - f x‖ ≤ D * |(y i : ℝ) - x i| := by
  have hm (k : ℤ) (hk : k ∈ Set.Icc (o i - (r : ℤ)) (o i + r)) :
      Function.update x i k ∈ spinWindow o r := by
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, Set.mem_Icc] using hk
    · simpa only [Function.update_of_ne hj, Set.mem_Icc] using window_coord hx j
  have step (k : ℤ) : Function.update x i (k + 1) = Function.update x i k + unitStep i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [unitStep]
    · simp [unitStep, hj]
  have he (k : ℤ) (ha : o i - (r : ℤ) ≤ k) (hz : k + 1 ≤ o i + r) :
      ‖f (Function.update x i (k + 1)) - f (Function.update x i k)‖ ≤ D := by
    rw [step]
    exact edge _ i (hm k ⟨ha, by omega⟩) (step k ▸ hm (k + 1) ⟨by omega, hz⟩)
  simpa only [Function.update_eq_self] using
    interval_chord (fun k => f (Function.update x i k)) he (window_coord hx i) (window_coord hy i)

/-- Internal nearest-neighbour chords control displacements from the centre. -/
theorem chord_from_centre {o : Lattice} {r n : ℕ} {b : ℝ} (o' : spinWindow o r)
    (ho : o'.1 = o) (q : Config (spinWindow o r) n) (hq : spinGood b 3 q)
    (y : spinWindow o r) :
    ‖(q y : Amb n) - q o'‖ ≤ 6 * spinNoise b * Real.log b ^ 2 * euclNorm (y.1 - o) := by
  classical
  let S := spinWindow o r
  let f (x : Lattice) : Amb n := if hx : x ∈ S then q ⟨x, hx⟩ else q o'
  have hf (x : S) : f x = q x := dite_eq_left x.property
  let D := 3 * spinNoise b * Real.log b ^ 2
  have hD : 0 ≤ D := by dsimp [D, spinNoise]; positivity
  have edge (x : Lattice) (i : Fin 2) (hx : x ∈ S) (hy : x + unitStep i ∈ S) :
      ‖f (x + unitStep i) - f x‖ ≤ D := by
    rw [show f x = q ⟨x, hx⟩ from dite_eq_left hx,
      show f (x + unitStep i) = q ⟨_, hy⟩ from dite_eq_left hy]
    exact hq (⟨x, hx⟩, ⟨_, hy⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
  let z := Function.update o 0 (y.1 0)
  have hz : z ∈ S := by
    dsimp only [S]
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i
    · simpa [z, Set.mem_Icc] using window_coord y.property 0
    · simp [z]
  have hzy : Function.update z 1 (y.1 1) = y.1 := by
    funext i
    fin_cases i <;> simp [z]
  have c₀ := update_chord f edge (spinWindow_centre o r) y.property 0
  have c₁ := update_chord f edge hz y.property 1
  rw [hzy] at c₁
  have hc (i : Fin 2) : |(y.1 i : ℝ) - o i| ≤ euclNorm (y.1 - o) := by
    simpa only [Pi.sub_apply, Int.cast_sub] using ObsTorus.coord_abs_le (y.1 - o) i
  rw [← hf y, ← hf o', ho]
  calc
    _ ≤ ‖f y - f z‖ + ‖f z - f o‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * |(y.1 1 : ℝ) - o 1| + D * |(y.1 0 : ℝ) - o 0| := by
      exact add_le_add (show ‖f y - f z‖ ≤ D * |(y.1 1 : ℝ) - o 1| from by
        simpa only [z, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using c₁) c₀
    _ ≤ _ := by
      calc
        _ ≤ D * euclNorm (y.1 - o) + D * euclNorm (y.1 - o) :=
          add_le_add (mul_le_mul_of_nonneg_left (hc 1) hD) (mul_le_mul_of_nonneg_left (hc 0) hD)
        _ = _ := by dsimp [D]; ring

theorem window_distance {o : Lattice} {r : ℕ} (y : spinWindow o r) :
    euclNorm (y.1 - o) ≤ 2 * (r : ℝ) := by
  have h (i : Fin 2) : |((y.1 - o) i : ℝ)| ≤ (r : ℝ) := by
    have hc := window_coord y.property i
    rw [← Int.cast_natCast (R := ℝ)]
    exact_mod_cast (abs_le.mpr (show -(r : ℤ) ≤ (y.1 - o) i ∧ (y.1 - o) i ≤ r from by
      simp only [Pi.sub_apply]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩))
  unfold euclNorm
  rw [Real.sqrt_le_left (by positivity)]
  have hs (i : Fin 2) : ((y.1 - o) i : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] using h i)
  have h₀ := hs 0
  have h₁ := hs 1
  nlinarith only [h₀, h₁, sq_nonneg (r : ℝ)]

theorem eventual_noise_log_pow_small (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, 1 ≤ Real.log b ∧ spinNoise b * Real.log b ^ k ≤ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).bound hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max 2 M, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left ..), ?_⟩
  intro b hb
  obtain ⟨hbound, hlog⟩ := hM b ((le_max_right _ _).trans hb)
  have hbpos : 0 < b := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hb)
  have hpow : Real.log b ^ k ≤ ε * Real.sqrt b := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hlog) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hbound
  refine ⟨hlog, ?_⟩
  rw [spinNoise, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.sqrt_pos_of_pos hbpos)).mpr hpow

theorem radius_le_of_log_ge_one {b : ℝ} (hlog : 1 ≤ Real.log b) :
    (spinRadius 1 b : ℝ) ≤ 2 * Real.log b ^ 10 := by
  have hpow : 1 ≤ Real.log b ^ 10 := one_le_pow₀ hlog
  simp only [spinRadius, one_mul, Nat.ceil_natCast]
  have hc := Nat.ceil_lt_add_one (zero_le_one.trans hpow)
  linarith

end SigmaModel.SpinLinearBounds
