module

public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Window bounds for `SpinCutoff.Stmt`, L3395–L3398 and L3413–L3416. -/

public section

open scoped ENNReal

namespace SigmaModel.SpinCutoffBounds

theorem window_coordinate {o : Lattice} {r : ℕ} (x : spinWindow o r) (i : Fin 2) :
    o i - (r : ℤ) ≤ x.1 i ∧ x.1 i ≤ o i + r := by
  have h := x.2
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at h
  exact h i

private theorem interval_chord {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E)
    {a z x y : ℤ} (hx : a ≤ x ∧ x ≤ z) (hy : a ≤ y ∧ y ≤ z) {D : ℝ}
    (hedge : ∀ k : ℤ, a ≤ k → k + 1 ≤ z → ‖f (k + 1) - f k‖ ≤ D) :
    ‖f y - f x‖ ≤ D * |(y : ℝ) - x| := by
  have forward (u v : ℤ) (hu : a ≤ u) (hv : v ≤ z) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ D * ((v : ℝ) - u) := by
    revert hv
    refine Int.leInduction (motive := fun k _ =>
      k ≤ z → ‖f k - f u‖ ≤ D * ((k : ℝ) - u)) ?_ ?_ v huv
    · simp
    · intro k hk ih hkz
      have hb := ih (by omega)
      have hs := hedge k (hu.trans hk) hkz
      calc
        _ ≤ ‖f (k + 1) - f k‖ + ‖f k - f u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D + D * ((k : ℝ) - u) := add_le_add hs hb
        _ = _ := by push_cast; ring
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact forward x y hx.1 hy.2 h
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    exact forward y x hy.1 hx.2 h

private theorem coordinates_chord {E : Type*} [SeminormedAddCommGroup E]
    (f : Lattice → E) (o : Lattice) (r : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hedge : ∀ x : Lattice, ∀ i : Fin 2, x ∈ spinWindow o r →
      x + unitStep i ∈ spinWindow o r → ‖f (x + unitStep i) - f x‖ ≤ D)
    (y : spinWindow o r) :
    ‖f y - f o‖ ≤ 2 * D * euclNorm (y.1 - o) := by
  classical
  have line (x : spinWindow o r) (i : Fin 2) (k : ℤ)
      (hk : o i - (r : ℤ) ≤ k ∧ k ≤ o i + r) :
      ‖f (Function.update x.1 i k) - f x‖ ≤ D * |(k : ℝ) - x.1 i| := by
    have hm (j : ℤ) (hj : o i - (r : ℤ) ≤ j) (hj' : j ≤ o i + r) :
        Function.update x.1 i j ∈ spinWindow o r := by
      simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
      intro s
      by_cases h : s = i
      · subst s
        simpa only [Function.update_self] using And.intro hj hj'
      · simpa only [Function.update_of_ne h] using window_coordinate x s
    have step (j : ℤ) :
        Function.update x.1 i (j + 1) = Function.update x.1 i j + unitStep i := by
      funext s
      by_cases h : s = i
      · subst s
        simp [unitStep]
      · simp [unitStep, h]
    have hstep (j : ℤ) (hj : o i - (r : ℤ) ≤ j) (hj' : j + 1 ≤ o i + r) :
        ‖f (Function.update x.1 i (j + 1)) - f (Function.update x.1 i j)‖ ≤ D := by
      rw [step]
      exact hedge _ _ (hm j hj (by omega)) (step j ▸ hm (j + 1) (by omega) hj')
    simpa only [Function.update_eq_self] using
      interval_chord (fun j => f (Function.update x.1 i j)) (window_coordinate x i) hk hstep
  let x : spinWindow o r := ⟨o, spinWindow_centre o r⟩
  let z : spinWindow o r := ⟨Function.update o 0 (y.1 0), by
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i
    · simpa using window_coordinate y 0
    · simp⟩
  have hz : Function.update z.1 1 (y.1 1) = y.1 := by
    funext i
    fin_cases i <;> simp [z]
  have c₀ := line x 0 (y.1 0) (window_coordinate y 0)
  have c₁ := line z 1 (y.1 1) (window_coordinate y 1)
  rw [hz] at c₁
  have hc (i : Fin 2) : |(y.1 i : ℝ) - o i| ≤ euclNorm (y.1 - o) := by
    simpa only [Pi.sub_apply, Int.cast_sub] using ObsTorus.coord_abs_le (y.1 - o) i
  have c₁' : ‖f y - f z‖ ≤ D * |(y.1 1 : ℝ) - o 1| := by simpa [z] using c₁
  calc
    _ ≤ ‖f y - f z‖ + ‖f z - f o‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * |(y.1 1 : ℝ) - o 1| + D * |(y.1 0 : ℝ) - o 0| := add_le_add c₁' c₀
    _ ≤ _ := by
      rw [two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc 1) hD)
        (mul_le_mul_of_nonneg_left (hc 0) hD)

theorem one_le_distance {x y : Lattice} (h : x ≠ y) : 1 ≤ euclNorm (x - y) := by
  have : ∃ i : Fin 2, x i ≠ y i := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := this
  have hi' : 1 ≤ |(x - y) i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have hc : (1 : ℝ) ≤ |((x - y) i : ℝ)| := by exact_mod_cast hi'
  exact hc.trans (ObsTorus.coord_abs_le _ _)

theorem size_le {o : Lattice} {r n : ℕ} (o' : spinWindow o r) (ho : o'.1 = o)
    {b J : ℝ} (hg : 0 < spinNoise b) (hJ : 1 ≤ J)
    (q : Config (spinWindow o r) n) (hq : spinGood b 3 q) :
    spinSize o' b J q ≤ ENNReal.ofReal (1 + 6 * Real.log b ^ 2) := by
  classical
  let S := spinWindow o r
  let f (x : Lattice) : Amb n := if hx : x ∈ S then q ⟨x, hx⟩ else q o'
  have hf (x : S) : f x = q x := dite_eq_left x.2
  have ho' : f o = q o' := ho ▸ hf o'
  have edge (x : Lattice) (i : Fin 2) (hx : x ∈ S) (hy : x + unitStep i ∈ S) :
      ‖f (x + unitStep i) - f x‖ ≤ 3 * spinNoise b * Real.log b ^ 2 := by
    rw [show f x = q ⟨x, hx⟩ from dite_eq_left hx,
      show f (x + unitStep i) = q ⟨_, hy⟩ from dite_eq_left hy]
    exact hq (⟨x, hx⟩, ⟨_, hy⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
  rw [spinSize, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  apply add_le_add_right
  apply iSup_le
  intro y
  have hy : (y.1 : Lattice) ≠ o := fun h => y.2 (Subtype.ext (h.trans ho.symm))
  have hy' := one_le_distance hy
  have hch := coordinates_chord f o r (show 0 ≤ 3 * spinNoise b * Real.log b ^ 2 by positivity)
    edge y.1
  rw [hf y.1, ho'] at hch
  apply ENNReal.ofReal_le_ofReal
  rw [ho, div_le_iff₀ (by positivity)]
  refine hch.trans ?_
  have hd : euclNorm (y.1.1 - o) ≤ J * euclNorm (y.1.1 - o) ^ 2 := by
    calc
      _ ≤ euclNorm (y.1.1 - o) ^ 2 := by nlinarith only [hy']
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hJ (sq_nonneg _)
  calc
    _ = (6 * Real.log b ^ 2 * spinNoise b) * euclNorm (y.1.1 - o) := by ring
    _ ≤ (6 * Real.log b ^ 2 * spinNoise b) * (J * euclNorm (y.1.1 - o) ^ 2) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

private theorem window_card (o : Lattice) (r : ℕ) :
    Fintype.card (spinWindow o r) = (2 * r + 1) ^ 2 := by
  rw [Fintype.card_coe, spinWindow, Fintype.card_piFinset]
  have card (i : Fin 2) : (Finset.Icc (o i - (r : ℤ)) (o i + r)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem window_card_le (o : Lattice) {b : ℝ} (hb : 0 ≤ Real.log b) :
    (Fintype.card (spinWindow o (spinRadius 1 b)) : ℝ) ≤ 25 * (1 + Real.log b) ^ 20 := by
  have hσ : 1 ≤ 1 + Real.log b := by linarith
  have hσ' : 1 ≤ (1 + Real.log b) ^ 10 := one_le_pow₀ hσ
  have hr : (spinRadius 1 b : ℝ) ≤ 2 * (1 + Real.log b) ^ 10 := by
    rw [spinRadius, one_mul, Nat.ceil_natCast]
    have hc := Nat.ceil_lt_add_one (pow_nonneg hb 10)
    have hp : Real.log b ^ 10 ≤ (1 + Real.log b) ^ 10 :=
      pow_le_pow_left₀ hb (by linarith) _
    linarith
  rw [window_card]
  push_cast
  calc
    _ ≤ (5 * (1 + Real.log b) ^ 10) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = _ := by ring

theorem bond_card_le (o : Lattice) {b : ℝ} (hb : 0 ≤ Real.log b) :
    ((spinBonds (spinWindow o (spinRadius 1 b))).card : ℝ) ≤
      625 * (1 + Real.log b) ^ 40 := by
  have hc := Finset.card_le_univ (spinBonds (spinWindow o (spinRadius 1 b)))
  rw [Fintype.card_prod] at hc
  have hc' : ((spinBonds (spinWindow o (spinRadius 1 b))).card : ℝ) ≤
      (Fintype.card (spinWindow o (spinRadius 1 b)) : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hc
  refine hc'.trans ((pow_le_pow_left₀ (by positivity) (window_card_le o hb) 2).trans_eq ?_)
  ring

end SigmaModel.SpinCutoffBounds
