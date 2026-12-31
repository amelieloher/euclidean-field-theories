module

public import SigmaModel.Statements.Spin.Prediction
public import SigmaModel.Proofs.Obs.Trace.Rows
public import SigmaModel.Proofs.Obs.Trace.Variance
public import SigmaModel.Proofs.Drift.Product.Product

/-!
# Planar rows and amplitude product
L3385–L3389 and L3542. Absolute summability justifies the composed row and variance.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open ObsFold ObsTrace

theorem chain_abs_mass {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hP : ∀ i, AbsBound ((g i).pred (C i)))
    (hm : ∀ i x, HasSum ((g i).pred (C i) x) 1) (k m : ℕ) :
    AbsBound (predChain g C k m) ∧ ∀ x, HasSum (predChain g C k m x) 1 := by
  induction m with
  | zero => exact ⟨absBound_one, delta_mass⟩
  | succ m ih =>
    refine ⟨(ih.1.mul (hP (k + m))).2, fun x => ?_⟩
    change HasSum (kerMul (predChain g C k m) ((g (k + m)).pred (C (k + m))) x) 1
    rw [← (ih.2 x).tsum_eq]
    exact kerMul_mass ih.1 (hP (k + m)) (hm (k + m)) x

theorem variance_double_sum {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (k m : ℕ) (x : Lattice) (hT : AbsBound (predChain g C k m))
    (hC : AbsBound (C (k + m))) :
    predVar g C k m x =
      ∑' y, ∑' z, predChain g C k m x y * C (k + m) y z * predChain g C k m x z := by
  unfold predVar
  rw [kerMul_assoc hT hC hT.transpose]
  simp only [kerMul, kerT, ← tsum_mul_left, mul_assoc]

theorem trace_point {v : ℕ → ℝ} {A c : ℝ} (_hA : 0 ≤ A)
    (h : ∀ m : ℕ, |∑ i ∈ Finset.range m, v i - m * c| ≤ A) (m : ℕ) :
    |v m| ≤ 2 * A + |c| := by
  have h₁ := h m
  have h₂ := h (m + 1)
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at h₂
  have he : v m = ((∑ i ∈ Finset.range m, v i) + v m - (↑m + 1) * c) -
      ((∑ i ∈ Finset.range m, v i) - ↑m * c) + c := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (by linarith only [h₁, h₂])) le_rfl)

theorem relative_amplitude {n L l : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K U E : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U) (hE : 0 ≤ E) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
    ∀ (β : ℝ) (k m : ℕ) (b B v a : ℕ → ℝ), T ≤ B (k + m) →
    (∀ i ∈ Finset.Icc k (k + m), IsRemaining n β ((L : ℝ) ^ i) (B i) ∧
      0 < b i ∧ |b i - B i| ≤ K) →
    (∀ i ∈ Finset.Ico k (k + m), |b (i + 1) - b i| ≤ K) →
    (∀ t ≤ m, |∑ h ∈ Finset.range t, (spinEigenvalue n l / 2) *
      (v h - Real.log L / (2 * Real.pi))| ≤ U) →
    (∀ h < m, |a h - (1 - spinEigenvalue n l * (b (k + h))⁻¹ * v h / 2)| ≤
      E / (b (k + h)) ^ 2) →
    |(∏ h ∈ Finset.range m, a h) / spinAmplitude n l (B k) (B (k + m)) - 1| ≤
      C / B (k + m) := by
  obtain ⟨C, T, hC, hT, H⟩ := DriftProduct.proof n L hn hL K
    (spinEigenvalue n l / (4 * Real.pi)) U E hK hU hE
  refine ⟨C, T, hC, hT, ?_⟩
  intro β k m b B v a hB hscale hstep htrace hfactor
  have hBk : 0 < B k := (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)).trans_le
    (hscale k (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1.2.2.1
  have hBj : 0 < B (k + m) := hT.trans_le hB
  by_cases hm : m = 0
  · subst m
    simpa [spinAmplitude, hBk.ne'] using div_nonneg hC.le hBk.le
  let u := fun i => spinEigenvalue n l / 2 * (v (i-k) - Real.log L / (2 * Real.pi))
  let ε := fun i => a (i-k) - (1 - spinEigenvalue n l * (b i)⁻¹ * v (i-k) / 2)
  have htrace' (t : ℕ) (ht : t ∈ Finset.Icc k (k+m)) : |∑ i ∈ Finset.Ico k t, u i| ≤ U := by
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    have he : (∑ i ∈ Finset.Ico k t, u i) =
        ∑ h ∈ Finset.range (t-k), spinEigenvalue n l / 2 *
          (v h - Real.log L / (2 * Real.pi)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h _
      simp [u]
    rw [he]
    exact htrace _ (by omega)
  have herr (i : ℕ) (hi : i ∈ Finset.Ico k (k+m)) : |ε i| ≤ E / b i ^ 2 := by
    have h := hfactor (i-k) (by have := Finset.mem_Ico.mp hi; omega)
    simpa [ε, Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1] using h
  obtain ⟨δ, hδ, hp⟩ := H β k (k+m) b B u ε (by omega) hB hscale hstep htrace' herr
  have he : (∏ i ∈ Finset.Ico k (k+m), (1 -
      (spinEigenvalue n l / (4 * Real.pi) * Real.log L + u i) / b i + ε i)) =
      ∏ h ∈ Finset.range m, a h := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    apply Finset.prod_congr rfl
    intro h hh
    dsimp only [u, ε]
    rw [Nat.add_sub_cancel_left]
    have hb := (hscale (k+h) (Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hh
      omega⟩)).2.1
    field_simp
    ring
  rw [he] at hp
  have hExp : spinEigenvalue n l / (4 * Real.pi) / (((n : ℝ) - 2) / (2 * Real.pi)) =
      spinNu n l := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    unfold spinNu harmonicExponent spinEigenvalue
    field_simp
    ring
  rw [hExp, ← spinAmplitude] at hp
  have ha : spinAmplitude n l (B k) (B (k + m)) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hBj hBk) _).ne'
  rw [hp, mul_div_cancel_left₀ _ ha, add_sub_cancel_left]
  exact hδ

end SigmaModel.SpinPredictionBounds
