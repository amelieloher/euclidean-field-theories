module

public import SigmaModel.Proofs.Field.Paths.ProfilePaths
public import SigmaModel.Proofs.Bg.Paths.Limit.PathModulus

/-! Time-grid supremum moment using an arbitrary increment exponent (L8282–L8287).
Adapted from this repository's `SigmaModel/Proofs/Field/Paths/TimeGrid.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldSobolev

open Bg.PathLimitDyadic

private theorem floorIndex_bound {T : ℝ} (hT : 0 < T) (j : ℕ) (t : Icc 0 T) :
    floorIndex j t ≤ 2 ^ j := by
  unfold floorIndex
  have h : 2 ^ j * (t : ℝ) / T ≤ ((2 ^ j : ℕ) : ℝ) := by
    rw [div_le_iff₀ hT]
    push_cast
    gcongr
    exact t.2.2
  exact Nat.floor_le_of_le h

private theorem pow_norm_le_grid {T : ℝ} (hT : 0 < T)
    {H : Type*} [NormedAddCommGroup H] (y : C(Icc 0 T, H)) (j : ℕ)
    {p : ℝ} (hp : 0 < p) :
    ‖y‖ₑ ^ p ≤ 2 ^ p *
      ((∑ i ∈ Finset.range (2 ^ j + 1), ‖y (grid hT.le j i)‖ₑ ^ p) +
        (⨆ (s : Icc 0 T) (t : Icc 0 T) (_ : dist s t ≤ T / (2 ^ j : ℕ)), ‖y t - y s‖ₑ) ^ p) := by
  let M := ⨆ (s : Icc 0 T) (t : Icc 0 T) (_ : dist s t ≤ T / (2 ^ j : ℕ)), ‖y t - y s‖ₑ
  let G := (Finset.range (2 ^ j + 1)).sup fun i => ‖y (grid hT.le j i)‖ₑ
  have hG : G = ENNReal.ofReal G.toReal := (ENNReal.ofReal_toReal
    (by
      rw [← lt_top_iff_ne_top, Finset.sup_lt_iff (by simp)]
      exact fun _ _ => enorm_lt_top)).symm
  have hbound (t : Icc 0 T) : ‖y t‖ₑ ≤ ‖y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (y.norm_coe_le_norm t)
  have hM : M ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨enorm_ne_top (x := y), enorm_ne_top (x := y)⟩) ?_
    exact iSup_le fun s => iSup_le fun t => iSup_le fun _ =>
      enorm_sub_le.trans (add_le_add (hbound t) (hbound s))
  have hy : ‖y‖ₑ ≤ G + M := by
    rw [hG, ← ENNReal.ofReal_toReal hM,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine (ContinuousMap.norm_le y (by positivity)).2 fun t => ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← hG, ENNReal.ofReal_toReal hM]
    let s := grid hT.le j (floorIndex j t)
    have hst : dist s t ≤ T / (2 ^ j : ℕ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using floorGrid_dist hT.le hT j t
    have hi : floorIndex j t ∈ Finset.range (2 ^ j + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (floorIndex_bound hT j t))
    have h₁ : ‖y s‖ₑ ≤ G := Finset.le_sup (f := fun i => ‖y (grid hT.le j i)‖ₑ) hi
    have h₂ : ‖y t - y s‖ₑ ≤ M := by
      dsimp only [M]
      exact le_iSup_of_le s (le_iSup_of_le t (le_iSup (fun _ => ‖y t - y s‖ₑ) hst))
    calc
      _ ≤ ‖y s‖ₑ + ‖y t - y s‖ₑ := by
        calc
          _ = ‖y s + (y t - y s)‖ₑ := congrArg enorm (by abel)
          _ ≤ _ := enorm_add_le _ _
      _ ≤ _ := add_le_add h₁ h₂
  have hmax : G + M ≤ 2 * max G M := by
    calc
      _ ≤ max G M + max G M := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := (two_mul _).symm
  have hgrid : G ^ p ≤ ∑ i ∈ Finset.range (2 ^ j + 1), ‖y (grid hT.le j i)‖ₑ ^ p := by
    have hbound : G ≤ (∑ i ∈ Finset.range (2 ^ j + 1),
        ‖y (grid hT.le j i)‖ₑ ^ p) ^ (1 / p) := by
      refine Finset.sup_le fun i hi => ?_
      have h := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i =>
        ‖y (grid hT.le j i)‖ₑ ^ p) (fun _ _ => zero_le) hi) (by positivity : 0 ≤ 1 / p)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h
    have h := ENNReal.rpow_le_rpow hbound hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h
  calc
    _ ≤ (2 * max G M) ^ p := ENNReal.rpow_le_rpow (hy.trans hmax) hp.le
    _ = 2 ^ p * max (G ^ p) (M ^ p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, (ENNReal.monotone_rpow_of_nonneg hp.le).map_max]
    _ ≤ _ := by
      gcongr
      exact max_le (hgrid.trans (le_add_of_nonneg_right (zero_le)))
        (le_add_of_nonneg_left (zero_le))

theorem time_grid_moment (p q : ℝ) (hp : 0 < p) (hq : 1 < q) :
    ∃ A : ℝ≥0, ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      (P : Measure Ω) {T : ℝ} (_hT : 0 < T) (Y : Ω → C(Icc 0 T, H)),
      AEMeasurable Y P → ∀ (V : ℝ≥0∞) (C : ℝ≥0) (j : ℕ),
      (∀ t, (∫⁻ o, ‖Y o t‖ₑ ^ p ∂P) ≤ V) →
      (∀ s t, (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤ C * edist s t ^ q) →
      (∫⁻ o, ‖Y o‖ₑ ^ p ∂P) ≤ 2 ^ p *
        ((↑(2 ^ j + 1 : ℕ) : ℝ≥0∞) * V +
          A * C * ENNReal.ofReal (T ^ q * ((2 : ℝ) ^ j) ^ (1 - q))) := by
  obtain ⟨A, hA⟩ := Bg.PathModulus.proof p q hp hq
  refine ⟨A, ?_⟩
  intro Ω H _ _ _ _ _ P T hT Y hY V C j hv hi
  have heval (t : Icc 0 T) : AEMeasurable (fun o => Y o t) P :=
    (ContinuousMap.measurable_eval t).comp_aemeasurable hY
  let G := fun o => ∑ i ∈ Finset.range (2 ^ j + 1), ‖Y o (grid hT.le j i)‖ₑ ^ p
  let D := fun o => (⨆ (s : Icc 0 T) (t : Icc 0 T) (_ : dist s t ≤ T / (2 ^ j : ℕ)),
    ‖Y o t - Y o s‖ₑ) ^ p
  have hG i : AEMeasurable (fun o => ‖Y o (grid hT.le j i)‖ₑ ^ p) P :=
    (heval _).enorm.pow_const p
  have hg : AEMeasurable G P := by
    have he : G = ∑ i ∈ Finset.range (2 ^ j + 1), fun o => ‖Y o (grid hT.le j i)‖ₑ ^ p :=
      funext fun o => (Finset.sum_apply o (Finset.range (2 ^ j + 1))
        (fun i o => ‖Y o (grid hT.le j i)‖ₑ ^ p)).symm
    rw [he]
    exact Finset.aemeasurable_sum _ fun i _ => hG i
  have hD := hA P T hT.le Y C heval hi (2 ^ j) (by positivity)
  calc
    _ ≤ ∫⁻ o, 2 ^ p * (G o + D o) ∂P :=
      lintegral_mono fun o => pow_norm_le_grid hT (Y o) j hp
    _ = 2 ^ p * (∫⁻ o, G o + D o ∂P) := by
      refine lintegral_const_mul' _ _ ?_
      exact ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)
    _ = 2 ^ p * ((∫⁻ o, G o ∂P) + ∫⁻ o, D o ∂P) := by
      rw [lintegral_add_left' hg]
    _ ≤ _ := by
      gcongr
      · dsimp only [G]
        rw [lintegral_finsetSum' _ (fun i _ => hG i)]
        refine (Finset.sum_le_sum fun i _ => hv (grid hT.le j i)).trans_eq ?_
        simp [nsmul_eq_mul]
      · simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using hD

end SigmaModel.FieldSobolev

