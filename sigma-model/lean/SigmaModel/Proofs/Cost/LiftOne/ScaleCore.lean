module

public import SigmaModel.Proofs.Cost.Budget.LabelLiftSeries
public import SigmaModel.Proofs.Cost.LabelOne.Scales
public import SigmaModel.Statements.Cost.LiftLabels
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! The stiffness ratios and collars for the lift estimate at L4901–L4915. -/

@[expose] public section

namespace SigmaModel.CostLiftOne

/-- The common linear stiffness increment, in units of one scale. -/
noncomputable def increment (n L : ℕ) : ℝ :=
  max 0 (((n : ℝ)-2) * Real.log L / (2 * Real.pi - 1))

/-- Numerical information from the chord scales up to the target level. -/
structure ScaleBounds (n L j : ℕ) (β M : ℝ) (b B : ℕ → ℝ) : Prop where
  beta_pos : 0 < β
  strength : ∀ l ≤ j, 1 ≤ B l
  nominal : ∀ l ≤ j, 1 ≤ b l
  close : ∀ l ≤ j, |b l - B l| ≤ M
  monotone : ∀ i l, i ≤ l → l ≤ j → B l ≤ B i
  growth : ∀ i l, i ≤ l → l ≤ j → B i ≤ B l + increment n L * (l-i : ℕ)

theorem scaleBounds {n L j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β M P D H : ℝ} {s : StepScales n} {b B : ℕ → ℝ} (hH : 2 ≤ H)
    (hsc : LocChordScales s L P D H M β b B) (hj : j ≤ s.N) (hB : 1 ≤ B j) :
    ScaleBounds n L j β M b B := by
  have hrem (i : ℕ) (hi : i ≤ j) := (hsc.2.2.2 i (hi.trans hj)).2.1
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hmono i l (hil : i ≤ l) (hl : l ≤ j) :=
    CostLabelOne.remaining_le hn (hrem i (hil.trans hl)) (hrem l hl)
      (pow_le_pow_right₀ hLr hil)
  have hB' i (hi : i ≤ j) := hB.trans (hmono i j hi le_rfl)
  have hsL : s.L = L := congrArg StepScales.L hsc.1
  have hsH : s.H = H := congrArg StepScales.H hsc.1
  refine ⟨by linarith [hsc.2.1], hB', ?_, fun i hi => (hsc.2.2.2 i (hi.trans hj)).2.2,
    hmono, ?_⟩
  · intro i hi
    exact Tools.one_le_strength (by rw [hsL]; exact Tools.stiffGamma_nonneg hn (by omega))
      (by rwa [hsH]) (hsc.2.2.2 i (hi.trans hj)).1
  · intro i l hil hl
    apply (CostLabelOne.strength_growth hn hL (hB' l hl) hil (hrem l hl)
      (hrem i (hil.trans hl))).trans
    unfold increment
    gcongr
    exact le_max_right _ _

variable {n L j : ℕ} {β M : ℝ} {b B : ℕ → ℝ}

theorem ScaleBounds.b_lower (S : ScaleBounds n L j β M b B)
    {l : ℕ} (hl : l ≤ j) : B j - M ≤ b l := by
  linarith [(abs_le.mp (S.close l hl)).1, S.monotone l j hl le_rfl]

theorem ScaleBounds.ratio (S : ScaleBounds n L j β M b B)
    (_hM : 0 ≤ M) (hbig : increment n L + 3 * M ≤ B j) {i : ℕ} (hi : i < j) :
    b i / 2 ≤ b (i+1) ∧ b (i+1) ≤ 2*b i := by
  have h₁ := abs_le.mp (S.close i hi.le)
  have h₂ := abs_le.mp (S.close (i+1) (by omega))
  have hmono := S.monotone i (i+1) (by omega) (by omega)
  have hg := S.growth i (i+1) (by omega) (by omega)
  simp at hg
  have hBj := S.monotone (i+1) j (by omega) le_rfl
  have hBj' := S.monotone i j hi.le le_rfl
  constructor <;> linarith [le_max_left 0 (((n : ℝ)-2) * Real.log L / (2 * Real.pi - 1))]

theorem ScaleBounds.log_bound (S : ScaleBounds n L j β M b B) (hM : 0 ≤ M)
    {i k : ℕ} (hi : i ≤ k) (hk : k ≤ j) :
    Real.log (b i) ≤ (1 + increment n L + M) * (1+Real.log (B k)) * (1+(k-i : ℕ)) := by
  have hb := S.nominal i (hi.trans hk)
  have hB := S.strength k hk
  have hc : 0 ≤ increment n L := le_max_left _ _
  have hlog : 0 ≤ Real.log (B k) := Real.log_nonneg hB
  have hlag : 0 ≤ ((k-i : ℕ) : ℝ) := by positivity
  have hle : b i ≤ B k + increment n L * (k-i : ℕ) + M := by
    linarith [(abs_le.mp (S.close i (hi.trans hk))).2, S.growth i k hi hk]
  have he : Real.log (b i) ≤ Real.log (B k) + increment n L * (k-i : ℕ) + M := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < b i)
      (by linarith : 0 < B k))
    rw [Real.log_div (by linarith : b i ≠ 0) (by linarith : B k ≠ 0)] at hl
    have hr : b i / B k ≤ 1 + increment n L * (k-i : ℕ) + M := by
      rw [div_le_iff₀ (by linarith : 0 < B k)]
      nlinarith [mul_nonneg (mul_nonneg hc hlag) (sub_nonneg.mpr hB),
        mul_nonneg hM (sub_nonneg.mpr hB)]
    linarith
  refine he.trans ?_
  calc
    _ ≤ (1 + increment n L + M) * (1+Real.log (B k) + (k-i : ℕ)) := by
      nlinarith [mul_nonneg hc hlog, mul_nonneg hM hlog, mul_nonneg hM hlag]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith [mul_nonneg hlog hlag]

/-- A uniform bound on a geometric sum of polynomial lags. -/
theorem geometric_lag_sum (a : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L k : ℕ), 2 ≤ L →
      ∑ i ∈ Finset.range k, (L : ℝ)^i * (1+(k-i : ℕ))^a ≤ C * (L : ℝ)^k := by
  let f : ℕ → ℝ := fun d => (1/2 : ℝ)^d * (1+((d : ℝ)+1))^a
  have hf : Summable f := by
    simpa only [f, one_mul, Real.rpow_natCast] using
      CostBudget.summable_geometric_affine_rpow (ρ := 1/2) (c := 1) (a := a)
        (by norm_num) (by norm_num) (by norm_num) (by positivity)
  have hfn (d : ℕ) : 0 ≤ f d := by dsimp [f]; positivity
  refine ⟨1+∑' d, f d, le_add_of_nonneg_right (tsum_nonneg hfn), ?_⟩
  intro L k hL
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range k, (L : ℝ)^k * f (k-1-i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hd : k-i = k-1-i+1 := by omega
      rw [hd, Nat.cast_add, Nat.cast_one]
      dsimp [f]
      have hpow : (L : ℝ)^k = (L : ℝ)^i * (L : ℝ)^(k-1-i) * L := by
        conv_lhs => rw [show k = i+(k-1-i)+1 by omega, pow_succ, pow_add]
      rw [hpow]
      have hb : 1 ≤ (L : ℝ)^(k-1-i) * (1/2 : ℝ)^(k-1-i) := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      -- Only the prefactor needs the geometric comparison.
      have he : (L : ℝ)^i ≤ (L : ℝ)^i * (L : ℝ)^(k-1-i) * L *
          (1/2 : ℝ)^(k-1-i) := by
        calc
          _ ≤ (L : ℝ)^i * ((L : ℝ)^(k-1-i) * (1/2 : ℝ)^(k-1-i)) :=
            le_mul_of_one_le_right (by positivity) hb
          _ ≤ (L : ℝ)^i * ((L : ℝ)^(k-1-i) * (1/2 : ℝ)^(k-1-i)) * L :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          _ = _ := by ring
      convert mul_le_mul_of_nonneg_right he
        (show 0 ≤ (1+((k-1-i : ℕ) : ℝ)+1)^a by positivity) using 1 <;> ring
    _ = (L : ℝ)^k * ∑ d ∈ Finset.range k, f d := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect f k]
    _ ≤ _ := by
      rw [mul_comm (1+∑' d, f d)]
      exact mul_le_mul_of_nonneg_left
        ((hf.sum_le_tsum _ (fun d _ => hfn d)).trans (le_add_of_nonneg_left zero_le_one))
        (by positivity)

end SigmaModel.CostLiftOne
