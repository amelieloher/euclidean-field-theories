module

public import SigmaModel.Proofs.Loc.PressureNodes.Depth
public import SigmaModel.Proofs.Loc.PressureNodes.Admission
public import SigmaModel.Proofs.Loc.PressureNodes.Rate
public import SigmaModel.Proofs.Loc.PressureNodes.Mesh
public import SigmaModel.Statements.Loc.PressureMesh

/-! LocPressureNodes, uniform selection of depth, strength and mesh (L3202–L3211). -/

public section

namespace SigmaModel.LocPressureNodes

open Real Filter

/-- Scalar cutoff conditions chosen before the microscopic parameters. -/
structure LargeScale (n L : ℕ) (H b₀ c K CL B : ℝ) : Prop where
  exp_le : exp 2 ≤ B
  four_le : 4 ≤ B
  h_le : H ≤ B
  b₀_le : 2 * b₀ ≤ B
  gamma_le : stiffGamma n L ≤ B
  mesh : 32 * K * L ≤ B ^ (1 / 4 : ℝ)
  strength : 2 * c * log B ^ 12 ≤ B ^ (1 / 4 : ℝ)
  pin : (4 * K * 2 ^ (12 : ℕ)) * log B ^ 12 ≤ B ^ (1 / 4 : ℝ)
  width : 34 * K * L * CL * log B ^ 2 ≤ B ^ (1 / 4 : ℝ)

theorem eventually_large_scale (n L : ℕ) (H b₀ c K CL : ℝ)
    (hL : 2 ≤ L) (hc : 0 < c) (hK : 1 ≤ K) (hCL : 0 < CL) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ B ≥ B₀, LargeScale n L H b₀ c K CL B := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he : ∀ᶠ B : ℝ in atTop, LargeScale n L H b₀ c K CL B := by
    filter_upwards [eventually_ge_atTop (exp 2), eventually_ge_atTop (4 : ℝ),
      eventually_ge_atTop H, eventually_ge_atTop (2 * b₀),
      eventually_ge_atTop (stiffGamma n L),
      eventually_quarter (32 * K * L) (by positivity),
      eventually_quarter (2 * c) (by positivity),
      eventually_quarter (4 * K * 2 ^ 12) (by positivity),
      eventually_quarter (34 * K * L * CL) (by positivity)] with
      B hB h4 hH h₀ hγ hmesh hb hp ha
    have hl : 1 ≤ log B := by
      have h := log_le_log (exp_pos 2) hB
      rw [log_exp] at h
      linarith
    have hpow : 1 ≤ log B ^ 12 := one_le_pow₀ hl
    have hpow₂ : log B ^ 2 ≤ log B ^ 12 :=
      pow_le_pow_right₀ hl (by decide)
    refine ⟨hB, h4, hH, h₀, hγ, ?_, hb, hp, ?_⟩
    · exact (le_mul_of_one_le_right (by positivity : 0 ≤ 32 * K * L) hpow).trans hmesh
    · exact (mul_le_mul_of_nonneg_left hpow₂ (by positivity)).trans ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  exact ⟨max 2 T, by linarith [le_max_left (2 : ℝ) T],
    fun B hB => hT B ((le_max_right _ _).trans hB)⟩

/-- Analytic node bounds before replacement of the strength. -/
structure RunEstimates (n L E bareMax : ℕ) [NeZero L] (s : StepScales n)
    (β p b₀ K CL C : ℝ) (b : ℕ → ℝ) : Prop where
  estimate : ∀ i ≤ s.N, b₀ ≤ b i → 1 ≤ log (b i) →
    ∀ (T W : ℕ) [NeZero T] [NeZero W], 3 ≤ T → 3 ≤ W →
    (4 ∣ T ∧ 4 ∣ W) ∨ (i = 0 ∧ T ≤ bareMax ∧ W ≤ bareMax) →
    LocAspect (1 / (4 * K ^ 2)) (4 * K ^ 2) T W →
    (max T W : ℝ) ≤ sqrt (b i) * log (b i) ^ (-12 : ℤ) →
    (i = 0 ∨ ∀ k ≤ i, CL * s.M k ≤ (L : ℝ) ^ (i - k) * T ∧
      CL * s.M k ≤ (L : ℝ) ^ (i - k) * W) →
    |excess n β p (towerSide L T i 0) (towerSide L W i 0) -
      locPressureRef n (b i) (towerSide L T i 0) (towerSide L W i 0)| ≤
      C * ((T : ℝ) * W * (b i)⁻¹ * log (b i) ^ E + (W : ℝ)⁻¹ ^ 2)

theorem choose_mesh {n L E bareMax t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (hL : 4 ≤ L) (hE : 1 ≤ E) (ht : 3 ≤ t) (hw : 3 ≤ w)
    {H P D β p b₀ M K CL C B : ℝ} (hH : 2 ≤ H) (hM : 0 ≤ M)
    (hCL : 0 < CL) (hC : 0 ≤ C) (hK : 1 ≤ K) (hbare : 32 * K ^ 2 ≤ bareMax)
    (hasp : (w : ℝ) / K ≤ t ∧ (t : ℝ) ≤ K * w) (hB : IsRemaining n β w B)
    (large : LargeScale n L H b₀ (M + n) K CL B)
    (b R : ℕ → ℝ)
    (strength : ∀ i ≤ gridTop n L H β,
      (⟨L, H, P, D, gridTop n L H β⟩ : StepScales n).InRange i (b i) ∧
      IsRemaining n β ((L : ℝ) ^ i) (R i) ∧ |b i - R i| ≤ M)
    (run : RunEstimates n L E bareMax ⟨L, H, P, D, gridTop n L H β⟩ β p b₀ K CL C b) :
    let C' := C * (8 * K ^ 2 * 2 ^ E + 4 * K ^ 2 * (L : ℝ) ^ 2) +
      |((n : ℝ) - 1) / 2| * (2 * (M + n)) + 16 * (L : ℝ) ^ 2
    |excess n β p t w - locPressureRef n B t w| ≤ C' * locPressureErr E w B ∨
      ∃ h : ℕ, 1 ≤ h ∧ 3 + h ≤ h * (t / h) ∧ 3 + h ≤ h * (w / h) ∧
        ((h : ℝ) / w) ^ 2 ≤ C' * locPressureErr E w B ∧
        ∀ (t' w' : ℕ) [NeZero t'] [NeZero w'], 3 ≤ t' → 3 ≤ w' → h ∣ t' → h ∣ w' →
          |(t' : ℝ) - t| ≤ 2 * h → |(w' : ℝ) - w| ≤ 2 * h →
          |excess n β p t' w' - locPressureRef n B t' w'| ≤ C' * locPressureErr E w B := by
  let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
  let q := B ^ (1 / 4 : ℝ)
  have hL₂ : 2 ≤ L := by omega
  have hLp : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hKp : 0 < K := by linarith
  have hB1 : 1 ≤ B := by linarith [large.four_le]
  have hlarge := (le_div_iff₀ hLp).2 large.mesh
  have hql : (L : ℝ) ≤ q := by
    exact (le_mul_of_one_le_left hLp.le (by linarith : 1 ≤ 32 * K)).trans large.mesh
  obtain ⟨i, hu, huq, hui⟩ := exists_depth (w := (w : ℝ)) hL₂
    (by exact_mod_cast (show 1 ≤ w by omega)) hql
  let u := (w : ℝ) / (L : ℝ) ^ i
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hu1 : i ≠ 0 → q / L < u := fun hi => hui.resolve_left hi
  have hpow : (L : ℝ) ^ i ≤ w := by
    have h := (le_div_iff₀ (pow_pos hLp i)).1 hu
    simpa using h
  have hH' : (2 * π)⁻¹ ≤ H := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have hi := depth_le_top hn hL₂ hH' large.h_le hB hpow
  have hstrength := strength i hi
  have hR := remaining_change hn hB hstrength.2.1 hB1 hpow
  have hlog : log u ≤ log B := log_le_log hu₀ (huq.trans (quarter_le hB1))
  have hl : 1 ≤ log B := by
    have h := log_le_log (exp_pos 2) large.exp_le
    rw [log_exp] at h
    linarith
  have hgap : |b i - B| ≤ (M + n) * log B := by
    calc
      _ ≤ |b i - R i| + |R i - B| := abs_sub_le _ _ _
      _ ≤ M + ((n : ℝ) - 2) * log B := by
        rw [abs_of_nonneg (sub_nonneg.mpr hR.1)]
        exact add_le_add hstrength.2.2 (hR.2.trans
          (mul_le_mul_of_nonneg_left hlog (by
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn
            linarith)))
      _ ≤ _ := by nlinarith [mul_nonneg hM (show 0 ≤ log B - 1 by linarith)]
  have hM' : 0 ≤ M + (n : ℝ) := by positivity
  have hb := strength_comparable hB1 hl hM' hgap large.strength
  obtain ⟨_, hlb, _⟩ := scale_log_bounds large.exp_le hb
  have hpin := pin_side_limit large.exp_le hK hb large.pin
  have hb0 : b₀ ≤ b i := by linarith [large.b₀_le, hb.1]
  have his := inverse_side (A := E) (L := L) (i := i) hB1 hL₂
    (by exact_mod_cast NeZero.pos w) hu₀ (by intro h; simp [u, h]) hu1
  dsimp only
  apply mesh_of_estimate hL₂ ht hw hB1 hK (by positivity) hbare hasp hu rfl hu1 hlarge
  intro T W _ _ hT hW hlegal hTb hWb
  have haspect := aspect_of_comparable hK hu₀ hTb hWb
  have hsize : (max T W : ℝ) ≤ sqrt (b i) * log (b i) ^ (-12 : ℤ) := by
    exact (max_le (hTb.2.trans (mul_le_mul_of_nonneg_left huq (by positivity)))
      (hWb.2.trans (mul_le_mul_of_nonneg_left huq (by positivity)))).trans hpin
  have hadm : i = 0 ∨ ∀ k ≤ i, CL * s.M k ≤ (L : ℝ) ^ (i - k) * T ∧
      CL * s.M k ≤ (L : ℝ) ^ (i - k) * W := by
    by_cases hi₀ : i = 0
    · exact Or.inl hi₀
    right
    have hlow : 17 * CL * log B ^ 2 ≤ u / (2 * K) := by
      apply (le_div_iff₀ (show 0 < 2 * K by positivity)).2
      have h' : 17 * CL * log B ^ 2 * (2 * K) ≤ q / L := by
        apply (le_div_iff₀ hLp).2
        convert large.width using 1; ring
      exact h'.trans (hu1 hi₀).le
    intro k hk
    have hm := cutoff_width (s := s) hn hL hH hi hk large.four_le hl
      large.gamma_le hb.2 hstrength.1
    have hmul : CL * s.M k ≤ (L : ℝ) ^ (i - k) * (17 * CL * log B ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hm hCL.le
      convert h using 1; ring
    exact ⟨hmul.trans (mul_le_mul_of_nonneg_left (hlow.trans hTb.1) (by positivity)),
      hmul.trans (mul_le_mul_of_nonneg_left (hlow.trans hWb.1) (by positivity))⟩
  have h := run.estimate i hi hb0 hlb T W hT hW hlegal haspect hsize hadm
  exact reference_rate hE large.exp_le hK hM' hC hu₀ huq hb hgap hTb hWb his h

end SigmaModel.LocPressureNodes
