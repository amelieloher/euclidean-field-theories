module

public import SigmaModel.Defs.Spin.Window
import SigmaModel.Proofs.Spin.Cutoff.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Output-window scales for SpinOutputRegular

Paper 1, L3322 and L5201–L5218. Paths in the lifted square bound the
displacement from the pole before it is rescaled by the noise.
-/

public section

open Filter

namespace SigmaModel.SpinOutput

private theorem interval_bound {E : Type*} [NormedAddCommGroup E] (f : ℤ → E)
    {a b x y : ℤ} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    {D : ℝ} (h : ∀ k, a ≤ k → k + 1 ≤ b → ‖f (k + 1) - f k‖ ≤ D) :
    ‖f y - f x‖ ≤ D * |(y : ℝ) - x| := by
  have forward (u v : ℤ) (hau : a ≤ u) (huv : u ≤ v) :
      v ≤ b → ‖f v - f u‖ ≤ D * ((v : ℝ) - u) := by
    induction v, huv using Int.leInduction with
    | base => simp
    | succ k huk ih =>
      intro hk
      calc
        _ ≤ ‖f (k + 1) - f k‖ + ‖f k - f u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D + D * ((k : ℝ) - u) := add_le_add (h k (hau.trans huk) hk) (ih (by omega))
        _ = _ := by push_cast; ring
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy))]
    exact forward x y hx.1 hxy hy.2
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hyx)), neg_sub, norm_sub_rev]
    exact forward y x hy.1 hyx hx.2

/-- The two coordinate segments from the centre each use at most the radius in bonds. -/
theorem output_chord {o : Lattice} {r n : ℕ} {b : ℝ}
    (q : Config (spinWindow o r) n) (hq : spinGood b 3 q) (x : spinWindow o r) :
    ‖(q x : Amb n) - q ⟨o, spinWindow_centre o r⟩‖ ≤
      2 * r * (3 * spinNoise b * Real.log b ^ 2) := by
  classical
  let y : spinWindow o r := ⟨o, spinWindow_centre o r⟩
  let e (z : Lattice) : Amb n := if hz : z ∈ spinWindow o r then q ⟨z, hz⟩ else q y
  let D := 3 * spinNoise b * Real.log b ^ 2
  have hD : 0 ≤ D := by
    dsimp only [D, spinNoise]
    positivity
  have he (z : spinWindow o r) : e z = q z := dite_eq_left z.2
  have hstep (z : Lattice) (i : Fin 2) (hz : z ∈ spinWindow o r)
      (hz' : z + unitStep i ∈ spinWindow o r) : ‖e (z + unitStep i) - e z‖ ≤ D := by
    rw [show e z = q ⟨z, hz⟩ from dite_eq_left hz,
      show e (z + unitStep i) = q ⟨_, hz'⟩ from dite_eq_left hz']
    exact hq ⟨⟨z, hz⟩, ⟨_, hz'⟩⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
  have hline (z : spinWindow o r) (i : Fin 2) (u : ℤ)
      (hu : o i - (r : ℤ) ≤ u ∧ u ≤ o i + r) :
      ‖e (Function.update z.1 i u) - e z‖ ≤ D * |(u : ℝ) - z.1 i| := by
    have hmem (k : ℤ) (hk₀ : o i - (r : ℤ) ≤ k) (hk₁ : k ≤ o i + r) :
        Function.update z.1 i k ∈ spinWindow o r := by
      simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      by_cases hij : j = i
      · subst j
        simpa using And.intro hk₀ hk₁
      · simpa only [Function.update_of_ne hij] using SpinCutoffBounds.window_coordinate z j
    have hadd (k : ℤ) :
        Function.update z.1 i (k + 1) = Function.update z.1 i k + unitStep i := by
      funext j
      by_cases hij : j = i
      · subst j
        simp [unitStep]
      · simp [unitStep, hij]
    simpa only [Function.update_eq_self] using
      interval_bound (fun k => e (Function.update z.1 i k))
        (SpinCutoffBounds.window_coordinate z i) hu (fun k hk₀ hk₁ => by
          rw [hadd]
          exact hstep _ _ (hmem k hk₀ (by omega)) (hadd k ▸ hmem (k + 1) (by omega) hk₁))
  let z : spinWindow o r := ⟨Function.update o 0 (x.1 0), by
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i
    · simpa using SpinCutoffBounds.window_coordinate x 0
    · simp⟩
  have hx : Function.update z.1 1 (x.1 1) = x.1 := by
    funext i
    fin_cases i <;> simp [z]
  have h₀ := hline y 0 (x.1 0) (SpinCutoffBounds.window_coordinate x 0)
  have h₁ := hline z 1 (x.1 1) (SpinCutoffBounds.window_coordinate x 1)
  change ‖e z - e y‖ ≤ D * |(x.1 0 : ℝ) - o 0| at h₀
  rw [hx] at h₁
  have hz1 : z.1 1 = o 1 := by simp [z]
  rw [hz1] at h₁
  have hbound (i : Fin 2) : |(x.1 i : ℝ) - o i| ≤ r := by
    have h := SpinCutoffBounds.window_coordinate x i
    have hl : (o i : ℝ) - r ≤ x.1 i := by exact_mod_cast h.1
    have hu : (x.1 i : ℝ) ≤ o i + r := by exact_mod_cast h.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← he x, ← he y]
  calc
    _ ≤ ‖e x - e z‖ + ‖e z - e y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * |(x.1 1 : ℝ) - o 1| + D * |(x.1 0 : ℝ) - o 0| := add_le_add h₁ h₀
    _ ≤ D * r + D * r := add_le_add
      (mul_le_mul_of_nonneg_left (hbound 1) hD) (mul_le_mul_of_nonneg_left (hbound 0) hD)
    _ = _ := by ring

/-- A fixed power of the chart scale is uniformly small after multiplication by the noise. -/
theorem noise_small (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 0 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      spinNoise b * σ ^ m ≤ ε := by
  have hη : 0 < ε / 4 ^ m := by positivity
  have H := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).bound hη
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (H.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max 2 B, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hu
  obtain ⟨h, hl⟩ := hB b ((le_max_right _ _).trans hb)
  have hb₁ : 0 < b := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hb)
  have hl₀ : 0 ≤ Real.log b := zero_le_one.trans hl
  have hp : Real.log b ^ m ≤ (ε / 4 ^ m) * Real.sqrt b := by
    simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg hl₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hb₁.le _)] using h
  have hσ' : σ ≤ 4 * Real.log b := by linarith
  have hp' := (pow_le_pow_left₀ hσ hσ' m).trans
    (show (4 * Real.log b) ^ m ≤ ε * Real.sqrt b from by
      rw [mul_pow]
      calc
        _ ≤ 4 ^ m * (ε / 4 ^ m * Real.sqrt b) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by field_simp)
  rw [spinNoise, inv_mul_eq_div]
  exact (div_le_iff₀ (Real.sqrt_pos_of_pos hb₁)).2 hp'

/-- Comparison of the input and output scales for bounded differences of strengths. -/
theorem strength_comparison (a K : ℝ) :
    ∃ (J b₀ : ℝ), 1 ≤ J ∧ 1 < b₀ ∧
      ∀ (b b' σ : ℝ), b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K → 1 + Real.log b / 2 ≤ σ →
        1 ≤ σ ∧ 1 ≤ Real.log b' ∧ Real.log b' ≤ 4 * σ ∧
        spinNoise b' ≤ 2 * spinNoise b ∧ (spinNoise b')⁻¹ ≤ 2 * (spinNoise b)⁻¹ ∧
        (spinOutputRadius a b' : ℝ) ≤ J * σ ^ 10 := by
  let J := 1 + (⌈a / 2⌉₊ : ℝ) * (4 ^ 10 + 1)
  let b₀ := max (max 2 (Real.exp 1)) K
  have hb₀ : 1 < b₀ := (by norm_num : (1 : ℝ) < 2).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨J, b₀, by dsimp only [J]; exact le_add_of_nonneg_right (by positivity), hb₀, ?_⟩
  intro b b' σ hb hb' hab hσ
  have hb2 : 2 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb'2 : 2 ≤ b' := ((le_max_left _ _).trans (le_max_left _ _)).trans hb'
  have hpos : 0 < b := by linarith
  have hpos' : 0 < b' := by linarith
  have hlo : 1 ≤ Real.log b' := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_left _ _)).trans hb')
  have hbK : K ≤ b := (le_max_right _ _).trans hb
  have hb'K : K ≤ b' := (le_max_right _ _).trans hb'
  have hb1 : b ≤ 2 * b' := by linarith only [(abs_le.mp hab).1, hb'K]
  have hb'1 : b' ≤ 2 * b := by linarith only [(abs_le.mp hab).2, hbK]
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg (by linarith : 1 ≤ b)]
  have hlog : Real.log b' ≤ 4 * σ := by
    calc
      _ ≤ Real.log (b ^ 2) := Real.log_le_log hpos' (by nlinarith only [hb2, hb'1])
      _ = 2 * Real.log b := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  have hs := Real.sq_sqrt hpos.le
  have hs' := Real.sq_sqrt hpos'.le
  have hg : spinNoise b' ≤ 2 * spinNoise b := by
    unfold spinNoise
    rw [← div_eq_mul_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos_of_pos hpos') (Real.sqrt_pos_of_pos hpos)).2
    nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg b']
  have hg' : (spinNoise b')⁻¹ ≤ 2 * (spinNoise b)⁻¹ := by
    simp only [spinNoise, inv_inv]
    nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg b']
  refine ⟨hσ₁, hlo, hlog, hg, hg', ?_⟩
  have hceil : (spinRadius 1 b' : ℝ) ≤ (4 ^ 10 + 1) * σ ^ 10 := by
    rw [spinRadius, one_mul, Nat.ceil_natCast]
    have hc := Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ Real.log b') 10)
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log b') hlog 10
    rw [mul_pow] at hp
    have hσpow := one_le_pow₀ hσ₁ (n := 10)
    nlinarith
  rw [spinOutputRadius, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)).trans
    (by
      calc
        _ ≤ σ ^ 10 + (⌈a / 2⌉₊ : ℝ) * ((4 ^ 10 + 1) * σ ^ 10) :=
          le_add_of_nonneg_left (by positivity)
        _ = _ := by dsimp only [J]; ring)

/-- The number of internal bonds is at most the square of the number of sites. -/
theorem output_bonds_card (o : Lattice) (r : ℕ) :
    (spinBonds (spinWindow o r)).card ≤ ((2 * r + 1) ^ 2) ^ 2 := by
  have h := Finset.card_le_univ (spinBonds (spinWindow o r))
  have hcard : Fintype.card (spinWindow o r) = (2 * r + 1) ^ 2 := by
    rw [Fintype.card_coe, spinWindow, Fintype.card_piFinset]
    have hn (i : Fin 2) : (Finset.Icc (o i - (r : ℤ)) (o i + r)).card = 2 * r + 1 := by
      rw [Int.card_Icc]
      omega
    simp only [hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa only [Fintype.card_prod, hcard, pow_two] using h

end SigmaModel.SpinOutput
