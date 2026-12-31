module

public import SigmaModel.Proofs.Mob.Closeness.Cells

/-! The power barrier for the direction recursion, L5303–L5307. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.MobClose

open MobTelescope

noncomputable section

variable {n L t w j : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c β : ℝ} {B : ℕ → ℝ}

theorem local_bound (D : CellData n L t w ρ c B j)
    {μ : Measure (Config (Site t w) n)} {p : ℝ} (hp : 1 ≤ p)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w) (hβ : 0 < β)
    (R : ℕ) {v CM CR : ℝ} (hCM : 0 ≤ CM) (hCR : 0 ≤ CR)
    (hv : 1 - c * mobEpsilon (B i) ≤ v)
    (hmean : eLpNorm (fun q => mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q -
        meanDir q (square a (L ^ i))) (ENNReal.ofReal (p * (3 * (R + 1 : ℝ)))) μ ≤
      ENNReal.ofReal (CM / B i))
    (hrad : eLpNorm (fun q => cellV (L := L) B i a q -
      v • mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (CR * (B i)⁻¹ ^ (R + 1))) :
    eLpNorm (fun q => mobNormalize ρ c (B i) (cellV (L := L) B i a q) -
      cellE L i a q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * CR + 2 * (CM / c) ^ (3 * (R + 1 : ℝ))) * (B i)⁻¹ ^ (R + 1)) := by
  let b := B i
  have hb : 1 < b := (D.scale i hi).1
  have hc := D.cutoff
  have hb0 : 0 < b := by linarith
  have hs := (D.scale i hi).2
  let X := fun q : Config (Site t w) n => mobMean (mobAmplitude n β b) (square a (L ^ i)) q
  have hX : Measurable X := MobMeanProof.measurable_mobMean _ _
  have hZ : 0 < mobAmplitude n β b := by
    unfold mobAmplitude spinAmplitude
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hβ) _
  have he (q : Config (Site t w) n) : cellE L i a q = ‖X q‖⁻¹ • X q := by
    rw [cellE, lifted_dir a q (D.width i hi).1 (D.width i hi).2]
    exact MobMeanProof.dir_eq_normalized_mean hZ _ _
  have hmean' : eLpNorm (fun q => X q - ‖X q‖⁻¹ • X q)
      (ENNReal.ofReal (p * (3 * (R + 1 : ℝ)))) μ ≤ ENNReal.ofReal (CM / b) := by
    have hdir (q : Config (Site t w) n) : ‖X q‖⁻¹ • X q = meanDir q (square a (L ^ i)) :=
      (MobMeanProof.dir_eq_normalized_mean hZ _ _).symm
    simp_rw [hdir]
    exact hmean
  let V := cellV (n := n) (L := L) B i a
  let f := fun q => mobNormalize ρ c b (V q) - mobNormalize ρ c b (v • X q)
  let g := fun q => mobNormalize ρ c b (v • X q) - ‖X q‖⁻¹ • X q
  have heq : (fun q => mobNormalize ρ c b (V q) - cellE L i a q) = f + g := by
    funext q
    rw [he]
    change _ = (mobNormalize ρ c b (V q) - mobNormalize ρ c b (v • X q)) +
      (mobNormalize ρ c b (v • X q) - ‖X q‖⁻¹ • X q)
    abel
  have hK : (1 - 3 * c * mobEpsilon b)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - 3 * c * mobEpsilon b)]
    linarith
  have h₁ : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * CR * b⁻¹ ^ (R + 1)) := by
    have ht := normalize_difference D.mollifier D.cutoff hb hs V (fun q => v • X q)
      (cellV_measurable hi0 a) ((measurable_const (a := v)).smul hX) (ENNReal.ofReal p)
      (μ := μ)
    refine ht.trans ?_
    calc
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (CR * b⁻¹ ^ (R + 1)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hK) hrad
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
  have h₂ := normalize_radial_moment D.mollifier D.cutoff hb hs hv
    (show 0 < 3 * (R + 1 : ℝ) by positivity) (by linarith : 0 ≤ p)
    (div_nonneg hCM (by linarith : 0 ≤ b)) X hX hmean'
  have h₂' : eLpNorm g (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * (CM / c) ^ (3 * (R + 1 : ℝ))) * b⁻¹ ^ (R + 1)) :=
    h₂.trans (ENNReal.ofReal_le_ofReal (length_power hb.le D.cutoff hCM R))
  change eLpNorm (fun q => mobNormalize ρ c b (V q) - cellE L i a q) _ μ ≤ _
  rw [heq]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans
    ((add_le_add h₁ h₂').trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The terminal singleton has zero error. Full selected steps gain enough inverse
stiffness to absorb both the Lipschitz factor and a local error of one higher order. -/
theorem recursion_bound (D : CellData n L t w ρ c B j)
    {μ : Measure (Config (Site t w) n)} {p : ℝ} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : 0 < γ) (R : ℕ) (hR : 6 * c + 2 ≤ R * γ)
    (hgap : ∀ i k, i ≤ k → k ≤ j → γ * (k - i : ℕ) ≤ B i - B k)
    (F : ℝ) (hF : 0 ≤ F)
    (hlocal : ∀ i ≤ j, i ≠ 0 → ∀ a : Site t w,
      eLpNorm (fun q => mobNormalize ρ c (B i) (cellV (L := L) B i a q) -
        cellE L i a q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (F * (B i)⁻¹ ^ (R + 1))) :
    ∀ i ≤ j, ∀ a : Site t w,
      eLpNorm (fun q => cellY (L := L) ρ c B i a q - cellE L i a q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * F * (B i)⁻¹ ^ R) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi a
    by_cases hi0 : i = 0
    · subst i
      simp only [direction_zero, sub_self]
      change eLpNorm (0 : Config (Site t w) n → Amb n) _ μ ≤ _
      simp
    let k := costNextLevel B i
    have hk := next_lt B hi0
    have hb := (D.scale i hi).1
    have hb0 : 0 < B i := by linarith
    have he := epsilon_pos (show 0 < B i by linarith)
    have hE := inv_le_epsilon hb.le
    have hlocal' : F * (B i)⁻¹ ^ (R + 1) ≤
        2 * F * (mobEpsilon (B i) / 2) * (B i)⁻¹ ^ R := by
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hE
        (show 0 ≤ F * (B i)⁻¹ ^ R by positivity)]
    by_cases hk0 : k = 0
    · have hz (a' : Site t w) : eLpNorm (fun q => cellY (L := L) ρ c B k a' q -
          cellE L k a' q) (ENNReal.ofReal p) μ ≤ 0 := by
        rw [hk0]
        simp only [direction_zero, sub_self]
        change eLpNorm (0 : Config (Site t w) n → Amb n) _ μ ≤ 0
        simp
      have ht := recursion_step D hp hi hi0 a 0 (ENNReal.ofReal (F * (B i)⁻¹ ^ (R + 1)))
        hz (hlocal i hi hi0 a)
      simp only [mul_zero, zero_add] at ht
      refine ht.trans (ENNReal.ofReal_le_ofReal (hlocal'.trans ?_))
      have hE1 := epsilon_le_one hb.le
      nlinarith only [mul_le_mul_of_nonneg_right (show mobEpsilon (B i) / 2 ≤ 1 by linarith)
        (show 0 ≤ 2 * F * (B i)⁻¹ ^ R by positivity)]
    · have ht := recursion_step D hp hi hi0 a
        (ENNReal.ofReal (2 * F * (B k)⁻¹ ^ R))
        (ENNReal.ofReal (F * (B i)⁻¹ ^ (R + 1)))
        (ih k hk (hk.le.trans hi)) (hlocal i hi hi0 a)
      refine ht.trans ?_
      have hK : 0 ≤ (1 - 3 * c * mobEpsilon (B i))⁻¹ :=
        inv_nonneg.mpr (by linarith [(D.scale i hi).2])
      have hbk : 0 < B k := by linarith [(D.scale k (hk.le.trans hi)).1]
      rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hspace := hgap k i hk.le hi
      have hfull := gap_full (B := B) hk0
      have hbg : B i + γ * B i ^ (2 / 3 : ℝ) ≤ B k := by
        linarith only [hspace, mul_le_mul_of_nonneg_left hfull hγ.le]
      have hbar := barrier hb.le D.cutoff hγ (D.scale i hi).2 hbg hR
      have hbar' := mul_le_mul_of_nonneg_left hbar (show 0 ≤ 2 * F by positivity)
      nlinarith only [hbar', hlocal']

end
end SigmaModel.MobClose
