module

public import SigmaModel.Proofs.Mob.Closeness.Local
public import SigmaModel.Proofs.Mob.Closeness.Scales
public import SigmaModel.Proofs.Mob.Nested.Mean
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms

/-! Microscopic cell identities and the local error of L5291–L5305. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.MobClose

open MobTelescope

noncomputable section

variable {n L t w j : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c β : ℝ} {B : ℕ → ℝ}

theorem direction_zero (a : Site t w) (q : Config (Site t w) n) :
    cellY (L := L) ρ c B 0 a q = cellE L 0 a q := by
  rw [cellY, mobDirection, dite_eq_left rfl, cellE]
  have h : (Finset.univ : Finset (MobOffset (L ^ 0))) =
      {(Fin.ofNat (L ^ 0) 0, Fin.ofNat (L ^ 0) 0)} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have : Subsingleton (MobOffset (L ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [meanDir, h, Finset.sum_singleton]
  simp [ambient]

/-- Express the radial error as the exact difference from the same parent cell mean. -/
theorem radial_identity (D : CellData n L t w ρ c B j)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (hβ : 0 < β) (a : Site t w)
    (u : ℝ) (q : Config (Site t w) n) :
    let k := costNextLevel B i
    let X := fun a' => mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q
    mobAverage a (L ^ k) (L ^ (i - k)) (fun a' => meanDir q (square a' (L ^ k)) - u • X a') =
      cellV (L := L) B i a q -
        (u * (mobAmplitude n β (B i) / mobAmplitude n β (B k))) •
          mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q := by
  dsimp only
  let k := costNextLevel B i
  have hk := (next_lt B hi0).le
  have hki := hk.trans hi
  have hup : 0 < mobAmplitude n β (B k) := by
    unfold mobAmplitude spinAmplitude
    exact Real.rpow_pos_of_pos (div_pos (by linarith [(D.scale k hki).1]) hβ) _
  have hvp : 0 < mobAmplitude n β (B i) := by
    unfold mobAmplitude spinAmplitude
    exact Real.rpow_pos_of_pos (div_pos (by linarith [(D.scale i hi).1]) hβ) _
  have hf : L ^ k * L ^ (i - k) = L ^ i := level_factor hk
  have ht := (D.width i hi).1
  have hw := (D.width i hi).2
  have hnest := MobMeanNested.proof n t w (L ^ k) (L ^ (i - k)) (Nat.pow_pos (NeZero.pos L))
    (Nat.pow_pos (NeZero.pos L)) (Or.inr (by rwa [hf])) (Or.inr (by rwa [hf])) a
    _ _ hup hvp q
  rw [hf] at hnest
  rw [cellV_average hi0]
  simp_rw [cellE, lifted_dir _ _ (D.width k hki).1 (D.width k hki).2]
  unfold mobAverage at hnest ⊢
  rw [Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum, smul_comm _ u, hnest, smul_smul]
  simp only [offset_card, Nat.cast_pow, childCorner, k]

theorem radial_zero (D : CellData n L t w ρ c B j)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (hk0 : costNextLevel B i = 0)
    (hβ : 0 < β) (hB0 : B 0 = β) (a : Site t w) (q : Config (Site t w) n) :
    cellV (L := L) B i a q -
      (1 * (mobAmplitude n β (B i) / mobAmplitude n β (B (costNextLevel B i)))) •
        mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q = 0 := by
  rw [← radial_identity D hi hi0 hβ a 1 q]
  dsimp only
  rw [hk0, hB0, pow_zero]
  have h (a' : Site t w) : meanDir q (square a' 1) -
      (1 : ℝ) • mobMean (mobAmplitude n β β) (square a' 1) q = 0 := by
    simp [meanDir, mobMean, mobAmplitude, spinAmplitude, div_self hβ.ne', square]
  unfold mobAverage
  simp only [h, Finset.sum_const_zero, smul_zero]

/-- Apply the global derivative bound to the difference of two random inputs. -/
theorem normalize_difference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hρ : IsMobMollifier ρ) {b : ℝ} (hc : 0 < c) (hb : 1 < b)
    (hs : 3 * c * mobEpsilon b < 1 / 2) (x y : Ω → Amb n)
    (hx : Measurable x) (hy : Measurable y) (p : ℝ≥0∞) :
    eLpNorm (fun q => mobNormalize ρ c b (x q) - mobNormalize ρ c b (y q)) p μ ≤
      ENNReal.ofReal (1 - 3 * c * mobEpsilon b)⁻¹ * eLpNorm (x - y) p μ := by
  let K := (1 - 3 * c * mobEpsilon b)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (by linarith)
  have hn := (MobNormalizer.proof.2 n ρ hρ c b hc hb hs).1.continuous.measurable
  calc
    _ ≤ eLpNorm (K • (x - y)) p μ := by
      apply eLpNorm_mono ((hn.comp hx).sub (hn.comp hy)).aestronglyMeasurable
      intro q
      rw [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg hK]
      exact normalize_lipschitz hρ hc hb hs _ _
    _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hK]

/-- The recursion propagates its child discrepancy with the actual Lipschitz constant. -/
theorem recursion_step (D : CellData n L t w ρ c B j)
    {μ : Measure (Config (Site t w) n)} {p : ℝ} (hp : 1 ≤ p)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w) (K F : ℝ≥0∞)
    (hchild : ∀ a', eLpNorm (fun q => cellY (L := L) ρ c B (costNextLevel B i) a' q -
      cellE L (costNextLevel B i) a' q) (ENNReal.ofReal p) μ ≤ K)
    (hlocal : eLpNorm (fun q => mobNormalize ρ c (B i) (cellV (L := L) B i a q) -
      cellE L i a q) (ENNReal.ofReal p) μ ≤ F) :
    eLpNorm (fun q => cellY (L := L) ρ c B i a q - cellE L i a q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 - 3 * c * mobEpsilon (B i))⁻¹ * K + F := by
  let z := cellZ (n := n) (L := L) ρ c B i a
  let v := cellV (n := n) (L := L) B i a
  let f := fun q => mobNormalize ρ c (B i) (z q) - mobNormalize ρ c (B i) (v q)
  let g := fun q => mobNormalize ρ c (B i) (v q) - cellE L i a q
  have heq : (fun q => cellY (L := L) ρ c B i a q - cellE L i a q) = f + g := by
    funext q
    rw [cellY_normalize hi0]
    change _ = (mobNormalize ρ c (B i) (z q) - mobNormalize ρ c (B i) (v q)) +
      (mobNormalize ρ c (B i) (v q) - cellE L i a q)
    abel
  rw [heq]
  have h₁ := normalize_difference D.mollifier D.cutoff (D.scale i hi).1 (D.scale i hi).2
    z v (cellZ_measurable D hi hi0 a) (cellV_measurable hi0 a) (ENNReal.ofReal p)
    (μ := μ)
  have h₂ := cellZ_moment hi0 a hp K hchild (μ := μ)
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ bot_le)) hlocal

end
end SigmaModel.MobClose
