module

public import SigmaModel.Proofs.FieldLimit.Split.RadialTransfer
public import SigmaModel.Proofs.FieldLimit.Split.AverageMoment
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Proofs.Mob.Closeness.Scales

/-! The parent-child chord bound at L7922 from the normalized mean estimates
and the nested microscopic means of L5261. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldSplit

open MobTrialGradientProof

/-- The planar child index agrees with the lifted offset in the microscopic cell. -/
theorem child_corner {R d L : ℕ} (z : Lattice) (a : Fin 2 → Fin L) :
    fieldCorner R R d (Bg.Cell.childIndex z a) =
      cellCorner (s := d) (fieldCorner R R (d*L) z) (a 0, a 1) := by
  ext <;> simp [fieldCorner, Bg.reduceSite, Bg.Cell.childIndex, cellCorner,
    CostTuples.childSquareCorner, CostTuples.squareCorner] <;> ring

/-- A single child's mean lies within O(b⁻¹/²) of the parent direction.
Here b is the child's remaining stiffness, and the normalized radial errors
of all children and of the parent are bounded by D/b. -/
theorem child_moment {n R d L : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hd : 0 < d) (hL : 0 < L) (hfit : d * L ≤ R)
    {β b b' D G : ℝ} (hβ : 0 < β) (hb' : 1 ≤ b') (hbb : b' ≤ b)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hgap : b - b' ≤ G)
    (p : ℝ≥0) (hp : 1 ≤ p)
    (hchild : ∀ a : Site R R, SpinLpLe (torusLaw β R R n) p
      (fun q => mobMean (mobAmplitude n β b) (square a d) q - meanDir q (square a d))
      (D / b))
    (hparent : ∀ a : Site R R, SpinLpLe (torusLaw β R R n) p
      (fun q => mobMean (mobAmplitude n β b') (square a (d*L)) q -
        meanDir q (square a (d*L))) (D / b))
    (a : Site R R) (o : MobOffset L) :
    SpinLpLe (torusLaw β R R n) p
      (fun q => mobMean (mobAmplitude n β b) (square (cellCorner (s := d) a o) d) q -
        meanDir q (square a (d*L))) ((D + (L : ℝ)^2 * Real.sqrt (6*(D+G))) / Real.sqrt b) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let : NeZero L := ⟨hL.ne'⟩
  let x (o : MobOffset L) (q : Config (Site R R) n) :=
    mobMean (mobAmplitude n β b) (square (cellCorner (s := d) a o) d) q
  let u (o : MobOffset L) (q : Config (Site R R) n) :=
    meanDir q (square (cellCorner (s := d) a o) d)
  let z (q : Config (Site R R) n) :=
    mobMean (mobAmplitude n β b') (square a (d*L)) q
  let v (q : Config (Site R R) n) := meanDir q (square a (d*L))
  let ρ := mobAmplitude n β b' / mobAmplitude n β b
  let M := (D+G)/b
  have hb : 0 < b := by linarith
  have hbpos : 0 < b' := by linarith
  have ha : 0 < mobAmplitude n β b := by unfold mobAmplitude spinAmplitude; positivity
  have ha' : 0 < mobAmplitude n β b' := by unfold mobAmplitude spinAmplitude; positivity
  have hρ := MobClose.amplitude_ratio hn hbpos hbb hβ
  have hρ₁ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₂ : ρ ≤ 1 := hρ.2
  have hρ₃ : |ρ - 1| ≤ M := by
    rw [abs_of_nonpos (sub_nonpos.mpr hρ₂)]
    have h := hρ.1
    change b'/b ≤ ρ at h
    calc
      _ ≤ 1 - b'/b := by linarith
      _ = (b-b')/b := by field_simp
      _ ≤ M := by dsimp [M]; gcongr; linarith
  have hu : ∀ i, StronglyMeasurable (u i) :=
    fun i => (MassLocalDirection.measurable_mean _).stronglyMeasurable
  have hv : StronglyMeasurable v := (MassLocalDirection.measurable_mean _).stronglyMeasurable
  have hQ : (square a (d*L)).Nonempty := by
    rw [← Finset.card_pos, CostTuples.square_card _ hfit]
    positivity
  have hunit : ∀ᵐ q ∂μ, ‖v q‖ = 1 := by
    filter_upwards [MeanSpinNonzero.proof n (by omega) β R (square a (d*L)) hQ] with q hq
    exact hq.2
  have hnest (q : Config (Site R R) n) : average (fun i => x i q) = ρ • z q :=
    nested_mean a hd hL hfit ha ha' q
  have hx : ∀ i, SpinLpLe μ p (u i - x i) M := by
    intro i
    have h : SpinLpLe μ p (x i - u i) (D / b) := hchild (cellCorner (s := d) a i)
    exact (by simpa only [neg_sub] using h.neg : SpinLpLe μ p (u i - x i) (D / b)).mono
      (by dsimp [M]; gcongr; linarith)
  have hz : SpinLpLe μ p (z-v) M :=
    (hparent a).mono (by dsimp [M]; gcongr; linarith)
  have havg := nested_chord_moment hp u x v z hρ₁ hρ₂
    (show 0 ≤ M by positivity) (fun i q => meanDir_norm_le q _)
    (fun q => meanDir_norm_le q _) hunit hu hv hnest hx hz hρ₃
  have hsingle : SpinLpLe μ p (u o - v) ((L : ℝ)^2 * Real.sqrt (6*M)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two, Nat.cast_pow] using
      single_chord_moment hu hv havg o
  have hxu : SpinLpLe μ p (x o - u o) (D / b) :=
    hchild (cellCorner (s := d) a o)
  have h := hxu.add hp hsingle (by positivity) (by positivity)
  have he : x o - v = (x o - u o) + (u o - v) := by abel
  rw [← he] at h
  refine h.mono ?_
  have hsqrt : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsqrtle : Real.sqrt b ≤ b := (Real.sqrt_le_iff).2 ⟨hb.le, by nlinarith⟩
  have hterm : Real.sqrt (6*M) = Real.sqrt (6*(D+G)) / Real.sqrt b := by
    dsimp [M]
    rw [← Real.sqrt_div (by positivity : 0 ≤ 6*(D+G)), mul_div_assoc]
  rw [hterm, add_div, mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_left hD hsqrt hsqrtle) le_rfl

end SigmaModel.FieldSplit
