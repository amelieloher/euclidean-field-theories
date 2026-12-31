module

public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Mob.TrialGradient.Direction
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! # FieldValueApprox (L7951)

Terminal cell moment and period transfer for the actual smooth direction.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueProof

private theorem mobMean_cell {n R d : ℕ} (a : Site R R) (hd : d ≤ R) (c : ℝ)
    (q : Config (Site R R) n) :
    mobMean c (square a d) q = mobMean c Finset.univ (mobCellSpins (s := d) a q) := by
  unfold mobMean
  rw [CostTuples.square_card a hd, MobNested.square_sum a (Or.inr hd) (Or.inr hd)]
  simp [mobCellSpins, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- A uniform comparison of the mean and smoothed direction in the cell law,
including the error from changing the amplitude. -/
private theorem scaled_cell {Ω : Type} [MeasurableSpace Ω] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {u v e : Ω → E}
    {A B a s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hu : SpinLpLe μ p (u - e) A) (hv : SpinLpLe μ p (v - e) B)
    (he : StronglyMeasurable e) (hen : ∀ q, ‖e q‖ ≤ 1) :
    SpinLpLe μ p (a • u - s • v) (a * A + s * B + |a - s|) := by
  have h1 : SpinLpLe μ p (a • (u - e)) (a * A) := by
    simpa only [abs_of_nonneg ha] using hu.smul a
  have h2 : SpinLpLe μ p (s • (v - e)) (s * B) := by
    simpa only [abs_of_nonneg hs] using hv.smul s
  have h3 := (SpinLpLe.uniform (μ := μ) (p := p) he hen).smul (a - s)
  have h := (h1.sub hp h2 (by positivity) (by positivity)).add hp h3
    (by positivity) (by positivity)
  convert h using 1
  · funext q
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub, sub_smul]
    abel
  · ring

/-- The terminal norm estimate transfers as a scalar test of the lifted cell. -/
theorem terminal_cell_transfer {n L R P k : ℕ} [NeZero L] [NeZero R] [NeZero P]
    (hn : 3 ≤ n) (hL : 2 ≤ L) {β p Ct Cm Cd a : ℝ}
    (hp : 2 ≤ p) (hCt : 0 ≤ Ct) (hCm : 0 ≤ Cm) (hCd : 0 ≤ Cd) (ha : 0 ≤ a)
    (ρ : ℝ → ℝ) (hρ : IsMobMollifier ρ) (c : ℝ) (hc : 0 < c) (S : ℕ → ℝ)
    (hS : ∀ i ≤ k, 1 < S i ∧ 3 * c * mobEpsilon (S i) < 1 / 2)
    (hR : L ^ k ≤ R) (hP : L ^ k ≤ P)
    (hside : ∀ (o : Site 0 0) (F : Config (square o (L ^ k)) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal Ct *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (hmean : ∀ o : Site P P,
      eLpNorm (fun q => mobMean (mobAmplitude n β (S k)) (square o (L ^ k)) q -
        meanDir q (square o (L ^ k))) (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤
        ENNReal.ofReal (Cm / S k))
    (hdir : ∀ o : Site P P,
      eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins o q)) -
        meanDir q (square o (L ^ k))) (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤
        ENNReal.ofReal (Cd / S k))
    (o : Site R R) :
    SpinLpLe (torusLaw β R R n) ⟨p, by linarith⟩
      (fun q => a • mobMean (mobAmplitude n β (S k)) (square o (L ^ k)) q -
        Real.sqrt (S k) • mobDirection (L := L) ρ c S k (ambient (mobCellSpins o q)))
      (Ct * (a * (Cm / S k) + Real.sqrt (S k) * (Cd / S k) + |a - Real.sqrt (S k)|)) := by
  let s := Real.sqrt (S k)
  let α := mobAmplitude n β (S k)
  have hb : 0 < S k := by linarith [(hS k le_rfl).1]
  let p' : ℝ≥0 := ⟨4 * p, by positivity⟩
  have hp' : 1 ≤ p' := by exact_mod_cast (show 1 ≤ 4*p by linarith)
  have hpcast : (p' : ℝ≥0∞) = ENNReal.ofReal (4*p) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hy := (MobDirectionSmooth.proof n L hL ρ hρ c hc S k hS).1.continuous
  let y (q : Config (MobOffset (L ^ k)) n) := mobDirection (L := L) ρ c S k (ambient q)
  have hym : Measurable y := hy.measurable.comp (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)).measurable
  let F (q : Config (MobOffset (L ^ k)) n) := a • mobMean α Finset.univ q - s • y q
  have hF : Measurable F := ((MobTrialGradientProof.measurable_mobMean α _).const_smul a).sub
    (hym.const_smul s)
  have hread {T : ℕ} (hd : L ^ k ≤ T) (x : Site T T) (q : Config (Site T T) n) :
      F (mobCellSpins x q) = a • mobMean α (square x (L ^ k)) q -
        s • mobDirection (L := L) ρ c S k (ambient (mobCellSpins x q)) := by
    unfold F y
    rw [mobMean_cell x hd]
  have hpbound (x : Site P P) :
      SpinLpLe (torusLaw β P P n) p' (fun q => F (mobCellSpins x q))
        (a * (Cm / S k) + s * (Cd / S k) + |a - s|) := by
    let u := fun q : Config (Site P P) n => mobMean α (square x (L ^ k)) q
    let e := fun q : Config (Site P P) n => meanDir q (square x (L ^ k))
    let v := fun q : Config (Site P P) n => y (mobCellSpins x q)
    have hu : Measurable u := MobTrialGradientProof.measurable_mobMean _ _
    have he : Measurable e := MassLocalDirection.measurable_mean _
    have hv : Measurable v := hym.comp (MassLocalDirection.continuous_cell _).measurable
    have hm : SpinLpLe (torusLaw β P P n) p' (u - e) (Cm / S k) :=
      ⟨(hu.sub he).stronglyMeasurable, by rw [hpcast]; exact hmean x⟩
    have hd : SpinLpLe (torusLaw β P P n) p' (v - e) (Cd / S k) :=
      ⟨(hv.sub he).stronglyMeasurable, by rw [hpcast]; exact hdir x⟩
    let : IsProbabilityMeasure (torusLaw β P P n) := isProbabilityMeasure_torusLaw (by omega) β P P
    have h := scaled_cell hp' (div_nonneg hCm hb.le) (div_nonneg hCd hb.le) ha
      (Real.sqrt_nonneg (S k)) hm hd he.stronglyMeasurable
      (fun q => MobTrialGradientProof.meanDir_norm_le q (square x (L ^ k)))
    convert h using 1
    funext q
    exact hread hP x q
  have htrans := MassLocalDirection.cell_transfer hside (fun q => ‖F q‖) hF.norm o
  have hmR : StronglyMeasurable (fun q => F (mobCellSpins o q)) :=
    (hF.comp (MassLocalDirection.continuous_cell o).measurable).stronglyMeasurable
  have hmP := (hpbound ((o.1.val : ZMod P), (o.2.val : ZMod P))).1
  rw [eLpNorm_norm _ hmR.aestronglyMeasurable, eLpNorm_norm _ hmP.aestronglyMeasurable]
    at htrans
  let pNN : ℝ≥0 := ⟨p, by linarith⟩
  have hpNN : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hread' := funext (hread hR o)
  refine ⟨hread' ▸ hmR, ?_⟩
  change eLpNorm _ (pNN : ℝ≥0∞) _ ≤ _
  rw [← hread', hpNN, ENNReal.ofReal_mul hCt]
  exact htrans.trans (mul_le_mul' le_rfl (hpcast ▸ (hpbound _).2))

end SigmaModel.FieldValueProof
