module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Moments
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Prefix
public import SigmaModel.Proofs.Mob.Nested.Admission

/-! Prepare the admitted rectangular observation law for L7906–L7908 and L7954. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- The bounded difference of the actual and ideal strengths absorbs the
noise factor in the observed-axis moment. -/
theorem axis_noise_bound {b B M Cs : ℝ} (hB : 2*M+2 ≤ B) (hb : 1 ≤ B)
    (hclose : |b-B| ≤ M) (hCs : 0 ≤ Cs) :
    2*(Cs * spinNoise b) ≤ 4*Cs/Real.sqrt B := by
  have hbk : B/2 ≤ b := by linarith [(abs_le.mp hclose).1]
  have hbkp : 0 < b := by linarith
  have hroot : Real.sqrt B ≤ 2 * Real.sqrt b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by linarith : 0 ≤ B), mul_pow, Real.sq_sqrt hbkp.le]
    linarith
  have hinv : spinNoise b ≤ 2 / Real.sqrt B := by
    rw [spinNoise, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hbkp) (Real.sqrt_pos.mpr (by linarith))).mpr
    simpa using hroot
  calc
    _ ≤ 2 * (Cs * (2 / Real.sqrt B)) := by gcongr
    _ = _ := by ring

/-- A dyadic divisor and the admitted lengths of the prefix determine one
rectangular tower with all its required input estimates. -/
theorem history_moments {n L P k d : ℕ} [NeZero L] [NeZero P]
    {β c p : ℝ} (hn : 3 ≤ n) (hL : 0 < L)
    {ρ : ℝ → ℝ} {S B b : ℕ → ℝ} {K : StepRules} {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    {A C₀ : ℝ} {s : StepScales n} (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (hjN : k+d ≤ s.N) (hAC : A ≤ C₀) (hdvd : L^(k+d) ∣ P)
    (hlong : ∀ i ≤ k+d, C₀ * s.M i ≤ (P : ℝ)/(L : ℝ)^i)
    (hreg : ∀ i < k+d, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hB0 : B 0 = β) (hZ : 0 < mobAmplitude n β (B k))
    {Cd Cs Cg : ℝ}
    (hscale : 2*(Cs * spinNoise (b k)) ≤ 4*Cs/Real.sqrt (S k))
    (hdir : ∀ a : Site P P,
      eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^k))) (ENNReal.ofReal (8*p)) (torusLaw β P P n) ≤
        ENNReal.ofReal (Cd/(S k)^2))
    (haxes : ∀ (t' : ℕ) [NeZero t'], towerSide L t' k 0 = P →
      let X := rectChain (towerSide L t' k) (towerSide L t' k)
      X.IsAdmitted K.grid s A k →
      SpinMeanAxes (n := n) K L 1 0 k β b B (Real.toNNReal (8*p)) Cs X ∧
      ∀ Y, SpinLpLe (X.locHistoryLaw (n := n) K.grid b β k) (Real.toNNReal (8*p))
        (fun q => ‖spinMeanHarmonic 1 0 (L ^ k) (spinAmplitude n 1 (B 0) (B k))
          X Y none (q 0)‖ - 1) (Cs * spinNoise (b k)^2))
    (hcost : ∀ (t : ℕ) [NeZero t], towerSide L t (k+d) 0 = P →
      let X := rectChain (towerSide L t (k+d)) (towerSide L t (k+d))
      X.IsAdmitted K.grid s A (k+d) →
      ∀ x : X.Grp k, eLpNorm (fun q : X.LocHistory (k+d) n =>
        (q ⟨k, by omega⟩ x : Amb n) - q (Fin.last (k+d)) (X.liftAncestor K.grid k d x))
        (ENNReal.ofReal (8*p)) (X.locHistoryLaw K.grid b β (k+d)) ≤
        ENNReal.ofReal (Cg*Real.sqrt (d/B (k+d)))) :
    ∃ (t : ℕ) (ht : 0 < t), letI : NeZero t := ⟨ht.ne'⟩
      towerSide L t (k+d) 0 = P ∧
      (rectChain (towerSide L t (k+d)) (towerSide L t (k+d))).IsCompatible K.grid (k+d) ∧
      LocalMoments (n := n) (L := L) (k := k) (d := d) (t := t)
        β c p ρ S B b K.grid Cd Cs Cg := by
  let j := k+d
  let t := P / L^j
  have htpos : 0 < t := Nat.div_pos (Nat.le_of_dvd (NeZero.pos P) hdvd) (pow_pos hL _)
  let : NeZero t := ⟨htpos.ne'⟩
  have htP : towerSide L t j 0 = P := by
    simp only [towerSide, Nat.sub_zero, t]
    exact Nat.mul_div_cancel' hdvd
  have had : (rectChain (towerSide L t j) (towerSide L t j)).IsAdmitted K.grid s A j := by
    apply MobNested.rect_prefix_of_long hgrid hjN hAC
    intro i hi
    rw [htP]
    exact ⟨hlong i hi, hlong i hi⟩
  let t' := L^(j-k)*t
  let : NeZero t' := ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
  have hkj : k ≤ j := Nat.le_add_right ..
  have ht'P : towerSide L t' k 0 = P := by
    rw [MobRadialReduction.towerSide_prefix_eq L t (Nat.zero_le k) hkj, htP]
  have hadk : (rectChain (towerSide L t' k) (towerSide L t' k)).IsAdmitted K.grid s A k := by
    apply MobNested.rect_prefix_of_long hgrid (hkj.trans hjN) hAC
    intro i hi
    rw [ht'P]
    exact ⟨hlong i (hi.trans hkj), hlong i (hi.trans hkj)⟩
  refine ⟨t, htpos, htP, had.compatible, ?_⟩
  constructor
  · let PropAt (r : ℕ) [NeZero r] : Prop := ∀ a : Site r r,
      eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^k))) (ENNReal.ofReal (8*p)) (torusLaw β r r n) ≤
        ENNReal.ofReal (Cd/(S k)^2)
    have key (r r' : ℕ) [NeZero r] [NeZero r'] (he : r = r') :
        PropAt r' → PropAt r := by subst r'; exact id
    exact key _ _ htP hdir
  · dsimp only
    intro z
    exact (axis_bound hn hkj had.compatible hreg hB0 hZ (haxes t' ht'P hadk) z).mono hscale
  · exact hcost t htP had

end SigmaModel.FieldValueAnchor
