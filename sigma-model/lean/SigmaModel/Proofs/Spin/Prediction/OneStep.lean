module

public import SigmaModel.Proofs.Spin.Prediction.Step
public import SigmaModel.Proofs.Spin.Prediction.InductionBounds
public import SigmaModel.Proofs.Spin.Prediction.StepArithmetic
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Spin.Contraction.HarmonicRowDerivative

/-!
# Normalized local step
L3522–L3533. The source and contraction are combined before cutoff.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

theorem source_seminorms {S : Finset Lattice} {n l : ℕ} {b J g Cs : ℝ}
    (hg : 0 < g) (hCs : 0 ≤ Cs) (o : S) (E : (S → Amb n) → Tensor n l)
    (hs : ∀ q : Config S n, spinGood b 3 q →
      (ENNReal.ofReal ‖E (ambientConfig q)‖ +
        ENNReal.ofReal (|spinParallel o E (ambientConfig q)| / g)) /
        spinSize o b J q ^ 6 + spinSemi o b J 6 E +
        spinSemi o b J 6 (spinParallel o E) / ENNReal.ofReal g ≤
        ENNReal.ofReal (Cs * g ^ 3)) (e : Sph n) :
    spinSemi o b J 6 E ≤ ENNReal.ofReal (Cs * g ^ 3) ∧
      spinSemi o b J 10 (spinParallel o E) ≤ ENNReal.ofReal (Cs * g ^ 4) := by
  have h := hs (fun _ => e) (aligned_good b e)
  have h₁ : spinSemi o b J 6 E ≤ ENNReal.ofReal (Cs * g ^ 3) :=
    (le_trans le_add_self le_self_add).trans h
  have h₂ : spinSemi o b J 6 (spinParallel o E) / ENNReal.ofReal g ≤
      ENNReal.ofReal (Cs * g ^ 3) := le_add_self.trans h
  have h₃ := (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hg))
    ENNReal.ofReal_ne_top).mp h₂
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cs * g ^ 3)] at h₃
  refine ⟨h₁, ?_⟩
  apply seminorm_le_of_pointwise
  intro q hq v hv
  have hincr : spinSize o b J q ^ 6 ≤ spinSize o b J q ^ 10 :=
    pow_le_pow_right₀ (size_one_le o b J q) (by norm_num)
  have hh := (semi_read (m := 6) o b J (spinParallel o E) q hq v hv).trans
    (mul_le_mul' h₃ hincr)
  simpa only [show Cs * g ^ 3 * g = Cs * g ^ 4 by ring] using hh

theorem source_alignment {S : Finset Lattice} {n l : ℕ} {b J g Cs : ℝ}
    (hg : 0 < g) (hCs : 0 ≤ Cs) (hn : 2 ≤ n) (o : S)
    (E : (S → Amb n) → Tensor n l) (he : SpinEquivariant E)
    (hs : ∀ q : Config S n, spinGood b 3 q →
      (ENNReal.ofReal ‖E (ambientConfig q)‖ +
        ENNReal.ofReal (|spinParallel o E (ambientConfig q)| / g)) /
        spinSize o b J q ^ 6 + spinSemi o b J 6 E +
        spinSemi o b J 6 (spinParallel o E) / ENNReal.ofReal g ≤
        ENNReal.ofReal (Cs * g ^ 3)) :
    ∃ η : ℝ, (∀ e : Sph n, E (fun _ => e) = η • harmonic l e) ∧
      |η| ≤ Cs * g ^ 4 :=
  alignment_error hg hCs hn o E he (fun V hV => (le_self_add.trans le_self_add).trans (hs V hV))

theorem centred_real_bounds {S S' : Finset Lattice} {n l : ℕ}
    {b b' J C₀ C₁ Cc g : ℝ}
    (hg : 0 < g) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCc : 0 ≤ Cc)
    (o : S) (Y : S') (R : (S → Amb n) → Tensor n l) (U : (S' → Amb n) → Tensor n l)
    (r : ℝ)
    (hR : spinSemi o b J 6 R ≤ ENNReal.ofReal (C₀ * g ^ 3))
    (hR₁ : spinSemi o b J 10 (spinParallel o R) ≤ ENNReal.ofReal (C₁ * g ^ 4))
    (hr : ENNReal.ofReal |r| ≤ ENNReal.ofReal Cc *
      (spinSemi o b J 10 (spinParallel o R) + ENNReal.ofReal g * spinSemi o b J 6 R))
    (hU : spinSemi Y b' J 6 U ≤ spinSemi o b J 6 R / 3)
    (hU₁ : spinSemi Y b' J 10 (spinParallel Y U) ≤
      spinSemi o b J 10 (spinParallel o R) / 3 +
        ENNReal.ofReal (Cc * g) * spinSemi o b J 6 R) :
    |r| ≤ Cc * (C₁ + C₀) * g ^ 4 ∧
      spinSemi Y b' J 6 U ≤ ENNReal.ofReal (C₀ / 3 * g ^ 3) ∧
      spinSemi Y b' J 10 (spinParallel Y U) ≤
        ENNReal.ofReal ((C₁ / 3 + Cc * C₀) * g ^ 4) := by
  have hd (x : ℝ) (_hx : 0 ≤ x) :
      ENNReal.ofReal x / 3 = ENNReal.ofReal (x / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (3 : ℝ))]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    refine hr.trans ((mul_le_mul_right (add_le_add hR₁ (mul_le_mul_right hR _)) _).trans ?_)
    rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hCc]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  · refine hU.trans ((ENNReal.div_le_div_right hR _).trans ?_)
    rw [hd _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  · refine hU₁.trans
      (add_le_add (ENNReal.div_le_div_right hR₁ _) (mul_le_mul_right hR _) |>.trans ?_)
    rw [hd _ (by positivity), ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cc * g),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl

/-- Combine the local contraction and source estimates with the factor floor.
The continuations are retained globally on the ambient space. -/
theorem combine_step {S : Finset Lattice} {n l : ℕ}
    {b J g g' C₀ C₁ Cc Cs Hg T alin r : ℝ}
    (hn : 2 ≤ n) (hg : 0 < g) (hg' : 0 < g') (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hCc : 0 < Cc) (hCs : 0 < Cs) (hHg : 0 < Hg)
    (hT : Cc * (C₁ + C₀) + Cs ≤ T)
    (hfloor : alin - T * g ^ 4 ≥ 4 / 5)
    (harith : ∀ a : ℝ, 4 / 5 ≤ a →
      (C₀ / 3 * g ^ 3 + Cs * g ^ 3 + Cs * g ^ 4 * (Hg * g')) / a ≤ C₀ * g' ^ 3 ∧
      ((C₁ / 3 + Cc * C₀) * g ^ 4 + Cs * g ^ 4 + Cs * g ^ 4 * (Hg * g')) / a ≤ C₁ * g' ^ 4)
    (Y : S) (U E G : (S → Amb n) → Tensor n l)
    (hU : SpinTestNear b U) (heU : SpinEquivariant U)
    (hE : SpinTestNear b E) (heE : SpinEquivariant E)
    (hG : ContDiff ℝ 1 G) (heG : SpinEquivariant G)
    (hGa : ∀ e : Sph n, G (fun _ => e) = harmonic l e)
    (hUa : ∀ e : Sph n, U (fun _ => e) = 0)
    (hr : |r| ≤ Cc * (C₁ + C₀) * g ^ 4)
    (hU₆ : spinSemi Y b J 6 U ≤ ENNReal.ofReal (C₀ / 3 * g ^ 3))
    (hU₁₀ : spinSemi Y b J 10 (spinParallel Y U) ≤ ENNReal.ofReal ((C₁ / 3 + Cc * C₀) * g ^ 4))
    (hGd : ∀ q : Config S n, ∀ v, SpinVelocity Y b q v →
      ‖fderiv ℝ G (ambientConfig q) v‖ ≤ Hg * g')
    (hs : ∀ q : Config S n, spinGood b 3 q →
      (ENNReal.ofReal ‖E (ambientConfig q)‖ +
        ENNReal.ofReal (|spinParallel Y E (ambientConfig q)| / g)) /
        spinSize Y b J q ^ 6 + spinSemi Y b J 6 E +
        spinSemi Y b J 6 (spinParallel Y E) / ENNReal.ofReal g ≤
        ENNReal.ofReal (Cs * g ^ 3)) :
    ∃ η : ℝ, let a := alin + r + η
      let R := fun q => a⁻¹ • (U q + E q - η • G q)
      0 < a ∧ |a - alin| ≤ T * g ^ 4 ∧
      (∀ e : Sph n, E (fun _ => e) = η • harmonic l e) ∧
      SpinTestNear b R ∧ SpinEquivariant R ∧ (∀ e : Sph n, R (fun _ => e) = 0) ∧
      spinSemi Y b J 6 R ≤ ENNReal.ofReal (C₀ * g' ^ 3) ∧
      spinSemi Y b J 10 (spinParallel Y R) ≤ ENNReal.ofReal (C₁ * g' ^ 4) := by
  obtain ⟨η, hη, hηbound⟩ := source_alignment hg hCs.le hn Y E heE hs
  let a := alin + r + η
  have haerr : |a - alin| ≤ T * g ^ 4 := by
    have hh : a - alin = r + η := by dsimp [a]; ring
    rw [hh]
    refine (abs_add_le _ _).trans ((add_le_add hr hηbound).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  have hafloor : 4 / 5 ≤ a := by linarith only [hfloor, (abs_le.mp haerr).1]
  have ha : 0 < a := by linarith
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  obtain ⟨hE₆, hE₁₀⟩ := source_seminorms hg hCs.le Y E hs e
  obtain ⟨hR₆, hR₁₀⟩ := normalize_bounds (η := η) hn ha hg'
    (show 0 ≤ C₀ / 3 * g ^ 3 by positivity)
    (show 0 ≤ (C₁ / 3 + Cc * C₀) * g ^ 4 by positivity)
    (show 0 ≤ Cs * g ^ 3 by positivity) (show 0 ≤ Cs * g ^ 4 by positivity)
    hHg.le Y U E G hU hE hG hU₆ hU₁₀ hE₆ hE₁₀ hGd
  have hc : |η| * (Hg * g') ≤ Cs * g ^ 4 * (Hg * g') :=
    mul_le_mul_of_nonneg_right hηbound (by positivity)
  obtain ⟨hA₆, hA₁₀⟩ := harith a hafloor
  refine ⟨η, ha, haerr, hη, near_combination hU hE hG a η,
    equiv_combination heU heE heG a η, ?_, ?_, ?_⟩
  · intro e'
    dsimp only
    rw [hUa, hη, hGa, zero_add, sub_self, smul_zero]
  · exact hR₆.trans (ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right (add_le_add_right hc _) ha.le).trans hA₆))
  · exact hR₁₀.trans (ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right (add_le_add_right hc _) ha.le).trans hA₁₀))

end SigmaModel.SpinPredictionBounds
