module

public import SigmaModel.Proofs.Range.BondAverage.Heat
public import SigmaModel.Proofs.Range.BondAverage.Dissipation
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import Mathlib.MeasureTheory.Function.L2Space

/-! The translated spin observables and their heat averages, P2:L6377–6397. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.BondAverage

noncomputable section

variable {n R : ℕ} [NeZero R] {β : ℝ}

/-- The scaled spin at a site as a continuous observable. -/
@[expose] def spinCM (β : ℝ) (x : Site R R) : C(Config (Site R R) n, Amb n) :=
  ⟨fun q => √β • (q x : Amb n), by fun_prop⟩

/-- The scaled spin at a site in a finite-law Lp space. -/
@[expose] def spinLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ) (x : Site R R) :
    Lp (Amb n) p (torusLaw β R R n) :=
  ContinuousMap.toLp p (torusLaw β R R n) ℝ (spinCM β x)

/-- Scaled vertical spin difference of length m. -/
@[expose] def chordLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ) (m : ℕ) (x : Site R R) :
    Lp (Amb n) p (torusLaw β R R n) :=
  spinLp p β x - spinLp p β (x + m • step R R 1)

private theorem norm_cm_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : C(Config (Site R R) n, Amb n)) :
    ‖ContinuousMap.toLp p (torusLaw β R R n) ℝ F‖ =
      (eLpNorm F p (torusLaw β R R n)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae
    (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) (torusLaw β R R n) F)]

theorem norm_chordLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (x : Site R R) :
    ‖chordLp (n := n) p β m x‖ =
      (eLpNorm (fun q : Config (Site R R) n => √β •
        ((q x : Amb n) - (q (x + m • step R R 1) : Amb n))) p
        (torusLaw β R R n)).toReal := by
  rw [chordLp, spinLp, spinLp, ← map_sub, norm_cm_toLp]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [] with q
  simp [spinCM, smul_sub]

private theorem heatRead_chord_cm (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (m : ℕ)
    (x : Site R R) :
    heatRead t (chordLp (n := n) p β m) x =
      ContinuousMap.toLp p (torusLaw β R R n) ℝ
        (heatRead t (fun y => spinCM β y - spinCM β (y + m • step R R 1)) x) := by
  simp [heatRead, chordLp, spinLp, map_sum]

private theorem heatRead_chord_translate (t : ℝ) (m : ℕ) (x y : Site R R)
    (q : Config (Site R R) n) :
    (heatRead (E := C(Config (Site R R) n, Amb n)) t
      (fun z => spinCM β z - spinCM β (z + m • step R R 1)) y)
        (q ∘ Equiv.addLeft (x - y)) =
      (heatRead (E := C(Config (Site R R) n, Amb n)) t
        (fun z => spinCM β z - spinCM β (z + m • step R R 1)) x) q := by
  simp only [heatRead, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, ContinuousMap.coe_sub, Pi.sub_apply, spinCM, ContinuousMap.coe_mk,
    Function.comp_apply, Equiv.coe_addLeft]
  apply Finset.sum_congr rfl
  intro z _
  rw [show x - y + (y + z) = x + z by abel,
    show x - y + (y + z + m • step R R 1) = x + z + m • step R R 1 by abel]

private theorem norm_translated (hn : 0 < n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F G : C(Config (Site R R) n, Amb n)) (a : Site R R)
    (h : ∀ q, G (q ∘ Equiv.addLeft a) = F q) :
    ‖ContinuousMap.toLp p (torusLaw β R R n) ℝ F‖ =
      ‖ContinuousMap.toLp p (torusLaw β R R n) ℝ G‖ := by
  rw [norm_cm_toLp, norm_cm_toLp]
  congr 1
  have hp := MobRadialBounds.torusLaw_translate hn β a
  rw [← eLpNorm_comp_measurePreserving G.continuous.stronglyMeasurable.aestronglyMeasurable hp]
  exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun q => (h q).symm)

theorem norm_heatRead_chord (hn : 0 < n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (m : ℕ) (x y : Site R R) :
    ‖heatRead t (chordLp (n := n) p β m) x‖ = ‖heatRead t (chordLp (n := n) p β m) y‖ := by
  rw [heatRead_chord_cm, heatRead_chord_cm]
  exact norm_translated hn p _ _ (x - y) (heatRead_chord_translate t m x y)

theorem norm_diff_heatRead_chord (hn : 0 < n) (t : ℝ) (m : ℕ)
    (x y a : Site R R) :
    ‖heatRead t (chordLp (n := n) 2 β m) (x + a) -
        heatRead t (chordLp (n := n) 2 β m) x‖ =
      ‖heatRead t (chordLp (n := n) 2 β m) (y + a) - heatRead t (chordLp (n := n) 2 β m) y‖ := by
  simp only [heatRead_chord_cm, ← map_sub]
  apply norm_translated hn 2 _ _ (x - y)
  intro q
  simp only [ContinuousMap.coe_sub, Pi.sub_apply]
  rw [heatRead_chord_translate t m x y,
    ← show x + a - (y + a) = x - y by abel, heatRead_chord_translate t m (x+a) (y+a)]

/-- The spatial heat average of a chord is contractive in each Lp,
using its probability weights. -/
theorem norm_heatRead_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (v : Site R R → E) (x : Site R R) {C : ℝ}
    (hv : ∀ y, ‖v y‖ ≤ C) :
    ‖heatRead t v x‖ ≤ C := by
  obtain ⟨hp, hm, _⟩ :=
    (hk R hR t ht (fun y => if y = 0 then 1 else 0)).2.1
  change (∀ y : Site R R, 0 ≤ kernel t y) at hp
  change ∑ y : Site R R, kernel t y = 1 at hm
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, kernel t y * C := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_of_nonneg (hp y)]
      exact mul_le_mul_of_nonneg_left (hv _) (hp y)
    _ = C := by rw [← Finset.sum_mul, hm, one_mul]

/-- The final heat read is the actual vector observable in the statement. -/
theorem heatRead_chord_enorm (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) :
    ‖heatRead t (chordLp (n := n) (R := R) p β 1) 0‖ =
      (eLpNorm (relaxBondV (n := n) β (relaxBondHeat t (relaxBondF R))) p
        (torusLaw β R R n)).toReal := by
  have he : heatRead t (chordLp (n := n) p β 1) 0 =
      ∑ y, relaxBondHeat t (relaxBondF R) y • spinLp p β y := by
    rw [show chordLp (n := n) (R := R) p β 1 =
      (fun x => spinLp p β x - spinLp p β (x + step R R 1)) by
        funext x
        simp only [chordLp, one_nsmul]]
    exact heatRead_bond_eq hk hR ht (spinLp (n := n) p β)
  rw [he]
  simp only [spinLp, ← map_smul, ← map_sum, norm_cm_toLp]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [] with q
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, spinCM, ContinuousMap.coe_mk, relaxBondV, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_comm]

end

end SigmaModel.BondAverage

