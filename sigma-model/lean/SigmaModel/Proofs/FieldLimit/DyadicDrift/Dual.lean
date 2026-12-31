module

public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Point.Return.Error
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! Componentwise weak bounds imply the conditional vector bound in L8082. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

variable {n R : ℕ} [NeZero R]

theorem fibre_component_energy {ι I : Type*} [Fintype ι] [Fintype I]
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν] {β r : ℝ} (hβ : 0 < β)
    (G : I → LocalFun ι n) (i : I) :
    pointTestEnergy ν β r (fun _ : Fin 1 => G i) ≤ pointTestEnergy ν β r G := by
  unfold pointTestEnergy
  simp only [Fin.sum_univ_one]
  apply add_le_add
  · apply integral_mono
    · exact ((PointDual.continuous_val (G i)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_finsetSum _ fun j _ => (PointDual.continuous_val (G j)).norm.pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(G j).val q‖) (Finset.mem_univ i)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono
    · exact (continuous_finsetSum _ fun x _ => (PointDual.continuous_grad (G i) x).norm.pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun x _ =>
        (PointDual.continuous_grad (G j) x).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun x _ =>
        sq_nonneg ‖(G j).grad q x‖) (Finset.mem_univ i)

theorem pointDual_components {I : Type} [Fintype I]
    (hn : 0 < n) {β r : ℝ} (hβ : 0 < β) (Q : Finset (Site R R))
    (U : Config (Site R R) n → EuclideanSpace ℂ I) (η : Config (Site R R) n) :
    pointDual β r Q U η ≤ ∑ i, pointDual β r Q
      (fun q => (WithLp.toLp 2 fun _ : Fin 1 => U q i)) η := by
  classical
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  unfold pointDual
  dsimp only
  split_ifs with hU
  · apply iSup_le
    intro G
    apply iSup_le
    intro hG
    have hcomp (i : I) : MemLp (fun q : Config Q n =>
        (WithLp.toLp 2 fun _ : Fin 1 => U (glue Q q η) i)) 2 ν := by
      apply MemLp.of_eval_piLp
      intro j
      exact (memLp_piLp_iff.mp hU) i
    have hi (i : I) : Integrable (fun q : Config Q n =>
        star (U (glue Q q η) i) * (G i).val q) ν := by
      have h₁ := (memLp_piLp_iff.mp hU) i
      have h₂ : MemLp (G i).val 2 ν :=
        (PointDual.continuous_val (G i)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact h₁.star.integrable_mul h₂
    unfold pointTestPairing
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    rw [ite_eq_left (hcomp i)]
    refine le_iSup_of_le (fun _ : Fin 1 => G i) ?_
    refine le_iSup_of_le ((fibre_component_energy hβ G i).trans hG) ?_
    simp only [Fin.sum_univ_one]
    exact le_rfl
  · exact zero_le

theorem pointDual_add {I : Type} [Fintype I]
    (hn : 0 < n) (β r : ℝ) (Q : Finset (Site R R))
    (U V : Config (Site R R) n → EuclideanSpace ℂ I) (η : Config (Site R R) n)
    (hU : MemLp (fun q => U (glue Q q η)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) :
    pointDual β r Q (U + V) η ≤ pointDual β r Q U η + pointDual β r Q V η := by
  classical
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  have hUV : MemLp (fun q => (U + V) (glue Q q η)) 2 ν := hU.add hV
  unfold pointDual
  dsimp only
  rw [ite_eq_left hU, ite_eq_left hV, ite_eq_left hUV]
  apply iSup_le
  intro G
  apply iSup_le
  intro hG
  have hi (W : Config (Site R R) n → EuclideanSpace ℂ I)
      (hW : MemLp (fun q => W (glue Q q η)) 2 ν) :
      Integrable (fun q : Config Q n => ∑ i, star (W (glue Q q η) i) * (G i).val q) ν := by
    apply integrable_finsetSum
    intro i _
    have hG₂ : MemLp (G i).val 2 ν :=
      (PointDual.continuous_val (G i)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ((memLp_piLp_iff.mp hW) i).star.integrable_mul hG₂
  have h : pointTestPairing ν (fun q => (U + V) (glue Q q η)) G ≤
      pointTestPairing ν (fun q => U (glue Q q η)) G +
      pointTestPairing ν (fun q => V (glue Q q η)) G := by
    unfold pointTestPairing
    simp only [Pi.add_apply, PiLp.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    rw [integral_add (hi U hU) (hi V hV), ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le ..)
  refine h.trans (add_le_add ?_ ?_) <;>
    exact le_iSup_of_le G (le_iSup_of_le hG le_rfl)

theorem dual_perturbation {I : Type} [Fintype I] (hn : 3 ≤ n) {β r p : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hp : 2 ≤ p) (Q : Finset (Site R R))
    (U V : Config (Site R R) n → EuclideanSpace ℂ I)
    (hU : Measurable U) (hV : Measurable V)
    (hUL : MemLp U 2 (torusLaw β R R n))
    (hVL : MemLp V 2 (torusLaw β R R n)) :
    let μ := torusLaw β R R n
    eLpNorm (pointDual β r Q (U + V)) (ENNReal.ofReal p) μ ≤
      eLpNorm (pointDual β r Q U) (ENNReal.ofReal p) μ + eLpNorm V (ENNReal.ofReal p) μ := by
  intro μ
  have hn' : 0 < n := by omega
  have hμ := (Bg.TorusDisintegration.proof n hn' β R R).2 Q
  have hU' := ConditionalWave.ae_memLp_glue hn' Q hμ U hU hUL
  have hV' := ConditionalWave.ae_memLp_glue hn' Q hμ V hV hVL
  obtain ⟨_, _, hdual⟩ := PointDual.proof n R R hn' I β r hβ hr Q
  have hm := (hdual (U + V) (hU.add hV)).1.aestronglyMeasurable (μ := μ)
  let B := fun η => eLpNorm (fun q => V (glue Q q η)) 2 (condLaw β Q η)
  have hpoint : ∀ᵐ η ∂μ, pointDual β r Q (U + V) η ≤ pointDual β r Q U η + B η := by
    filter_upwards [hU', hV'] with η h₁ h₂
    exact (pointDual_add hn' β r Q U V η h₁ h₂).trans
      (add_le_add_right ((hdual V hV).2 η h₂).1 _)
  calc
    _ ≤ eLpNorm (pointDual β r Q U + B) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_enorm_ae hm
      simpa using hpoint
    _ ≤ eLpNorm (pointDual β r Q U) (ENNReal.ofReal p) μ +
        eLpNorm B (ENNReal.ofReal p) μ := eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith))
    _ ≤ _ := add_le_add_right (PointReturn.conditionalSquare_le hn' Q μ hμ p hp V hV
      (fun η => (hV.comp (continuous_glue Q η).measurable).aestronglyMeasurable)
      hVL.aestronglyMeasurable) _

end SigmaModel.FieldDyadicDrift

