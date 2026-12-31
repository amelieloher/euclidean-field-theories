module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.SiteRP.Abstract
public import YMFlow.M1.Proofs.SiteRP.Action
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Proof of Statement 5.2 (s:siterp, note:1085-1104)

The proof follows the note. The link combinatorics (`Half`), the reflection of the plaquettes (`Plaq`,
`PlaqLinks`) and the splitting `S = a + a∘Θ - c` of Wilson's action (`Action`) are in the helper files;
the Fubini argument over the three groups of links is `Abstract.abs_rp` (with `Glue`, `Mp`).
-/

public section

namespace YMFlow.M1.SiteRP

open MeasureTheory YMFlow

variable {N : ℕ}

theorem bound_of_continuous {X : Type} [TopologicalSpace X] [CompactSpace X] (g : X → ℝ)
    (hg : Continuous g) : ∃ B, ∀ x, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨B, fun x => hB x (Set.mem_univ x)⟩

theorem measurable_pull (hν : (haarSU N).map (·⁻¹) = haarSU N) (L : ℕ+) (i : Dir) (k : ℤ) :
    Measurable (pullAbs (tau L i k) (sg L i k) : Field (Torus L) (SU N) → _) := by
  haveI := isProbabilityMeasure_haarSU N
  exact (measurePreserving_pullAbs (haarSU N) hν _ (tau_tau L i k) _).measurable

theorem key_nonneg (hν : (haarSU N).map (·⁻¹) = haarSU N) (L : ℕ+) (h4 : 4 ≤ (L : ℕ))
    (hpar : (L : ℕ) % 2 = 0) (β : ℝ) (i : Dir) (k : ℤ) (F : Field (Torus L) (SU N) → ℝ)
    (hF : IsBoundedBorel F) (hdep : DependsOn F (linksWithin (InHalf L i k))) :
    0 ≤ ∫ U, F U * F (pullAbs (tau L i k) (sg L i k) U) * Real.exp (-(β * wilsonAction U))
      ∂(haarField (N := N) L) := by
  haveI := isProbabilityMeasure_haarSU N
  obtain ⟨hFm, M, hM⟩ := hF
  have ha := continuous_aAct (N := N) (L := L) i k
  have hc := continuous_cAct (N := N) (L := L) i k
  have hf1 : Continuous fun U : Field (Torus L) (SU N) => Real.exp (-(β * aAct i k U)) :=
    Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul ha))
  have hr1 : Continuous fun U : Field (Torus L) (SU N) => Real.exp (β * cAct i k U) :=
    Real.continuous_exp.comp (continuous_const.mul hc)
  obtain ⟨B1, hB1⟩ := bound_of_continuous _ hf1
  obtain ⟨B2, hB2⟩ := bound_of_continuous _ hr1
  have key := abs_rp (haarSU N) hν (tau L i k) (tau_tau L i k) (sg L i k) (halfLinks L i k)
    (halfLinks_or i k h4 hpar) (halfLinks_fix i k h4 hpar)
    (fun U => F U * Real.exp (-(β * aAct i k U))) (fun U => Real.exp (β * cAct i k U))
    (hFm.mul hf1.measurable) ⟨M * B1, fun U => by
      rw [abs_mul]; exact mul_le_mul (hM U) (hB1 U) (abs_nonneg _) ((abs_nonneg _).trans (hM U))⟩
    (fun U U' h => by
      show F U * Real.exp (-(β * aAct i k U)) = F U' * Real.exp (-(β * aAct i k U'))
      rw [hdep U U' h, aAct_congr i k U U' h])
    hr1.measurable ⟨B2, hB2⟩
    (fun U U' h => by
      show Real.exp (β * cAct i k U) = Real.exp (β * cAct i k U')
      rw [cAct_congr i k U U' h])
    (fun U => (Real.exp_pos _).le)
  have h2 : ∀ U : Field (Torus L) (SU N),
      F U * Real.exp (-(β * aAct i k U)) *
          (F (pullAbs (tau L i k) (sg L i k) U) *
            Real.exp (-(β * aAct i k (pullAbs (tau L i k) (sg L i k) U)))) *
        Real.exp (β * cAct i k U) =
      F U * F (pullAbs (tau L i k) (sg L i k) U) * Real.exp (-(β * wilsonAction U)) := by
    intro U
    rw [action_decomp i k h4 hpar U]
    have : -(β * (aAct i k U + aAct i k (pullAbs (tau L i k) (sg L i k) U) - cAct i k U)) =
        -(β * aAct i k U) + -(β * aAct i k (pullAbs (tau L i k) (sg L i k) U)) +
          β * cAct i k U := by ring
    rw [this, Real.exp_add, Real.exp_add]
    ring
  simp_rw [h2] at key
  exact key

theorem part_rp (hν : (haarSU N).map (·⁻¹) = haarSU N) (L : ℕ+) (h4 : 4 ≤ (L : ℕ))
    (hpar : (L : ℕ) % 2 = 0) (β : ℝ) (i : Dir) (k : ℤ) (F : Field (Torus L) (SU N) → ℝ)
    (hF : IsBoundedBorel F) (hdep : DependsOn F (linksWithin (InHalf L i k))) :
    Integrable (fun U => F U * F ((reflSym L i k).pull U)) (wilsonLaw (N := N) L β) ∧
      0 ≤ ∫ U, F U * F ((reflSym L i k).pull U) ∂(wilsonLaw (N := N) L β) := by
  haveI := isProbabilityMeasure_wilsonLaw N L β
  have hT := measurable_pull hν L i k
  have hkey := key_nonneg hν L h4 hpar β i k F hF hdep
  obtain ⟨hFm, M, hM⟩ := hF
  show Integrable (fun U => F U * F (pullAbs (tau L i k) (sg L i k) U)) _ ∧
    0 ≤ ∫ U, F U * F (pullAbs (tau L i k) (sg L i k) U) ∂(wilsonLaw (N := N) L β)
  refine ⟨Integrable.of_bound (hFm.mul (hFm.comp hT)).aestronglyMeasurable (M * M)
    (ae_of_all _ fun U => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM U))
  · unfold wilsonLaw
    rw [integral_tilted]
    have : ∀ U : Field (Torus L) (SU N),
        (Real.exp (-(β * wilsonAction U)) /
            ∫ V, Real.exp (-(β * wilsonAction V)) ∂(haarField (N := N) L)) •
          (F U * F (pullAbs (tau L i k) (sg L i k) U)) =
        (∫ V, Real.exp (-(β * wilsonAction V)) ∂(haarField (N := N) L))⁻¹ *
          (F U * F (pullAbs (tau L i k) (sg L i k) U) * Real.exp (-(β * wilsonAction U))) := by
      intro U
      rw [smul_eq_mul]; field_simp
    simp_rw [this]
    rw [integral_const_mul]
    exact mul_nonneg (inv_nonneg.2 (integral_nonneg fun U => (Real.exp_pos _).le)) hkey

theorem part_inv (hν : (haarSU N).map (·⁻¹) = haarSU N) (L : ℕ+) (β : ℝ) (i : Dir) (k : ℤ) :
    (wilsonLaw (N := N) L β).map (fun U => (reflSym L i k).pull U) = wilsonLaw (N := N) L β := by
  haveI := isProbabilityMeasure_haarSU N
  have hmp := measurePreserving_pullAbs (haarSU N) hν (tau L i k) (tau_tau L i k) (sg L i k)
  have hT : Measurable (pullAbs (tau L i k) (sg L i k) : Field (Torus L) (SU N) → _) :=
    hmp.measurable
  set d : Field (Torus L) (SU N) → ENNReal := fun U => ENNReal.ofReal
    (Real.exp (-(β * wilsonAction U)) /
      ∫ V, Real.exp (-(β * wilsonAction V)) ∂(haarField (N := N) L)) with hd
  have hdm : Measurable d := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      (continuous_wilsonAction N L)))).measurable).div_const _
  have hdT : ∀ U, d (pullAbs (tau L i k) (sg L i k) U) = d U := by
    intro U
    simp only [hd, action_pull]
  show Measure.map (pullAbs (tau L i k) (sg L i k)) ((haarField (N := N) L).withDensity d) =
    (haarField (N := N) L).withDensity d
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs]
  have h1 : ∀ U, (pullAbs (tau L i k) (sg L i k) ⁻¹' s).indicator d U =
      s.indicator d (pullAbs (tau L i k) (sg L i k) U) := by
    intro U
    by_cases h : pullAbs (tau L i k) (sg L i k) U ∈ s
    · simp [Set.indicator_of_mem, h, hdT]
    · simp [h]
  simp_rw [h1]
  rw [← lintegral_map (hdm.indicator hs) hT]
  exact congrArg (fun m => ∫⁻ y, s.indicator d y ∂m) hmp.map_eq

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Facts.SU.Stmt N) →
    _root_.YMFlow.SiteRP.Stmt N := by
  intro N hHaar _ L h4 hLe β i k
  have hν : (haarSU N).map (·⁻¹) = haarSU N := hHaar.1.2.2
  have hpar : (L : ℕ) % 2 = 0 := Nat.even_iff.mp hLe
  exact ⟨fun F hF hdep => part_rp hν L h4 hpar β i k F hF hdep, part_inv hν L β i k⟩

end YMFlow.M1.SiteRP
