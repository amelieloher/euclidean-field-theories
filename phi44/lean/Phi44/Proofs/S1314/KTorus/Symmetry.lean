module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.TorusRev.NoiseGauss
import Mathlib.MeasureTheory.Constructions.Pi

/-! Spatial symmetries of the finite torus dynamics, as used in paper line 4537. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

private theorem torusGibbs_preserving_of_energy (m g : ℝ) (e : TorusSite L ≃ TorusSite L)
    (hE : ∀ a : TorusField L, gibbsEnergy L m g (fun x => a (e x)) = gibbsEnergy L m g a) :
    MeasurePreserving (fun (a : TorusField L) x => a (e x)) (torusGibbs L m g) (torusGibbs L m g) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) e.symm
  have he (a : TorusField L) : E a = fun x => a (e x) := by
    ext x
    simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
  rw [← funext he]
  have hpres : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨E.measurable, Measure.ext_of_lintegral _ fun F _ => ?_⟩
  rw [E.measurableEmbedding.lintegral_map]
  simp only [torusGibbs, lintegral_tilted]
  simpa only [he, hE] using
    hpres.lintegral_comp_emb E.measurableEmbedding
      (fun a => ENNReal.ofReal (Real.exp (-gibbsEnergy L m g a) /
        ∫ b, Real.exp (-gibbsEnergy L m g b)) * F a)

private theorem torusNoise_site_perm (e : TorusSite L ≃ TorusSite L) :
    MeasurePreserving (Prod.map (id : ℝ → ℝ) e) (torusNoiseIntensity L) (torusNoiseIntensity L) := by
  have hem : Measurable e := measurable_of_finite _
  have he : MeasurePreserving e Measure.count Measure.count := by
    refine ⟨hem, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hem hA, Measure.count_apply (hem hA), Measure.count_apply hA,
      encard_preimage_of_bijective e.bijective]
  exact ((MeasurePreserving.id (volume.restrict (Ici (0 : ℝ)))).prod he)

private theorem torus_solution_perm
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m g : ℝ}
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (e : TorusSite L ≃ TorusSite L)
    (hEnergy : ∀ a : TorusField L, gibbsEnergy L m g (fun x => a (e x)) = gibbsEnergy L m g a)
    (hDrift : ∀ (a : TorusField L) x,
      torusLangevinDrift L m g (fun y => a (e y)) x = torusLangevinDrift L m g a (e x)) :
    IsTorusLangevinSolution L m g (torusGibbs L m g)
      (fun h => ξ (h ∘ Prod.map id e.symm)) (fun t ω x => φ t ω (e x)) P := by
  let π := Prod.map (id : ℝ → ℝ) e.symm
  let ν := torusNoiseIntensity L
  have hπ : MeasurePreserving π ν ν := torusNoise_site_perm e.symm
  have hLp (h : ℝ × TorusSite L → ℝ) (hh : MemLp h 2 ν) : MemLp (h ∘ π) 2 ν :=
    hh.comp_measurePreserving hπ
  have hV (h : ℝ × TorusSite L → ℝ) (hh : MemLp h 2 ν) :
      (∫ p, (h (π p)) ^ 2 ∂ν) = ∫ p, h p ^ 2 ∂ν := by
    have hm : AEMeasurable (fun p => h p ^ 2) ν := hh.aemeasurable.pow_const 2
    calc
      _ = ∫ p, h p ^ 2 ∂ν.map π :=
        (integral_map hπ.measurable.aemeasurable (hπ.map_eq.symm ▸ hm.aestronglyMeasurable)).symm
      _ = _ := by rw [hπ.map_eq]
  let E (a : TorusField L) x := a (e x)
  have hE := torusGibbs_preserving_of_energy m g e hEnergy
  let H (u : NoiseTest ν → ℝ) (h : NoiseTest ν) := u ⟨h.1 ∘ π, hLp h.1 h.2⟩
  have hH : Measurable H := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  refine ⟨⟨?_, ?_⟩, hE.fun_comp_hasLaw hsol.initial_law,
    hsol.indep.comp hE.measurable hH, ?_, ?_⟩
  · intro h hh
    rw [← hV h hh]
    exact hsol.noise.hasLaw (h ∘ π) (hLp h hh)
  · intro a h k hh hk
    have he : (a • h + k) ∘ π = a • (h ∘ π) + (k ∘ π) := by
      funext y
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply]
    rw [he]
    exact hsol.noise.linear a _ _ (hLp h hh) (hLp k hk)
  · filter_upwards [hsol.continuous] with ω hw
    exact fun x => hw (e x)
  · intro t ht x
    have hI : torusTimeSiteIndicator t x ∘ π = torusTimeSiteIndicator t (e x) := by
      funext p
      have h : π p ∈ Icc 0 t ×ˢ ({x} : Set (TorusSite L)) ↔ p ∈ Icc 0 t ×ˢ ({e x} : Set (TorusSite L)) := by
        change (p.1, e.symm p.2) ∈ Icc 0 t ×ˢ ({x} : Set (TorusSite L)) ↔ _
        simp only [mem_prod, mem_singleton_iff, e.symm_apply_eq]
      simp only [torusTimeSiteIndicator, Function.comp_apply, Set.indicator, h, Pi.one_apply]
    filter_upwards [hsol.integral_eq t ht (e x)] with ω hw
    change φ t ω (e x) = φ 0 ω (e x) +
      (∫ s in 0..t, torusLangevinDrift L m g (fun y => φ s ω (e y)) x) +
      Real.sqrt 2 * ξ (torusTimeSiteIndicator t x ∘ π) ω
    rw [hI]
    simp only [hDrift]
    exact hw

private theorem torus_pair_perm
    (hunique : TorusLangevinUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (e : TorusSite L ≃ TorusSite L)
    (hEnergy : ∀ a : TorusField L, gibbsEnergy L m g (fun x => a (e x)) = gibbsEnergy L m g a)
    (hDrift : ∀ (a : TorusField L) x,
      torusLangevinDrift L m g (fun y => a (e y)) x = torusLangevinDrift L m g a (e x))
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (y x : TorusSite L) :
    (∫ ω, φ 0 ω (e y) * φ t ω (e x) ∂P) = ∫ ω, φ 0 ω y * φ t ω x ∂P := by
  let ψ (s : ℝ) (ω : Ω) (z : TorusSite L) := φ s ω (e z)
  have hψ := torus_solution_perm hsol e hEnergy hDrift
  let s (j : Fin 2) : ℝ := if j = 0 then 0 else t
  have hs (j : Fin 2) : 0 ≤ s j := by
    by_cases hj : j = 0 <;> simp only [s, hj, ite_true, ite_false, le_refl, ht]
  have he := hunique L m g hg (torusGibbs L m g) Ω P _ ψ Ω P ξ φ hψ hsol 2 s hs
  have hL := (hstat L m g hg Ω P ξ φ hsol).1
  have hE := torusGibbs_preserving_of_energy m g e hEnergy
  have hφm : AEMeasurable (fun ω j => φ (s j) ω) P :=
    AEMeasurable.of_eval fun j => (hL _ (hs j)).aemeasurable
  have hψm : AEMeasurable (fun ω j => ψ (s j) ω) P :=
    AEMeasurable.of_eval fun j => hE.measurable.comp_aemeasurable (hL _ (hs j)).aemeasurable
  let F (z : Fin 2 → TorusField L) := z 0 y * z 1 x
  have hF : Measurable F :=
    (show Measurable (fun z : Fin 2 → TorusField L => z 0 y) from
      (measurable_pi_apply y).comp (measurable_pi_apply 0)).mul
      (show Measurable (fun z : Fin 2 → TorusField L => z 1 x) from
        (measurable_pi_apply x).comp (measurable_pi_apply 1))
  have hi := congrArg (fun μ => ∫ z, F z ∂μ) he
  rw [integral_map hψm hF.aestronglyMeasurable, integral_map hφm hF.aestronglyMeasurable] at hi
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [F, s, ψ, h10, ite_true, ite_false] using hi

theorem torusSpinPair_shift
    (hunique : TorusLangevinUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (a y x : TorusSite L) :
    (∫ ω, φ 0 ω (y + a) * φ t ω (x + a) ∂P) = ∫ ω, φ 0 ω y * φ t ω x ∂P := by
  refine torus_pair_perm hunique hg hsol (Equiv.addRight a) ?_ ?_ hstat ht y x
  · intro z
    simp only [gibbsEnergy, torusGrad]
    simpa only [add_right_comm] using
      Fintype.sum_equiv (Equiv.addRight a) _ (fun x =>
        1 / 2 * ∑ k, (z (x + unitSite k) - z x) ^ 2 + m / 2 * z x ^ 2 + g / 4 * z x ^ 4)
        (fun x => by dsimp; simp only [add_right_comm x _ a])
  · intro z x
    change torusLangevinDrift L m g (fun y => z (y + a)) x = torusLangevinDrift L m g z (x + a)
    have h (u : TorusSite L) : x - u + a = x + a - u := by abel
    simp only [torusLangevinDrift, laplacian_mulVec_apply, add_right_comm x _ a, h]

theorem torusSpinPair_reflect
    (hunique : TorusLangevinUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (y x : TorusSite L) :
    (∫ ω, φ 0 ω (-y) * φ t ω (-x) ∂P) = ∫ ω, φ 0 ω y * φ t ω x ∂P := by
  refine torus_pair_perm hunique hg hsol (Equiv.neg _) ?_ ?_ hstat ht y x
  · intro z
    simp only [gibbsEnergy, torusGrad, Equiv.neg_apply]
    have hFlip (k : Fin 4) :
        (∑ x, (z (-(x + unitSite k)) - z (-x)) ^ 2) =
          ∑ x, (z (x + unitSite k) - z x) ^ 2 := by
      refine Fintype.sum_equiv ((Equiv.addRight (unitSite k)).trans (Equiv.neg _)) _ _ fun x => ?_
      change _ = (z (-(x + unitSite k) + unitSite k) - z (-(x + unitSite k))) ^ 2
      rw [show -(x + unitSite k) + unitSite k = -x by abel]
      ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ) (f := fun x k => (z (x + unitSite k) - z x) ^ 2)]
    simp_rw [hFlip]
    have hN (d : ℕ) : (∑ x, z (-x) ^ d) = ∑ x, z x ^ d :=
      Equiv.sum_comp (Equiv.neg _) (fun x => z x ^ d)
    rw [hN 2, hN 4]
  · intro z x
    simp only [torusLangevinDrift, laplacian_mulVec_apply, Equiv.neg_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [show -(x + unitSite k) = -x - unitSite k by abel,
      show -(x - unitSite k) = -x + unitSite k by abel]
    rw [add_comm (z (-x - unitSite k))]

theorem torusDynKernel_even
    (hunique : TorusLangevinUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    torusDynKernel φ P t x = torusDynKernel φ P t (-x) := by
  have he (r : ℝ) (hr : 0 ≤ r) : torusDynCorrelation φ P r x = torusDynCorrelation φ P r (-x) := by
    have h := torusSpinPair_reflect hunique hg hsol hstat hr 0 x
    simpa only [torusDynCorrelation, neg_zero] using h.symm
  unfold torusDynKernel
  apply congrArg Neg.neg
  exact derivWithin_congr (fun r hr => he r hr) (he t ht)

end Phi44.Proofs.KTorus
