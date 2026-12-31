module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! The finite-volume pressure comparisons and spin symmetry at paper lines 2877–2882. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Phi44.Proofs.Tori

private theorem logPartition_derivative {X : Type*} [Fintype X] {H : ℝ → (X → ℝ) → ℝ} {S : (X → ℝ) → ℝ}
    (hH : ∀ t, HasGibbsDensity (H t))
    (hAffine : ∀ t φ, -H t φ = -H 0 φ + t * S φ) (t : ℝ) :
    HasDerivAt (fun t => Real.log (∫ φ, Real.exp (-H t φ)))
      (∫ φ, S φ ∂(volume : Measure (X → ℝ)).tilted (fun φ => -H t φ)) t := by
  let μ : Measure (X → ℝ) := volume.tilted (fun φ => -H 0 φ)
  have he (u : ℝ) : Integrable (fun φ => Real.exp (u * S φ)) μ := by
    change Integrable _ (volume.tilted _)
    rw [integrable_tilted_iff (hH 0).1]
    simpa only [smul_eq_mul, ← Real.exp_add, ← hAffine] using (hH u).1
  have hi (u : ℝ) : u ∈ interior (integrableExpSet S μ) := by
    have hu : integrableExpSet S μ = Set.univ := Set.eq_univ_of_forall he
    rw [hu, interior_univ]
    trivial
  have heq (u : ℝ) : (volume : Measure (X → ℝ)).tilted (fun φ => -H u φ) =
      μ.tilted (fun φ => u * S φ) := by
    dsimp only [μ]
    rw [tilted_tilted (hH 0).1]
    congr 1
    funext φ
    exact hAffine u φ
  have hcgf (u : ℝ) : cgf S μ u =
      Real.log (∫ φ, Real.exp (-H u φ)) - Real.log (∫ φ, Real.exp (-H 0 φ)) := by
    unfold cgf mgf μ
    rw [integral_exp_tilted]
    simp only [Pi.add_apply, ← hAffine]
    exact Real.log_div (hH u).2.ne' (hH 0).2.ne'
  rw [heq, integral_tilted_mul_self (hi t)]
  have hEq : (fun u => cgf S μ u + Real.log (∫ φ, Real.exp (-H 0 φ))) =
      (fun u => Real.log (∫ φ, Real.exp (-H u φ))) := by
    funext u
    rw [hcgf, sub_add_cancel]
  rw [← hEq]
  exact (analyticAt_cgf (hi t)).differentiableAt.hasDerivAt.add_const _

section FinitePressure

variable {N : ℕ} [NeZero N] {g : ℝ}

private theorem data_uniform_eq (mass h : ℝ) :
    dataTorusGibbs N g (SiteData.uniform mass h) = torusGibbsField N mass g h := by
  simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]

private theorem massDerivative (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (mass h : ℝ) :
    HasDerivAt (fun m => torusPressure N m g h)
      ((-(1 / 2 : ℝ) * ∑ x, ∫ φ, φ x ^ 2 ∂torusGibbsField N mass g h) / (N : ℝ) ^ 4) mass := by
  have hD (m : ℝ) := ((hd g hg).2.2 N m h).1
  have ha (m : ℝ) (φ : TorusField N) : -torusFieldEnergy N m g h φ =
      -torusFieldEnergy N 0 g h φ + m * (-(1 / 2 : ℝ) * ∑ x, φ x ^ 2) := by
    have hm : gibbsEnergy N m g φ = gibbsEnergy N 0 g φ + m / 2 * ∑ x, φ x ^ 2 := by
      simp only [gibbsEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [torusFieldEnergy, hm]
    ring
  have hI (x : TorusSite N) : Integrable (fun φ => φ x ^ 2) (torusGibbsField N mass g h) := by
    rw [← data_uniform_eq mass h]
    simpa only [Fin.prod_univ_two, ← pow_two] using
      ((hd g hg).2.1 N (SiteData.uniform mass h)).2 2 (fun _ => x)
  have hder := (logPartition_derivative hD ha mass).div_const ((N : ℝ) ^ 4)
  change HasDerivAt (fun m => torusPressure N m g h)
    ((∫ φ, -(1 / 2 : ℝ) * ∑ x, φ x ^ 2 ∂torusGibbsField N mass g h) / (N : ℝ) ^ 4) mass at hder
  rwa [integral_const_mul, integral_finsetSum _ (fun x _ => hI x)] at hder

/-- Raising the bare mass decreases the response of the pressure to a nonnegative field. -/
public theorem pressure_mass_antitone (hd : DataGibbsIsProbability.Stmt)
    (hGKS : GriffithsGinibre.Stmt) (hg : 0 < g) {h : ℝ} (hh : 0 ≤ h) :
    Antitone (fun m => torusPressure N m g h - torusPressure N m g 0) := by
  apply antitone_of_hasDerivAt_nonpos
    (fun m => (massDerivative hd hg m h).sub (massDerivative hd hg m 0))
  intro m
  have hm (x : TorusSite N) : (∫ φ, φ x ^ 2 ∂torusGibbsField N m g 0) ≤
      ∫ φ, φ x ^ 2 ∂torusGibbsField N m g h := by
    have hmono := ((hGKS g hg).1 N (SiteData.uniform m 0) (SiteData.uniform m h) 2 (fun _ => x)
      (fun _ => le_rfl) (fun _ _ => zero_le_one)).2.1 (fun _ => rfl) (fun _ => hh) (fun _ _ => le_rfl)
    simpa only [Fin.prod_univ_two, ← pow_two, data_uniform_eq] using hmono
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hm x)
  apply sub_nonpos.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonpos_left hs (by norm_num)

/-- A nonnegative uniform field raises the finite-volume pressure. -/
public theorem pressure_nonnegative (hd : DataGibbsIsProbability.Stmt)
    (hGKS : GriffithsGinibre.Stmt) (hg : 0 < g) (mass : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ torusPressure N mass g h - torusPressure N mass g 0 := by
  let S : TorusField N → ℝ := fun φ => ∑ x, φ x
  have hD (u : ℝ) := ((hd g hg).2.2 N mass u).1
  have ha (u : ℝ) (φ : TorusField N) : -torusFieldEnergy N mass g u φ =
      -torusFieldEnergy N mass g 0 φ + u * S φ := by
    simp only [torusFieldEnergy, S, zero_mul, sub_zero, neg_sub]
    ring
  have hder (u : ℝ) : HasDerivAt (fun v => torusPressure N mass g v)
      ((∫ φ, S φ ∂torusGibbsField N mass g u) / (N : ℝ) ^ 4) u :=
    (logPartition_derivative hD ha u).div_const ((N : ℝ) ^ 4)
  have hmono : MonotoneOn (fun u => torusPressure N mass g u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u _ => (hder u).continuousAt.continuousWithinAt)
      (fun u _ => (hder u).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]
    intro u hu
    rw [(hder u).deriv, ← data_uniform_eq mass u]
    have hI (x : TorusSite N) : Integrable (fun φ => φ x) (dataTorusGibbs N g (SiteData.uniform mass u)) := by
      simpa only [Fin.prod_univ_one] using ((hd g hg).2.1 N (SiteData.uniform mass u)).2 1 (fun _ => x)
    apply div_nonneg _ (by positivity)
    dsimp only [S]
    rw [integral_finsetSum _ (fun x _ => hI x)]
    apply Finset.sum_nonneg
    intro x _
    simpa only [Fin.prod_univ_one] using ((hGKS g hg).1 N (SiteData.uniform mass u)
      (SiteData.uniform mass u) 1 (fun _ => x) (fun _ => hu.le) (fun _ _ => zero_le_one)).1
  exact sub_nonneg.mpr (hmono le_rfl hh hh)

end FinitePressure

private theorem torus_even {N : ℕ} [NeZero N] (m g h : ℝ) :
    torusPressure N m g (-h) = torusPressure N m g h := by
  have he (φ : TorusField N) : gibbsEnergy N m g (-φ) = gibbsEnergy N m g φ := by
    unfold gibbsEnergy torusGrad
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.neg_apply]
    have hs : (∑ k : Fin 4, (-φ (x + unitSite k) - -φ x) ^ 2) =
        ∑ k : Fin 4, (φ (x + unitSite k) - φ x) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    ring
  have he' (φ : TorusField N) :
      torusFieldEnergy N m g h (-φ) = torusFieldEnergy N m g (-h) φ := by
    simp only [torusFieldEnergy, he, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have hm : MeasurePreserving (fun φ : TorusField N => -φ) volume volume :=
    Measure.measurePreserving_neg _
  have hi := hm.integral_comp (Homeomorph.neg (TorusField N)).measurableEmbedding
    (fun φ => Real.exp (-torusFieldEnergy N m g h φ))
  have hz : torusPartition N m g (-h) = torusPartition N m g h := by
    simpa only [torusPartition, Function.comp_apply, he'] using hi
  simp only [torusPressure, hz]

/-- Spin flip makes the limiting pressure even. -/
public theorem limit_pressure_even (hp : PressureLimit.Stmt) {g : ℝ} (hg : 0 < g) (m h : ℝ) :
    pressure g m (-h) = pressure g m h :=
  tendsto_nhds_unique (hp g hg m (-h)).2.2.1
    ((hp g hg m h).2.2.1.congr fun n => (torus_even (N := n + 1) m g h).symm)

end Phi44.Proofs.Tori
