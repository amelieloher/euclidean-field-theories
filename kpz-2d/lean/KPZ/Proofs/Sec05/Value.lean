module

import KPZ.Proofs.Common.ProductMeasures
public import KPZ.Statements.Sec05.Value
public import KPZ.Statements.Foundations.Value
public import KPZ.Statements.Foundations.Stationary
public import KPZ.Proofs.Sec05.Value.Velocity
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# The value along the flow

The insertion in Lemma 5.2 is integrated by separating the two extra
coordinates from the test coordinates and using permutation invariance.
The companion module supplies both parts of Corollary 5.3.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ

private theorem memLp_top_of_abs_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    MemLp f ⊤ μ :=
  memLp_top_of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => (Real.norm_eq_abs (f x)).trans_le (hB x))

private theorem integral_insertion {n : ℕ} (m : Measure Plane) [IsProbabilityMeasure m]
    (W : Plane → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ x, |W x| ≤ B)
    (g : (Fin n → Plane) → ℝ) (hg : Measurable g) {C : ℝ} (hC : ∀ X, |g X| ≤ C)
    (a b c : ℝ) :
    (∫ X, insertionJet W (fun Y => a * g Y) (fun Y => b * g Y) (fun Y => c * g Y) X
      ∂Measure.pi (fun _ : Fin (n + 2) => m)) =
      ∫ X, (a * ((∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X) +
        (b - n * a) * (∑ i, ∫ z, W (X i - z) ∂m) * g X +
        (c - (2 * n + 1) * b + n * (n + 1) * a) / 2 *
          (∫ y, ∫ z, W (y - z) ∂m ∂m) * g X) ∂Measure.pi (fun _ : Fin n => m) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => m)
  let ν := Measure.pi (fun _ : Fin (n + 2) => m)
  let F (X : Fin n → Plane) (y z : Plane) :=
    a * ((∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X) +
      (b - n * a) * (∑ i, W (X i - y)) * g X +
      (c - (2 * n + 1) * b + n * (n + 1) * a) / 2 * W (y - z) * g X
  have hF {A : Type} [MeasurableSpace A] {ρ : Measure A}
      {X : A → (Fin n → Plane)} {y z : A → Plane}
      (hX : Measurable X) (hy : Measurable y) (hz : Measurable z) :
      MemLp (fun p => F (X p) (y p) (z p)) ⊤ ρ := by
    have hg' := memLp_top_of_abs_bound (hg.comp hX) (fun p => hC (X p)) (μ := ρ)
    have hW' {x y : A → Plane} (hx : Measurable x) (hy : Measurable y) :
        MemLp (fun p => W (x p - y p)) ⊤ ρ :=
      memLp_top_of_abs_bound (hW.comp (hx.sub hy)) (fun p => hB (x p - y p))
    have hXi (i : Fin n) := (measurable_pi_apply i).comp hX
    have h₀ : MemLp (fun p => ∑ i, ∑ j ∈ Finset.Ioi i, W (X p i - X p j)) ⊤ ρ :=
      memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hW' (hXi i) (hXi j)
    have h₁ : MemLp (fun p => ∑ i, W (X p i - y p)) ⊤ ρ :=
      memLp_finsetSum _ fun i _ => hW' (hXi i) hy
    exact (((h₀.mul hg').const_mul a).add ((h₁.const_mul (b - n * a)).mul hg')).add
      (((hW' hy hz).const_mul ((c - (2 * n + 1) * b + n * (n + 1) * a) / 2)).mul hg')
  let raw (X : Fin (n + 2) → Plane) := F (firstPositions X) (X (Fin.natAdd n 0)) (X (Fin.natAdd n 1))
  have hr (σ : Equiv.Perm (Fin (n + 2))) : Integrable (fun X => raw (X ∘ σ)) ν :=
    (hF (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ (Fin.castAdd 2 i)))
      (measurable_pi_apply (σ (Fin.natAdd n 0))) (measurable_pi_apply (σ (Fin.natAdd n 1)))).integrable
      (by simp)
  have he (X : Fin (n + 2) → Plane) :
      insertionJet W (fun Y => a * g Y) (fun Y => b * g Y) (fun Y => c * g Y) X =
      ((Nat.factorial (n + 2) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)), raw (X ∘ σ) := by
    unfold insertionJet
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    dsimp [raw, F, Function.comp_def, firstPositions]
    ring
  change (∫ X, _ ∂ν) = ∫ X, _ ∂μ
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hr σ)]
  simp_rw [show ∀ σ : Equiv.Perm (Fin (n + 2)), (∫ X, raw (X ∘ σ) ∂ν) = ∫ X, raw X ∂ν
    from fun σ => KPZ.integral_pi_permute m σ raw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero (n + 2))), one_mul]
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2) => Plane)
    (finSumFinEquiv : Fin n ⊕ Fin 2 ≃ Fin (n + 2))).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin 2 => Plane)).trans
        ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piFinTwo (fun _ => Plane))))
  have hTwo := measurePreserving_piFinTwo (fun _ : Fin 2 => m)
  have hp : MeasurePreserving
      ((MeasurableEquiv.refl (Fin n → Plane)).prodCongr (MeasurableEquiv.piFinTwo (fun _ => Plane)))
      (μ.prod (Measure.pi (fun _ : Fin 2 => m))) (μ.prod (m.prod m)) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    change Measure.map (Prod.map id (MeasurableEquiv.piFinTwo (fun _ => Plane))) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id hTwo.measurable, Measure.map_id, hTwo.map_eq]
  have hme : MeasurePreserving e ν (μ.prod (m.prod m)) :=
    (hp.comp (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin 2 => m))).comp
      (measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => m) finSumFinEquiv).symm
  let H (p : (Fin n → Plane) × (Plane × Plane)) := F p.1 p.2.1 p.2.2
  have hH : Integrable H (μ.prod (m.prod m)) :=
    (hF measurable_fst measurable_snd.fst measurable_snd.snd).integrable (by simp)
  change (∫ X, H (e X) ∂ν) = _
  rw [hme.integral_comp' H, integral_prod _ hH]
  apply integral_congr_ae
  filter_upwards with X
  have hWX (i : Fin n) : MemLp (fun p : Plane × Plane => W (X i - p.1)) ⊤ (m.prod m) :=
    memLp_top_of_abs_bound (hW.comp (measurable_const.sub measurable_fst)) (fun p => hB _)
  have hWyz : MemLp (fun p : Plane × Plane => W (p.1 - p.2)) ⊤ (m.prod m) :=
    memLp_top_of_abs_bound (hW.comp (measurable_fst.sub measurable_snd)) (fun p => hB _)
  have hsum : MemLp (fun p : Plane × Plane => ∑ i, W (X i - p.1)) ⊤ (m.prod m) :=
    memLp_finsetSum _ fun i _ => hWX i
  have h₁ := ((hsum.const_mul (b - n * a)).mul_const (g X)).integrable (by simp)
  have h₂ := ((hWyz.const_mul ((c - (2 * n + 1) * b + n * (n + 1) * a) / 2)).mul_const
    (g X)).integrable (by simp)
  simp only [H, F]
  let A (_p : Plane × Plane) := a * ((∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X)
  let B₁ (p : Plane × Plane) := (b - n * a) * (∑ i, W (X i - p.1)) * g X
  let C₁ (p : Plane × Plane) :=
    (c - (2 * n + 1) * b + n * (n + 1) * a) / 2 * W (p.1 - p.2) * g X
  have hA : Integrable A (m.prod m) := integrable_const _
  change (∫ p, ((A + B₁) + C₁) p ∂m.prod m) = _
  rw [show (∫ p, (A + B₁ + C₁) p ∂m.prod m) =
      (∫ p, A p ∂m.prod m) + (∫ p, B₁ p ∂m.prod m) + (∫ p, C₁ p ∂m.prod m) from
    (integral_add (hA.add (show Integrable B₁ _ from h₁)) (show Integrable C₁ _ from h₂)).trans
      (congrArg (· + _) (integral_add hA (show Integrable B₁ _ from h₁)))]
  dsimp only [A, B₁, C₁]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_mul_const, integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => (hWX i).integrable (by simp))]
  simp_rw [fun i : Fin n => integral_prod _ ((hWX i).integrable (by simp))]
  rw [integral_prod _ (hWyz.integrable (by simp))]
  simp

private theorem integral_drift {n : ℕ} (m : Measure Plane) [IsProbabilityMeasure m]
    (W : Plane → ℝ) (hW : Measurable W) {M : ℝ} (hWb : ∀ x, |W x| ≤ M)
    (g b : (Fin n → Plane) → ℝ) (hg : Measurable g) (hb : Measurable b)
    {C : ℝ} (hCg : ∀ X, |g X| ≤ C) (hCb : ∀ X, |b X| ≤ C) (a z c θ : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => m)
    let ν := Measure.pi (fun _ : Fin (n + 2) => m)
    let en := (∫ y, ∫ x, W (y - x) ∂m ∂m);
    -(a * ∫ X, b X ∂μ) +
      (∫ X, insertionJet W (fun X => a * g X) (fun X => z * g X)
        (fun X => c * g X) X ∂ν) - θ * en * (a * ∫ X, g X ∂μ) =
      ∫ X, a * (-b X + (∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X) +
        (z - n * a) * (∑ i, ∫ y, W (X i - y) ∂m) * g X +
        (c - (2 * n + 1) * z + n * (n + 1) * a) / 2 * en * g X -
        θ * en * a * g X ∂μ := by
  intro μ ν en
  let U (X : Fin n → Plane) := a * ((∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X) +
    (z - n * a) * (∑ i, ∫ y, W (X i - y) ∂m) * g X +
    (c - (2 * n + 1) * z + n * (n + 1) * a) / 2 * en * g X
  have hinsertion : (∫ X, insertionJet W (fun X => a * g X) (fun X => z * g X)
      (fun X => c * g X) X ∂ν) = ∫ X, U X ∂μ :=
    integral_insertion (m) W hW hWb g hg hCg a z c
  have hgLp : MemLp g ⊤ μ :=
    memLp_top_of_abs_bound hg hCg
  have hbLp : MemLp b ⊤ μ :=
    memLp_top_of_abs_bound hb hCb
  have hpair : MemLp (fun X : Fin n → Plane => ∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j))
      ⊤ μ :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      memLp_top_of_abs_bound (hW.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
        (fun X => hWb (X i - X j))
  have hconv : MemLp (fun X : Fin n → Plane => ∑ i, ∫ y, W (X i - y) ∂m) ⊤ μ := by
    apply memLp_finsetSum
    intro i _
    apply memLp_top_of_abs_bound
    · have hdiff : Measurable (fun p : (Fin n → Plane) × Plane => p.1 i - p.2) :=
        ((measurable_pi_apply i).comp measurable_fst).sub measurable_snd
      exact (hW.comp hdiff).stronglyMeasurable.integral_prod_right'.measurable
    · intro X
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hWb (X i - y))
  have hU : Integrable U μ :=
    ((((hpair.mul hgLp).const_mul a).add ((hconv.const_mul (z - n * a)).mul hgLp)).add
      (hgLp.const_mul _)).integrable (by simp)
  let A (X : Fin n → Plane) := -(a * b X)
  let B (X : Fin n → Plane) := θ * en * a * g X
  have hA : Integrable A μ := ((hbLp.const_mul a).neg).integrable (by simp)
  have hB : Integrable B μ := (hgLp.const_mul _).integrable (by simp)
  have hR : (∫ X,
      a * (-b X + (∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g X) +
        (z - n * a) * (∑ i, ∫ y, W (X i - y) ∂m) * g X +
        (c - (2 * n + 1) * z + n * (n + 1) * a) / 2 * en * g X -
        θ * en * a * g X ∂μ) = ∫ X, ((A + U) - B) X ∂μ := by
    apply integral_congr_ae
    filter_upwards with X
    dsimp only [A, B, U, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hinsertion, hR]
  rw [show (∫ X, ((A + U) - B) X ∂μ) =
    (∫ X, A X ∂μ) + (∫ X, U X ∂μ) - ∫ X, B X ∂μ from
      (integral_sub (hA.add hU) hB).trans (congrArg (· - _) (integral_add hA hU))]
  simp only [A, B, integral_neg, integral_const_mul, mul_assoc]

open Foundations

/-- Lemma 5.2, with the weighted insertion in Section 5.1. -/
public theorem valueAlongFlow_of (h1 : ValueDrift.Stmt) : ValueAlongFlow.Stmt := by
  classical
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh n S T θ hT hTS g b hg hb hbound hperiod hmild
    G hG hGrowth Y m en K pi D
  obtain ⟨hTerminal, hInt, hEq⟩ :=
    h1 η d v l hd hv hdl hlt Ω P ξ hξ h hh n S T θ hT hTS g b hg hb hbound hperiod hmild G hG hGrowth
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let W := torusPotential η d v l
  have hW : Measurable W := (moments_continuous_periodized_pairPotential (v := v) η hd hl).measurable
  have hWb (z : Plane) : |W z| ≤ pairPotential η d v 0 := by
    obtain ⟨hpos, hle⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl z
    rw [abs_of_nonneg (show 0 ≤ W z from hpos)]
    exact hle
  obtain ⟨C, hC⟩ := hbound
  let R (t : ℝ) (ω : Ω) : ℝ := ∫ X,
    G (Y t ω) * (-b t X + (∑ i, ∑ j ∈ Finset.Ioi i, W (X i - X j)) * g t X) +
      (deriv G (Y t ω) - n * G (Y t ω)) * (∑ i, ∫ z, W (X i - z) ∂m t ω) * g t X +
      (iteratedDeriv 2 G (Y t ω) - (2 * n + 1) * deriv G (Y t ω) +
        n * (n + 1) * G (Y t ω)) / 2 * en t ω * g t X -
      θ * en t ω * G (Y t ω) * g t X ∂pi n t ω
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) (ω : Ω)
      (hp : IsPeriodic l (flow η d v ξ 0 t h ω)) : D t ω = R t ω := by
    have hm : IsProbabilityMeasure (m t ω) :=
      (smoothedHeightCalculus _ (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := _) hp) _
        (sub_pos.mpr (ht.2.trans_lt hTS))).1 0
    have hgm : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
    have hbm : Measurable (b t) := hb.comp (measurable_const.prodMk measurable_id)
    exact integral_drift (m t ω) W hW hWb (g t) (b t) hgm hbm
      (fun X => (hC t ht X).1) (fun X => (hC t ht X).2)
      (G (Y t ω)) (deriv G (Y t ω)) (iteratedDeriv 2 G (Y t ω)) θ
  have hae (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P, D t ω = R t ω := by
    filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1).2.2.1] with ω hω
    exact hpoint t ht ω (hω h hh).1
  let H (p : ℝ × Ω) := flow η d v ξ 0 (max 0 p.1) h p.2
  have hH : Measurable H :=
    (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2.comp
      (((measurable_const.max measurable_fst).subtype_mk (h := fun _ => le_max_left _ _)).prodMk
        measurable_const |>.prodMk measurable_snd)
  have hper : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod P, IsPeriodic l (H p) := by
    apply (Measure.ae_prod_iff_ae_ae (hH (Tools.measurableSet_isPeriodic l))).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1).2.2.1] with ω hω
    simpa only [H, max_eq_right ht.1] using (hω h hh).1
  have htime : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod P, p.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hprod : (fun p : ℝ × Ω => K p.1 p.2 * R p.1 p.2) =ᵐ[(volume.restrict (Icc 0 T)).prod P]
      (fun p : ℝ × Ω => K p.1 p.2 * D p.1 p.2) := by
    filter_upwards [hper, htime] with p hp ht
    rw [hpoint p.1 ht p.2 (by simpa only [H, max_eq_right ht.1] using hp)]
  refine ⟨by simpa only [mul_assoc] using hTerminal, hInt.congr hprod, ?_⟩
  simp only [← mul_assoc]
  refine hEq.trans (congrArg (fun q : ℝ => (G 0 * ∫ X, g 0 X ∂Measure.pi (fun _ : Fin n => maximiser S h 0)) + q) ?_)
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact integral_congr_ae ((hae t ⟨ht.1.le, ht.2⟩).mono fun ω hω => congrArg (K t ω * ·) hω.symm)

end KPZ
