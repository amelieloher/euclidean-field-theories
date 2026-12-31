module

public import SigmaModel.Proofs.Stiff.RegularSize.MixedQuadratic
public import SigmaModel.Proofs.Stiff.RegularSize.PotentialAddition
public import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments

/-! # Small mixed leaves in the regular potential (P2:L2647–2652) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

/-- The pointwise bound on a degree-one coefficient transfers to an `Lp` bound
with the same small radius as the local coordinate moments. -/
theorem moment_of_homogeneous_siteWeight {g : Grid} {d : ℕ} {p : ℝ≥0}
    (hp : 1 ≤ p) {μ : Measure (EuclidCoords g.X d)} (Y : g.Y) {r A K S : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    {f : EuclidCoords g.X d → ℝ} (hf : ∀ t : ℝ, ∀ z, f (t • z) = t*f z)
    (hfm : AEStronglyMeasurable f μ) (hb : ∀ z, |f z| ≤ A * siteWeight r z Y)
    (hsite : ∀ x, MemLp (fun z => ‖euclidSite z x‖) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ‖euclidSite z x‖) ≤ K)
    (hmass : ∑ x : g.X, Real.exp (-(r/2) * siteDist Y (g.index x)) ≤ S) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ 2*A*K*S := by
  let w (x : g.X) := Real.exp (-(r/2) * siteDist Y (g.index x))
  let g₁ (x : g.X) (z : EuclidCoords g.X d) := w x * ‖euclidSite z x‖
  let G (z : EuclidCoords g.X d) := (2*A) * ∑ x, g₁ x z
  have hmem (x : g.X) : MemLp (g₁ x) p μ := (hsite x).1.const_smul (w x)
  have hM : MemLp G p μ :=
    (memLp_finsetSum Finset.univ fun x _ => hmem x).const_smul (2*A)
  have hle (z) : ‖f z‖ ≤ G z := by
    rw [Real.norm_eq_abs]
    exact homogeneous_siteWeight_bound Y hA hf hb z
  refine ⟨hM.mono' hfm (ae_of_all _ hle), ?_⟩
  have hnorm (x : g.X) : euclidLp μ p (g₁ x) ≤ w x * K := by
    dsimp only [g₁]
    rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hsite x).2 (Real.exp_nonneg _)
  calc
    _ ≤ euclidLp μ p G := ENNReal.toReal_mono hM.eLpNorm_ne_top (eLpNorm_mono_real hfm hle)
    _ = 2*A*euclidLp μ p (fun z => ∑ x, g₁ x z) := by
      dsimp only [G]
      rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_nonneg (by positivity)]
    _ ≤ 2*A*(∑ x, w x*K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (GaussianFreeEnergy.euclidLp_sum_le' hp _ _ (fun x _ => hmem x)).trans ?_
      exact Finset.sum_le_sum fun x _ => hnorm x
    _ ≤ 2*A*K*S := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass hK)
        (by positivity : 0 ≤ 2*A)).trans_eq (by ring)

/-- The regular family, Taylor remainder and uncut quadratic give an exact
identity of jets, so the uncut coefficient can be bounded at a reference radius. -/
theorem conditional_quad_jet_from_comparison {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (z : EuclidCoords g.X d)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (hW : ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (hQ : ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.quad (D.localFrame V E V') (euclidSite p.2)) p.1)
      (fun y => (V y : Amb (d+1)), z)) :
    conditionalJet (fun V' z => D.quad (D.localFrame V E V') (euclidSite z)) V z I v =
      conditionalJet (D.family V E none) V z I v -
        conditionalJet (conditionalRemainder D V E) V z I v := by
  rw [show conditionalRemainder D V E =
      D.family V E none - (fun V' z => D.quad (D.localFrame V E V') (euclidSite z)) from rfl,
      conditionalJet_sub _ _ V z I v hW hQ, sub_sub_cancel]

private theorem siteWeight_ge_one {g : Grid} {d : ℕ} (r : ℝ) (Y : g.Y)
    (z : EuclidCoords g.X d) : 1 ≤ siteWeight r z Y := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private theorem siteWeight_antitone {g : Grid} {d : ℕ} {r r' : ℝ} (h : r ≤ r') (Y : g.Y)
    (z : EuclidCoords g.X d) : siteWeight r' z Y ≤ siteWeight r z Y := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))) (sq_nonneg _)

/-- The quadratic coefficient at a larger fixed radius is bounded by the
reference potential and its Taylor remainder. The bound has no dependence on
the radius of the original conditional law. -/
theorem reference_quad_pointwise {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    {τ₁ rT rW C₁ C₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ' : τ₁ ≤ 1) (hk : k ≤ 4)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (Y : g.Y)
    (hV : V ∈ chart (2*D.tests.τ))
    (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    (hE : Stiff.IsFrame (D.pred V) E)
    (hW : ∀ z, ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => (quadraticAtRadius D τ₁).family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (hWB : ∀ z,
      |conditionalJet ((quadraticAtRadius D τ₁).family V E none) V z I v| ≤
        C₁ * cutLoss τ₁ z I * siteWeight rW z Y * Real.exp (-rW * diameter (blockLabel g ∘ I)))
    (hTB : ∀ z,
      |conditionalJet (conditionalRemainder (quadraticAtRadius D τ₁) V E) V z I v| ≤
        C₂ * τ₁^(4-k) * Real.exp (-rT * diameter (blockLabel g ∘ I))) :
    ∀ z, |conditionalJet (fun V' z => D.quad (D.localFrame V E V') (euclidSite z))
        V z I v| ≤
      (C₁*(τ₁^8)⁻¹ + C₂) * Real.exp (-(min rT rW) * diameter (blockLabel g ∘ I)) *
        siteWeight (min rT rW) z Y := by
  intro z
  let a := min rT rW
  have hQ := (ambient_quad_smooth D hV hpred hE z).of_le
    (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
  have hside : Real.exp (-rW * diameter (blockLabel g ∘ I)) ≤
      Real.exp (-a * diameter (blockLabel g ∘ I)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
  have hside' : Real.exp (-rT * diameter (blockLabel g ∘ I)) ≤
      Real.exp (-a * diameter (blockLabel g ∘ I)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
  have hcut := cutLoss_le_inverse_eight hτ₁ hτ' (hk.trans (by decide : 4 ≤ 8)) z I
  have hpow : τ₁^(4-k) ≤ 1 := pow_le_one₀ hτ₁.le hτ'
  have h₁ := hWB z
  have h₂ := hTB z
  have hWs := siteWeight_ge_one a Y z
  have hWn := siteWeight_ge_one rW Y z
  rw [← quadraticAtRadius_quad D τ₁ V E,
    conditional_quad_jet_from_comparison _ V E z I v (hW z) (by
      simpa only [quadraticAtRadius, withQuadratic, ConditionalData.quad,
        ConditionalData.localFrame, ConditionalData.pred] using hQ)]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ ≤ C₁*(τ₁^8)⁻¹ * siteWeight a z Y * Real.exp (-a * diameter (blockLabel g ∘ I)) +
        C₂ * 1 * Real.exp (-a * diameter (blockLabel g ∘ I)) := by
      gcongr
      exact siteWeight_antitone (min_le_right _ _) Y z
    _ ≤ _ := by
      have h := le_mul_of_one_le_right
        (by positivity : 0 ≤ C₂ * Real.exp (-a * diameter (blockLabel g ∘ I))) hWs
      linarith only [h, show (C₁ * (τ₁ ^ 8)⁻¹ + C₂) *
        Real.exp (-a * diameter (blockLabel g ∘ I)) * siteWeight a z Y =
        C₁*(τ₁^8)⁻¹ * siteWeight a z Y * Real.exp (-a * diameter (blockLabel g ∘ I)) +
        C₂ * Real.exp (-a * diameter (blockLabel g ∘ I)) * siteWeight a z Y by ring]

/-- The regular mixed leaf combines the quartic Taylor gain with the small
coordinate moment of the moving-frame quadratic. -/
theorem regular_mixed_leaf_moment {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (j : Fin k) (x : g.X) (hj : I j = .inl x) (hi : ∀ i ≠ j, ∃ Y, I i = .inr Y)
    {p : ℝ≥0} (hp : 1 ≤ p) {μ : Measure (EuclidCoords g.X d)} [IsProbabilityMeasure μ]
    {r s₀ C₁ C₂ K S : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hτ : 0 ≤ D.tests.τ)
    (hW : ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (hTR : ∀ z, |conditionalJet (conditionalRemainder D V E) V z I v| ≤
      C₁ * D.tests.τ * Real.exp (-r * diameter (blockLabel g ∘ I)))
    (hQR : ∀ z, |conditionalJet (fun V' z => D.quad (D.localFrame V E V') (euclidSite z))
        V z I v| ≤ C₂ * Real.exp (-r * diameter (blockLabel g ∘ I)) * siteWeight s₀ z (g.index x))
    (hcoord : ∀ x, MemLp (fun z => ‖euclidSite z x‖) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ‖euclidSite z x‖) ≤ K * D.tests.τ)
    (hmass : ∑ y : g.X, Real.exp (-(s₀/2) * siteDist (g.index x) (g.index y)) ≤ S) :
    let f := fun z => conditionalJet (D.family V E none) V z I v
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ (C₁+2*C₂*K*S) * D.tests.τ * Real.exp (-r * diameter (blockLabel g ∘ I)) := by
  intro f
  let qF := fun V' (z : EuclidCoords g.X d) => D.quad (D.localFrame V E V') (euclidSite z)
  let a (z : EuclidCoords g.X d) := conditionalJet qF V z I v
  let b (z : EuclidCoords g.X d) := conditionalJet (conditionalRemainder D V E) V z I v
  let e := Real.exp (-r * diameter (blockLabel g ∘ I))
  have he : 0 ≤ e := Real.exp_nonneg _
  have hQ := ambient_quad_smooth D hV hpred hE
  have hQm : AEStronglyMeasurable a μ :=
    (conditionalJet_continuous qF V I v hQ).aestronglyMeasurable
  obtain ⟨ham, hab⟩ := moment_of_homogeneous_siteWeight hp (g.index x)
    (mul_nonneg hC₂ he) (mul_nonneg hK hτ) (conditional_quad_single_fine_smul D hV hpred hE
      I v j x hj hi) hQm hQR hcoord hmass
  have hbsm (z : EuclidCoords g.X d) : ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z) := by
    change ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => (D.family V E none - qF) V' p.2) p.1) _
    rw [family_ambient_sub]
    exact (hW z).sub (hQ z)
  have hbm : AEStronglyMeasurable b μ :=
    (conditionalJet_continuous _ V I v hbsm).aestronglyMeasurable
  let β := C₁ * D.tests.τ * e
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hbmem : MemLp b (p : ℝ≥0∞) μ :=
    (memLp_const β).mono' hbm (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hTR z)
  have hbb : euclidLp μ p b ≤ β := by
    refine (ENNReal.toReal_mono (memLp_const (p := (p : ℝ≥0∞)) (μ := μ) β).eLpNorm_ne_top
      (eLpNorm_mono_real hbm fun z => by simpa only [Real.norm_eq_abs] using hTR z)).trans_eq ?_
    rw [eLpNorm_const _ (by exact_mod_cast (zero_lt_one.trans_le hp).ne')
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one,
      toReal_enorm, Real.norm_of_nonneg hβ]
  have hf : f = fun z => a z + b z := by
    funext z
    have h := conditional_quad_jet_from_comparison D V E z I v
      ((hW z).of_le (by simp)) ((hQ z).of_le (by simp))
    change a z = f z - b z at h
    linarith
  rw [hf]
  refine ⟨ham.add hbmem, (GaussianFreeEnergy.euclidLp_add_le' hp ham hbmem).trans ?_⟩
  exact (add_le_add hab hbb).trans_eq (by dsimp only [e, β]; ring)

end SigmaModel.RegularSizeEstimate
