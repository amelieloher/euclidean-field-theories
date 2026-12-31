module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Envelopes
public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments
public import SigmaModel.Proofs.Stiff.Inverse.TailMoment
public import SigmaModel.Proofs.Stiff.RegularSize.CutoffMoments

/-! # Coordinate moments for RegularSizeEstimate (P2:L2643–2650)

A Gaussian tail about the minimizer gives the small factor at a mixed leaf.
-/

public section

namespace SigmaModel.RegularSizeEstimate

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

/-- A Gaussian tail with inverse temperature `b` gives the corresponding `b⁻¹/²` moment. -/
theorem scaled_gaussian_moment {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    {p : ℝ≥0} (hp : 0 < p) :
    ∃ K > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ),
      AEStronglyMeasurable f μ → (∀ z, 0 ≤ f z) → ∀ b > 0,
      (∀ u : ℝ, 0 ≤ u → μ {z | u < f z} ≤ ENNReal.ofReal (A * Real.exp (-c*b*u^2))) →
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ K / Real.sqrt b := by
  have hp' : (0 : ℝ) < p := hp
  obtain ⟨C, hC, h⟩ := RegularJetEstimate.moment_of_tail hA hc hp'
  refine ⟨(C+1)^(1/(p : ℝ)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro Ω _ μ f hf hf0 b hb ht
  let s := Real.sqrt b
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hsq : s^2 = b := Real.sq_sqrt hb.le
  have hsf : AEStronglyMeasurable (s • f) μ := hf.const_smul s
  have ht' (u : ℝ) (hu : 0 ≤ u) :
      μ {z | u < (s • f) z} ≤ ENNReal.ofReal (A * Real.exp (-c*u^2)) := by
    have he : {z | u < (s • f) z} = {z | u/s < f z} := by
      ext z
      simpa only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_comm s] using
        (div_lt_iff₀ hs : u / s < f z ↔ u < f z * s).symm
    rw [he]
    refine (ht (u/s) (div_nonneg hu hs.le)).trans_eq ?_
    rw [div_pow, ← hsq, mul_assoc (-c), mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
  have hnorm := h μ (s • f) (fun z => mul_nonneg hs.le (hf0 z)) hsf.aemeasurable ht'
  have hsLp : eLpNorm (s • f) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal ((C+1)^(1/(p : ℝ))) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp.ne') ENNReal.coe_ne_top hsf,
      ENNReal.coe_toReal]
    have he : (fun z => ‖(s • f) z‖ₑ ^ (p : ℝ)) =
        fun z => ENNReal.ofReal (((s • f) z) ^ (p : ℝ)) := by
      funext z
      have h0 : 0 ≤ (s • f) z := mul_nonneg hs.le (hf0 z)
      rw [Real.enorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 hp'.le]
    rw [he, ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ C+1 by positivity) (by positivity)]
    exact ENNReal.rpow_le_rpow
      (hnorm.trans (ENNReal.ofReal_le_ofReal (by linarith))) (by positivity)
  have hsm : MemLp (s • f) (p : ℝ≥0∞) μ :=
    memLp_iff.mpr (lt_of_le_of_lt hsLp ENNReal.ofReal_lt_top)
  have hrecover : s⁻¹ • (s • f) = f := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨hrecover ▸ hsm.const_smul s⁻¹, ?_⟩
  have hbnd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsLp
  rw [ENNReal.toReal_ofReal (by positivity)] at hbnd
  have hsLp' : euclidLp μ p (s • f) = s * euclidLp μ p f := by
    simpa only [Pi.smul_def, smul_eq_mul, abs_of_pos hs] using
      GaussianFreeEnergy.euclidLp_const_mul' (μ := μ) p s f
  change euclidLp μ p (s • f) ≤ _ at hbnd
  rw [hsLp'] at hbnd
  exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hbnd)

/-- At a site near a small minimizer the coordinate moment gains one power of the radius. -/
theorem coordinate_moment_of_minimum {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    {p : ℝ≥0} (hp : 1 ≤ p) :
    ∃ K > 0, ∀ {g : Grid} {d : ℕ} (μ : Measure (EuclidCoords g.X d))
      [IsProbabilityMeasure μ] (zstar : EuclidCoords g.X d) {τ b : ℝ},
      0 < τ → (τ^2)⁻¹ ≤ b → ∀ x : g.X, ‖euclidSite zstar x‖ ≤ τ →
      (∀ u : ℝ, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (A * Real.exp (-c*b*u^2))) →
      MemLp (fun z => ‖euclidSite z x‖) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => ‖euclidSite z x‖) ≤ K * τ := by
  obtain ⟨K, hK, h⟩ := scaled_gaussian_moment hA hc (zero_lt_one.trans_le hp)
  refine ⟨K+1, by positivity, ?_⟩
  intro g d μ hμ zstar τ b hτ hb x hx ht
  let f := fun z => ‖euclidSite (z-zstar) x‖
  let zc := fun z : EuclidCoords g.X d => ‖euclidSite z x‖
  have hb' : 0 < b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le hb
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb'
  have hf : Continuous f := ((EuclidPair.site_continuous x).comp
    (continuous_id.sub continuous_const)).norm
  have hzc : AEStronglyMeasurable zc μ := (EuclidPair.site_continuous x).norm.aestronglyMeasurable
  obtain ⟨hfLp, hfB⟩ := h μ f hf.aestronglyMeasurable (fun _ => norm_nonneg _) b hb' ht
  have hle (z) : ‖zc z‖ ≤ f z + τ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [zc, f]
    rw [EuclidPair.site_sub]
    have ht0 : ‖euclidSite z x‖ ≤
        ‖euclidSite z x - euclidSite zstar x‖ + ‖euclidSite zstar x‖ :=
      norm_le_norm_sub_add (euclidSite z x) (euclidSite zstar x)
    linarith
  have hm : MemLp (fun z => f z + τ) (p : ℝ≥0∞) μ := hfLp.add (memLp_const τ)
  refine ⟨hm.mono' hzc (ae_of_all _ hle), ?_⟩
  have hconst : euclidLp μ p (fun _ => τ) = τ := by
    rw [euclidLp, eLpNorm_const _ (by exact_mod_cast (zero_lt_one.trans_le hp).ne')
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, toReal_enorm,
      Real.norm_of_nonneg hτ.le]
  have hmono : euclidLp μ p zc ≤ euclidLp μ p (fun z => f z + τ) :=
    ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_real hzc hle)
  have hrec : (Real.sqrt b)⁻¹ ≤ τ := by
    have he : (τ ^ 2)⁻¹ = (τ⁻¹)^2 := by rw [inv_pow]
    have hsq : (τ⁻¹)^2 ≤ (Real.sqrt b)^2 := by rwa [Real.sq_sqrt hb'.le, ← he]
    exact inv_le_comm₀ hs hτ |>.mpr ((sq_le_sq₀ (by positivity) hs.le).mp hsq)
  calc
    _ ≤ _ := hmono
    _ ≤ euclidLp μ p f + τ := by
      simpa only [hconst] using
        GaussianFreeEnergy.euclidLp_add_le' hp hfLp (memLp_const τ)
    _ ≤ (K+1) * τ := by
      rw [add_mul, one_mul]
      exact add_le_add (hfB.trans (by
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrec hK.le)) le_rfl

/-- The weighted local second moments of the coordinates are summable at a block. -/
theorem siteWeight_moment {g : Grid} {d : ℕ} {p : ℝ≥0} (hp : 1 ≤ p)
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
    {r K S : ℝ} {Y : g.Y}
    (hsite : ∀ x, MemLp (fun z => ‖euclidSite z x‖) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => ‖euclidSite z x‖) ≤ K)
    (hmass : ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S) :
    MemLp (fun z => siteWeight r z Y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => siteWeight r z Y) ≤ 1 + K^2*S := by
  classical
  let w (x : g.X) := Real.exp (-r * siteDist Y (g.index x))
  let f (x : g.X) (z : EuclidCoords g.X d) := w x * ‖euclidSite z x‖^2
  have hsite' (x : g.X) : MemLp (fun z => ‖euclidSite z x‖^2) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ‖euclidSite z x‖^2) ≤ K^2 := by
    obtain ⟨hm, hb⟩ := hsite x
    obtain ⟨hms, hs⟩ := ConditionalInverse.norm_pow_moment (p := p) (k := 2)
      (by decide) (by simpa only [Nat.cast_ofNat] using hm :
        MemLp (fun z => ‖euclidSite z x‖) (((2 : ℕ) : ℝ≥0)*p : ℝ≥0) μ)
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Nat.cast_ofNat] at hms hs
    exact ⟨hms, hs.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg hb _)⟩
  have hf (x : g.X) : MemLp (f x) (p : ℝ≥0∞) μ := (hsite' x).1.const_smul (w x)
  have hb (x : g.X) : euclidLp μ p (f x) ≤ w x * K^2 := by
    dsimp only [f]
    rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hsite' x).2 (Real.exp_nonneg _)
  have hsum := memLp_finsetSum Finset.univ (fun x _ => hf x)
  have hconst : euclidLp μ p (fun _ => (1 : ℝ)) = 1 := by
    rw [euclidLp, eLpNorm_const _ (by exact_mod_cast (zero_lt_one.trans_le hp).ne')
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, toReal_enorm]
    exact norm_one
  refine ⟨(memLp_const (1 : ℝ)).add hsum, ?_⟩
  calc
    _ ≤ 1 + euclidLp μ p (fun z => ∑ x, f x z) := by
      simpa only [hconst, siteWeight, f, w] using
        GaussianFreeEnergy.euclidLp_add_le' hp (memLp_const 1) hsum
    _ ≤ 1 + ∑ x, euclidLp μ p (f x) := by
      exact add_le_add le_rfl (GaussianFreeEnergy.euclidLp_sum_le' hp _ _ (fun x _ => hf x))
    _ ≤ 1 + K^2*S := by
      apply add_le_add le_rfl
      refine (Finset.sum_le_sum fun x _ => hb x).trans ?_
      rw [← Finset.sum_mul, mul_comm (K^2) S]
      exact mul_le_mul_of_nonneg_right hmass (sq_nonneg _)

/-- Multiply two moment bounds while halving the moment order. -/
theorem half_order_product_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} {f g : Ω → ℝ}
    (hf : MemLp f ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    (hg : MemLp g ((2*p : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun z => f z * g z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z * g z) ≤ euclidLp μ (2*p) f * euclidLp μ (2*p) g := by
  let : ENNReal.HolderTriple ((2*p : ℝ≥0) : ℝ≥0∞) ((2*p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    rw [ENNReal.coe_mul, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
      (Or.inl (by simp)), ← add_mul]
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num, ENNReal.inv_two_add_inv_two, one_mul]
  refine ⟨hf.fun_mul hg, ?_⟩
  rw [euclidLp, euclidLp, euclidLp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- A pointwise cutoff and site weight envelope gives a volume-independent moment bound. -/
theorem moment_of_cutoff_envelope {g : Grid} {d k : ℕ}
    {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0} {A B E τ r : ℝ}
    (I : Fin k → g.X ⊕ g.Y) (Y : g.Y) {f : EuclidCoords g.X d → ℝ}
    (hf : AEStronglyMeasurable f μ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcut : MemLp (fun z => cutLoss τ z I) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => cutLoss τ z I) ≤ 2)
    (hsite : MemLp (fun z => siteWeight r z Y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => siteWeight r z Y) ≤ B)
    (hb : ∀ z, |f z| ≤ A * cutLoss τ z I * siteWeight r z Y * E) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ 2*A*B*E := by
  obtain ⟨hprod, hprodB⟩ := half_order_product_moment hcut.1 hsite.1
  let w (z : EuclidCoords g.X d) := (A*E) * (cutLoss τ z I * siteWeight r z Y)
  have hw : MemLp w (p : ℝ≥0∞) μ := hprod.const_smul (A*E)
  have hle (z) : ‖f z‖ ≤ w z := by
    rw [Real.norm_eq_abs]
    exact (hb z).trans_eq (by dsimp only [w]; ring)
  refine ⟨hw.mono' hf (ae_of_all _ hle), ?_⟩
  have hW : euclidLp μ p f ≤ euclidLp μ p w :=
    ENNReal.toReal_mono hw.eLpNorm_ne_top (eLpNorm_mono_real hf hle)
  refine hW.trans ?_
  dsimp only [w]
  rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_nonneg (mul_nonneg hA hE)]
  have hpB : euclidLp μ p (fun z => cutLoss τ z I * siteWeight r z Y) ≤ 2 * B :=
    hprodB.trans (mul_le_mul hcut.2 hsite.2 ENNReal.toReal_nonneg (by norm_num))
  exact (mul_le_mul_of_nonneg_left hpB (mul_nonneg hA hE)).trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
