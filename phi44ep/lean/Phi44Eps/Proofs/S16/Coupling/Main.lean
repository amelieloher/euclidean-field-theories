module

public import Phi44Eps.Statements.S16.Size
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Coupling
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S16.Coupling.Mean
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The coupling of two bases with the same length

Paper `paper/phi44eps.tex`, Lemma 16.2(iii), line 6097, proof line 6119. The target is `obsNaturalSizeCoupling`. The ordered coupling `h ↦ T(h)` couples the spins for all fields at once, so
the laws for `h`, `h'` and `h ∨ h'` are on one space and no gluing is needed. On the product with a space that carries the noise `ζ` of the chain one puts `φ = T(h)`,
`h_s = h + D_{s,R} φ + ζ_s`, and the same with `h'` and the same noise.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ObsCoupling

/-! ### Chains with a given noise -/

/-- The observations `h_r = h + D_r φ + ζ_r` on a product space: the field reads the first factor and the noise the second one. -/
private def chainObs {X F Ω : Type} [Fintype X] (D : ℝ → Matrix X X ℝ) (h : X → ℝ) (Φ : F → X → ℝ) (ζ : ℝ → Ω → X → ℝ) (r : ℝ) (q : F × Ω) : X → ℝ :=
  h + D r *ᵥ Φ q.1 + ζ r q.2

private theorem isGaussianNoise_snd {X F Ω : Type} [MeasurableSpace F] [MeasurableSpace Ω] {μ : Measure F} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hm : ∀ r ∈ S, Measurable (ζ r)) (h : IsGaussianNoise S C ζ P) :
    IsGaussianNoise S C (fun r (q : F × Ω) => ζ r q.2) (μ.prod P) := by
  have hs : MeasurePreserving (Prod.snd : F × Ω → Ω) (μ.prod P) P := measurePreserving_snd
  have hx (r : ℝ) (hr : r ∈ S) (x : X) : Measurable fun ω => ζ r ω x := (measurable_pi_apply x).comp (hm r hr)
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, fun r hr x => ?_, fun r hr r' hr' x y => ?_, hs.quasiMeasurePreserving.ae h.continuous⟩
  · exact (h.gaussian.hasGaussianLaw I).aemeasurable.comp_quasiMeasurePreserving hs.quasiMeasurePreserving
  · have hI := (h.gaussian.hasGaussianLaw I).isGaussian_map
    have hIm : Measurable fun ω => I.restrict fun p : S × X => ζ p.1 ω p.2 := Measurable.of_eval fun p => hx _ p.1.1.2 _
    rw [← hs.map_eq, Measure.map_map hIm hs.measurable] at hI
    exact hI
  · rw [← h.mean_zero r hr x, ← hs.map_eq, integral_map hs.measurable.aemeasurable (hx r hr x).aestronglyMeasurable, hs.map_eq]
  · rw [← h.covariance r hr r' hr' x y]
    conv_rhs => rw [← hs.map_eq]
    rw [covariance_map_fun (hx r hr x).aestronglyMeasurable (hx r' hr' y).aestronglyMeasurable hs.measurable.aemeasurable]

/-- A field on one space and a noise on another one give a chain on the product. -/
private theorem isObservations_prod {X F Ω : Type} [Fintype X] [MeasurableSpace F] [MeasurableSpace Ω] {Q : Measure F} [IsProbabilityMeasure Q] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℝ≥0∞} {D : ℝ → Matrix X X ℝ} {ζ : ℝ → Ω → X → ℝ} (hm : ∀ r ∈ chainLengths R, Measurable (ζ r))
    (hζ : IsGaussianNoise (chainLengths R) (fun r r' => D (max r r')) ζ P) {μ : Measure (X → ℝ)} {Φ : F → X → ℝ} (hΦ : Measurable Φ) (hμ : Q.map Φ = μ) (h : X → ℝ) :
    IsObservations R D μ h (fun q : F × Ω => Φ q.1) (chainObs D h Φ ζ) (Q.prod P) := by
  have he : obsNoise D (fun _ => h) (fun q : F × Ω => Φ q.1) (chainObs D h Φ ζ) = fun r (q : F × Ω) => ζ r q.2 := by
    funext r q x
    simp only [obsNoise, chainObs, Pi.add_apply, Matrix.mulVec, dotProduct, tsum_fintype]
    ring
  refine ⟨inferInstance, hΦ.comp measurable_fst, fun r hr => ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun φ : X → ℝ => h + D r *ᵥ φ := (by fun_prop : Continuous fun φ : X → ℝ => h + D r *ᵥ φ).measurable
    exact (h1.comp (hΦ.comp measurable_fst)).add ((hm r hr).comp measurable_snd)
  · have h1 : (Q.prod P).map Prod.fst = Q := measurePreserving_fst.map_eq
    rw [← hμ]
    conv_rhs => rw [← h1, Measure.map_map hΦ measurable_fst]
    rfl
  · rw [he]
    exact isGaussianNoise_snd hm hζ
  · rw [he]
    have hp : Measurable (obsPath ζ (chainLengths R)) := Measurable.of_eval fun r => hm r r.2
    exact indepFun_prod hΦ hp

/-! ### Entries of the windows, and the distance of the spins -/

private theorem window_nonneg {N : ℕ} [NeZero N] {ε s : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : s ∈ chainLengths R) (x y : TorusSite N) :
    0 ≤ torusWindowMatrix N ε s R x y := by
  rcases hs.2.lt_or_eq with h | h
  · exact ObsEnergy.torusWindowMatrix_nonneg hε (by linarith) hs.1 h x y
  · rw [← h, ObsLaws.window_self hs.1]
    exact le_rfl

private theorem integral_abs_sub_le {X Ω : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) [MeasurableSpace Ω]
    {P : Measure Ω} {T : (X → ℝ) → Ω → X → ℝ} (hm : ∀ h, Measurable (T h)) (hT : ∀ h, P.map (T h) = ferroLaw g b J h) (hmono : ∀ ω, ∀ h h' : X → ℝ, h ≤ h' → T h ω ≤ T h' ω)
    (h h' : X → ℝ) (x : X) :
    Integrable (fun ω => |T h ω x - T h' ω x|) P ∧ ∫ ω, |T h ω x - T h' ω x| ∂P ≤ ∑ y, fieldCov (ferroLaw g b J 0) x y * |h y - h' y| := by
  have hi (k : X → ℝ) : Integrable (fun ω => T k ω x) P := by
    have hP := isProbabilityMeasure_ferroLaw hgb.1 b J k
    have h1 : Integrable (fun φ : X → ℝ => φ x) (P.map (T k)) := by
      rw [hT k]
      exact (memLp_spin hgb.1 b J k x).integrable one_le_two
    exact h1.comp_measurable (hm k)
  have hmean (k : X → ℝ) : ∫ ω, T k ω x ∂P = fieldMean (ferroLaw g b J k) x := by
    rw [fieldMean, ← hT k, integral_map (hm k).aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
  have hsup (k : X → ℝ) (hk : k ≤ h ⊔ h') : ∫ ω, (T (h ⊔ h') ω x - T k ω x) ∂P ≤ ∑ y, fieldCov (ferroLaw g b J 0) x y * ((h ⊔ h') y - k y) := by
    rw [integral_sub (hi _) (hi _), hmean, hmean]
    have h1 := fieldMean_sub_le hgb hJ k (sub_nonneg.2 hk) x
    rwa [add_sub_cancel] at h1
  refine ⟨((hi h).sub (hi h')).abs, ?_⟩
  calc ∫ ω, |T h ω x - T h' ω x| ∂P ≤ ∫ ω, ((T (h ⊔ h') ω x - T h ω x) + (T (h ⊔ h') ω x - T h' ω x)) ∂P := by
        refine integral_mono ((hi h).sub (hi h')).abs (((hi _).sub (hi _)).add ((hi _).sub (hi _))) fun ω => ?_
        have h1 := hmono ω h (h ⊔ h') le_sup_left x
        have h2 := hmono ω h' (h ⊔ h') le_sup_right x
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ ≤ (∑ y, fieldCov (ferroLaw g b J 0) x y * ((h ⊔ h') y - h y)) + ∑ y, fieldCov (ferroLaw g b J 0) x y * ((h ⊔ h') y - h' y) := by
        refine (integral_add ((hi _).sub (hi _)) ((hi _).sub (hi _))).trans_le ?_
        exact add_le_add (hsup h le_sup_left) (hsup h' le_sup_right)
    _ = ∑ y, fieldCov (ferroLaw g b J 0) x y * |h y - h' y| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_add, Pi.sup_apply]
        congr 1
        rcases le_total (h y) (h' y) with h1 | h1
        · rw [sup_eq_right.2 h1, abs_of_nonpos (sub_nonpos.2 h1)]
          ring
        · rw [sup_eq_left.2 h1, abs_of_nonneg (sub_nonneg.2 h1)]
          ring

end ObsCoupling

open ObsCoupling in
/-- **Lemma 16.2(iii), Natural size, coupling** (`Phi44Eps.ObsNaturalSize.partCoupling.Stmt`, line 6097). -/
theorem obsNaturalSizeCoupling : Phi44Eps.ObsNaturalSize.partCoupling.Stmt := by
  intro M hM R h h' hb hb'
  have hg := hM.param
  have hJ : IsFerromagnetic (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) := ((interactionIncreases M.ε ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).2.2 M.N).1 R hb.chain.pos
  obtain ⟨F, _, Q, T, hQ, hTm, hTl, hmono⟩ := orderedCoupling (TorusSite M.N) M.g (-M.lam) _ hg hJ
  obtain ⟨Ω, _, P, φ₀, H₀, hch⟩ := observationChainExists.1 M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb.chain
  have hP := hch.isProbabilityMeasure
  have hT (k : M.Fld) : Measurable (T k) := hTm.comp measurable_prodMk_left
  let D (s : ℝ) : M.Mat := M.window s R
  let ζ : ℝ → Ω → M.Fld := obsNoise (fun s => D s) (fun _ => h) φ₀ H₀
  have hζm (r : ℝ) (hr : r ∈ chainLengths R) : Measurable (ζ r) := by
    refine Measurable.of_eval fun x => ?_
    simp only [ζ, obsNoise, tsum_fintype]
    exact (((measurable_pi_apply x).comp (hch.measurable_obs r hr)).sub_const _).sub
      (Finset.measurable_fun_sum _ fun y _ => ((measurable_pi_apply y).comp hch.measurable_field).const_mul _)
  have hD (s : ℝ) (hs : s ∈ chainLengths R) (x y : TorusSite M.N) : 0 ≤ D s x y := window_nonneg hM.ε_nonneg hM.ε_le hs x y
  have hdist (x : TorusSite M.N) := integral_abs_sub_le hg hJ hT (fun k => (hTl k).map_eq) hmono h h' x
  have hfst : MeasurePreserving (Prod.fst : F × Ω → F) (Q.prod P) Q := measurePreserving_fst
  have hφ (x : TorusSite M.N) : Integrable (fun ω : F × Ω => |T h ω.1 x - T h' ω.1 x|) (Q.prod P) ∧
      ∫ ω : F × Ω, |T h ω.1 x - T h' ω.1 x| ∂Q.prod P ≤ (M.cov R *ᵥ absField (h - h')) x := by
    refine ⟨hfst.integrable_comp_of_integrable (hdist x).1, ?_⟩
    have h1 := integral_map (μ := Q.prod P) hfst.measurable.aemeasurable (f := fun ω => |T h ω x - T h' ω x|) (by
      rw [hfst.map_eq]
      exact (hdist x).1.aestronglyMeasurable)
    rw [hfst.map_eq] at h1
    rw [← h1]
    exact (hdist x).2
  have hdiff (s : ℝ) (ω : F × Ω) (x : TorusSite M.N) :
      chainObs D h (T h) ζ s ω x - chainObs D h' (T h') ζ s ω x = (h x - h' x) + ∑ y, D s x y * (T h ω.1 y - T h' ω.1 y) := by
    simp only [chainObs, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨F × Ω, inferInstance, Q.prod P, fun ω => T h ω.1, fun ω => T h' ω.1, chainObs D h (T h) ζ, chainObs D h' (T h') ζ,
    isObservations_prod hζm hch.noise (hT h) (hTl h).map_eq h, isObservations_prod hζm hch.noise (hT h') (hTl h').map_eq h', hφ, fun s hs x => ?_, fun hh => ae_of_all _ fun ω => ?_⟩
  · have hsum : Integrable (fun ω : F × Ω => |h x - h' x| + ∑ y, D s x y * |T h ω.1 y - T h' ω.1 y|) (Q.prod P) :=
      (integrable_const _).add (integrable_finsetSum _ fun y _ => (hφ y).1.const_mul _)
    have hle (ω : F × Ω) : |chainObs D h (T h) ζ s ω x - chainObs D h' (T h') ζ s ω x| ≤ |h x - h' x| + ∑ y, D s x y * |T h ω.1 y - T h' ω.1 y| := by
      rw [hdiff]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)))
      rw [abs_mul, abs_of_nonneg (hD s hs x y)]
    have hmeas : Measurable fun ω : F × Ω => |chainObs D h (T h) ζ s ω x - chainObs D h' (T h') ζ s ω x| := by
      simp only [hdiff]
      have hTy (k : M.Fld) (y : TorusSite M.N) : Measurable fun ω : F × Ω => T k ω.1 y := (measurable_pi_apply y).comp ((hT k).comp measurable_fst)
      have h1 : Measurable fun ω : F × Ω => ∑ y, D s x y * (T h ω.1 y - T h' ω.1 y) := Finset.measurable_fun_sum _ fun y _ => ((hTy h y).sub (hTy h' y)).const_mul _
      exact continuous_abs.measurable.comp (h1.const_add _)
    have hint := hsum.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_abs] using hle ω)
    refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun y _ => (hφ y).1.const_mul _), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun y _ => (hφ y).1.const_mul _, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hφ y).2 (hD s hs x y)
  · refine ⟨hmono ω.1 h h' hh, fun s hs x => sub_nonpos.1 ?_⟩
    rw [hdiff]
    exact add_nonpos (sub_nonpos.2 (hh x)) (Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hD s hs x y) (sub_nonpos.2 (hmono ω.1 h h' hh y)))

end Phi44Eps.Proofs
