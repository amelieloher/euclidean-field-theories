module

public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Point.Weak.TestCore
public import SigmaModel.Proofs.Point.Return.Error

/-! Componentwise triangle inequality for the conditional dual, L7644–L7648. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointDyadic

noncomputable section

/-- Embed a real scalar into the complex one-component space of the return theorem. -/
@[expose] def scalarSource {Ω : Type*} (f : Ω → ℝ) (q : Ω) : EuclideanSpace ℂ Unit :=
  WithLp.toLp 2 fun _ => (f q : ℂ)

theorem measurable_scalarSource {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (scalarSource f) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => Complex.continuous_ofReal.measurable.comp hf)

theorem memLp_scalarSource {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (scalarSource f) p μ := by
  have hm : AEStronglyMeasurable (scalarSource f) μ :=
    (measurable_scalarSource hf.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr
      (hf.aestronglyMeasurable.ae_eq_mk.mono fun q hq => by simp [scalarSource, hq])
  exact hf.congr_norm hm (Filter.Eventually.of_forall fun q => by
    simp [scalarSource, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs])

private theorem component_energy {n : ℕ} {ι I : Type*} [Fintype ι] [Fintype I]
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] {β s : ℝ} (hβ : 0 < β)
    (F : I → LocalFun ι n) (a : I) :
    pointTestEnergy ν β s (fun _ : Unit => F a) ≤ pointTestEnergy ν β s F := by
  classical
  unfold pointTestEnergy
  simp only [Finset.univ_unique, Finset.sum_singleton]
  apply add_le_add
  · apply integral_mono
    · exact ((PointDual.continuous_val (F a)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_finsetSum _ fun i _ =>
        (PointDual.continuous_val (F i)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.single_le_sum (fun i _ => sq_nonneg ‖(F i).val q‖)
        (Finset.mem_univ a)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono
    · exact (continuous_finsetSum _ fun x _ =>
        (PointDual.continuous_grad (F a) x).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
        (PointDual.continuous_grad (F i) x).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun x _ =>
        sq_nonneg ‖(F i).grad q x‖) (Finset.mem_univ a)

/-- A tensor dual is bounded by the sum of scalar duals for its component sums. -/
theorem dual_fibre_sum {n R : ℕ} {I K : Type} [Fintype I] [Fintype K]
    (hn : 0 < n) {β s : ℝ} (hβ : 0 < β) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (V : Config (Site R R) n → EuclideanSpace ℂ I)
    (f : I → K → Config (Site R R) n → ℝ)
    (hf : ∀ a k, MemLp (fun q => f a k (glue Q q η)) 2 (condLaw β Q η))
    (he : ∀ᵐ q ∂condLaw β Q η, ∀ a, V (glue Q q η) a =
      ∑ k, (f a k (glue Q q η) : ℂ)) :
    pointDual β s Q V η ≤ ∑ a, ∑ k, pointDual β s Q (scalarSource (f a k)) η := by
  classical
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  unfold pointDual
  dsimp only
  split_ifs with hV
  · apply iSup₂_le
    intro F hF
    let A (a : I) (k : K) (q : Config Q n) : ℂ :=
      (f a k (glue Q q η) : ℂ) * (F a).val q
    have hA (a : I) (k : K) : Integrable (A a k) ν :=
      (PointWeakAux.memLp_mul_continuous (Complex.ofRealCLM.comp_memLp' (hf a k))
        (PointDual.continuous_val (F a))).integrable (by norm_num)
    have hInt : (∫ q, ∑ a, star (V (glue Q q η) a) * (F a).val q ∂ν) =
        ∑ a, ∑ k, ∫ q, A a k q ∂ν := by
      calc
        _ = ∫ q, ∑ a, ∑ k, A a k q ∂ν := by
          apply integral_congr_ae
          filter_upwards [he] with q hq
          apply Finset.sum_congr rfl
          intro a _
          rw [hq a, ← Complex.ofReal_sum]
          rw [show star ((↑(∑ k, f a k (glue Q q η))) : ℂ) =
            ((↑(∑ k, f a k (glue Q q η))) : ℂ) by simp]
          rw [Complex.ofReal_sum, Finset.sum_mul]
        _ = _ := by
          rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun k _ => hA a k)]
          exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun k _ => hA a k
    unfold pointTestPairing
    rw [hInt]
    calc
      _ ≤ ENNReal.ofReal (∑ a, ∑ k, ‖∫ q, A a k q ∂ν‖) := by
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ = ∑ a, ∑ k, ENNReal.ofReal ‖∫ q, A a k q ∂ν‖ := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun a _ =>
            ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _
        · exact fun a _ => Finset.sum_nonneg fun k _ => norm_nonneg _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro k _
        have hm : MemLp (fun q => scalarSource (f a k) (glue Q q η)) 2 ν :=
          memLp_scalarSource (hf a k)
        rw [ite_eq_left hm]
        have hE := (component_energy ν hβ F a).trans hF
        refine le_iSup₂_of_le (fun _ : Unit => F a) hE ?_
        simp [scalarSource, A, ν, RCLike.star_def]
  · exact zero_le

theorem dual_sum {n R : ℕ} {I K : Type} [Fintype I] [Fintype K]
    (hn : 0 < n) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {μ : Measure (Config (Site R R) n)} (Q : Finset (Site R R))
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) (p : ℝ) (hp : 1 ≤ p)
    (V : Config (Site R R) n → EuclideanSpace ℂ I) (hV : Measurable V)
    (f : I → K → Config (Site R R) n → ℝ)
    (hf : ∀ a k, Measurable (f a k)) (hfL : ∀ a k, MemLp (f a k) 2 μ)
    (he : ∀ᵐ q ∂μ, ∀ a, V q a = ∑ k, (f a k q : ℂ)) :
    eLpNorm (pointDual β s Q V) (ENNReal.ofReal p) μ ≤
      ∑ a, ∑ k, eLpNorm (pointDual β s Q (scalarSource (f a k))) (ENNReal.ofReal p) μ := by
  classical
  let D a k := pointDual β s Q (scalarSource (f a k))
  have hmD (a : I) (k : K) : Measurable (D a k) := by
    obtain ⟨_, _, h⟩ := PointDual.proof n R R hn Unit β s hβ hs Q
    exact (h _ (measurable_scalarSource (hf a k))).1
  have hmV : Measurable (pointDual β s Q V) := by
    obtain ⟨_, _, h⟩ := PointDual.proof n R R hn I β s hβ hs Q
    exact (h V hV).1
  have hpoint : ∀ᵐ η ∂μ, pointDual β s Q V η ≤ ∑ a, ∑ k, D a k η := by
    filter_upwards [ConditionalWave.ae_glue hn Q hμ he,
      ae_all_iff.2 (fun a : I => ae_all_iff.2 (fun k : K =>
        ConditionalWave.ae_memLp_glue hn Q hμ _ (hf a k) (hfL a k)))] with η hη hL
    exact dual_fibre_sum hn hβ Q η V f hL hη
  calc
    _ ≤ eLpNorm (fun η => ∑ a, ∑ k, D a k η) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_enorm_ae hmV.aestronglyMeasurable
      simpa using hpoint
    _ ≤ _ := by
      have heq : (fun η => ∑ a, ∑ k, D a k η) = ∑ a, ∑ k, D a k := by
        funext η
        simp [Finset.sum_apply]
      rw [heq]
      refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
      exact Finset.sum_le_sum fun a _ => eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)

/-- Conditional dual of the residual is controlled by its ordinary moment. -/
theorem scalar_error {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β s p : ℝ} (hβ : 0 < β) (hs : 0 < s) (hp : 2 ≤ p)
    (Q : Finset (Site R R)) (f : Config (Site R R) n → ℝ)
    (hf : Measurable f) (hL : MemLp f (ENNReal.ofReal p) (torusLaw β R R n)) :
    eLpNorm (pointDual β s Q (scalarSource f)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      eLpNorm f (ENNReal.ofReal p) (torusLaw β R R n) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  have hL₂ := hL.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp)
  have hμ := (Bg.TorusDisintegration.proof n (by omega) β R R).2 Q
  obtain ⟨_, _, hdual⟩ := PointDual.proof n R R (by omega) Unit β s hβ hs Q
  obtain ⟨hm, hpoint⟩ := hdual _ (measurable_scalarSource hf)
  have hF : ∀ᵐ η ∂μ, pointDual β s Q (scalarSource f) η ≤
      eLpNorm (fun q => f (glue Q q η)) 2 (condLaw β Q η) := by
    filter_upwards [ConditionalWave.ae_memLp_glue (by omega : 0 < n) Q hμ f hf hL₂]
      with η hη
    have h := (hpoint η (memLp_scalarSource hη)).1
    refine h.trans_eq ?_
    apply eLpNorm_congr_norm_ae (memLp_scalarSource hη).aestronglyMeasurable
      hη.aestronglyMeasurable
    filter_upwards [] with q
    simp [scalarSource, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
  exact (eLpNorm_mono_enorm_ae hm.aestronglyMeasurable (by simpa using hF)).trans
    (PointReturnError.proof n R hn hR β p hβ hp Q f hf hL)

end

end SigmaModel.PointDyadic
