module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Square

/-! # PeriodicFourier
Parseval on the square with normalised measure, as used in L8245–L8249 and L8289–L8299. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

open PeriodicFourier

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem torus_vector_parseval {n : ℕ}
    (u : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    HasSum (fun k => ‖UnitAddTorus.mFourierCoeff u k‖ ^ 2)
      (∫ x, ‖u x‖ ^ 2) := by
  let p (i : Fin n) := EuclideanSpace.proj (𝕜 := ℂ) i
  let v (i : Fin n) := (p i).compLp u
  have hv (i : Fin n) : v i =ᵐ[volume] fun x => p i (u x) :=
    (p i).coeFn_compLp u
  have hi (k : Fin 2 → ℤ) :
      Integrable (fun x => UnitAddTorus.mFourier (-k) x • u x) := by
    change Integrable ((UnitAddTorus.mFourier (-k) : UnitAddTorus (Fin 2) → ℂ) • ⇑u) _
    apply ((Lp.memLp u).integrable (by norm_num)).bdd_smul 1
    · exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        simpa [UnitAddTorus.mFourier_norm] using (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x
  have hc (i : Fin n) (k : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (v i) k = p i (UnitAddTorus.mFourierCoeff u k) := by
    unfold UnitAddTorus.mFourierCoeff
    rw [← (p i).integral_comp_comm (hi k)]
    apply integral_congr_ae
    filter_upwards [hv i] with x hx
    rw [hx, map_smul]
  have hsum (i : Fin n) := UnitAddTorus.hasSum_sq_mFourierCoeff (v i)
  simp_rw [hc] at hsum
  have he (i : Fin n) : Integrable (fun x => ‖p i (u x)‖ ^ 2) := by
    apply ((Lp.memLp (v i)).integrable_norm_pow (p := 2) (by decide)).congr
    exact (hv i).mono fun x hx => congrArg (fun y : ℂ => ‖y‖ ^ 2) hx
  have hini (i : Fin n) : (∫ x, ‖v i x‖ ^ 2) = ∫ x, ‖p i (u x)‖ ^ 2 :=
    integral_congr_ae ((hv i).mono fun x hx => congrArg (fun y : ℂ => ‖y‖ ^ 2) hx)
  simp_rw [hini] at hsum
  simp_rw [EuclideanSpace.norm_sq_eq]
  change HasSum (fun k => ∑ i, ‖p i (UnitAddTorus.mFourierCoeff u k)‖ ^ 2)
    (∫ x, ∑ i, ‖p i (u x)‖ ^ 2)
  rw [integral_finsetSum Finset.univ (fun i _ => he i)]
  exact hasSum_sum (fun i _ => hsum i)

private theorem squareParseval {n : ℕ} (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (u : Lp (EuclideanSpace ℂ (Fin n)) 2 (fourierSquareMeasure a L)) :
    HasSum (fun k => ‖∫ x, squareMode a L (-k) x • u x ∂fourierSquareMeasure a L‖ ^ 2)
      (‖u‖ ^ 2) := by
  let μ := fourierSquareMeasure a L
  let R := squareRep a L
  have hR : MeasurePreserving R volume μ := squareRep_measure a L hL
  let v := Lp.compMeasurePreserving R hR u
  have hv : v =ᵐ[volume] u ∘ R := Lp.coeFn_compMeasurePreserving u hR
  have he (k : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff v k = ∫ x, squareMode a L (-k) x • u x ∂μ := by
    rw [UnitAddTorus.mFourierCoeff, ← hR.map_eq,
      integral_map hR.measurable.aemeasurable]
    · apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx, squareMode_rep a L hL]
      rfl
    · rw [hR.map_eq]
      exact (squareMode_continuous a L (-k)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable u)
  have hn : (∫ x, ‖v x‖ ^ 2) = ‖v‖ ^ 2 := by
    have h := norm_sq_eq_re_inner (𝕜 := ℂ) v
    rw [L2.inner_def] at h
    have hi := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) v v)
    calc
      (∫ x, ‖v x‖ ^ 2) = ∫ x, Complex.reCLM (inner ℂ (v x) (v x)) := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          norm_sq_eq_re_inner (𝕜 := ℂ) (v x))
      _ = _ := hi.trans h.symm
  have hnorm : ‖v‖ = ‖u‖ := Lp.norm_compMeasurePreserving u hR
  simpa only [he, hn, hnorm] using torus_vector_parseval v

private theorem squareCoeff_integrable {n : ℕ} {a : Amb 2} {L : ℝ} (hL : 0 < L)
    (u : Lp (EuclideanSpace ℂ (Fin n)) 2 (fourierSquareMeasure a L)) (k : Fin 2 → ℤ) :
    Integrable (fun x => squareMode a L (-k) x • u x) (fourierSquareMeasure a L) := by
  let := squareMeasure_probability a L hL
  change Integrable (squareMode a L (-k) • ⇑u) _
  exact ((Lp.memLp u).integrable (by norm_num)).bdd_smul 1
    (squareMode_continuous a L (-k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (squareMode_norm a L (-k) x).le)

theorem PeriodicFourier.proof : PeriodicFourier.Stmt := by
  intro n a L s hL hs
  let μ := fourierSquareMeasure a L
  let V := EuclideanSpace ℂ (Fin n)
  let c (u : Lp V 2 μ) (k : Fin 2 → ℤ) := ∫ x, squareMode a L (-k) x • u x ∂μ
  have hm (u : Lp V 2 μ) : Memℓp (c u) 2 := by
    apply memℓp_gen
    simpa using (squareParseval a L hL u).summable
  let z (u : Lp V 2 μ) : FourierSpace n := ⟨c u, hm u⟩
  have hz (u : Lp V 2 μ) : ‖z u‖ = ‖u‖ := by
    have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (z u)
    have he : ‖z u‖ ^ 2 = ‖u‖ ^ 2 :=
      (show HasSum (fun k => ‖c u k‖ ^ 2) (‖z u‖ ^ 2) by simpa using hp).unique
        (squareParseval a L hL u)
    nlinarith [norm_nonneg (z u), norm_nonneg u]
  have hw (k : Fin 2 → ℤ) : 0 ≤ negativeWeight s k ∧ negativeWeight s k ≤ 1 := by
    have h0 : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨by unfold negativeWeight; positivity,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩
  have hwc (u : Lp V 2 μ) (k : Fin 2 → ℤ) : ‖negativeWeight s k • c u k‖ ≤ ‖c u k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hw k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k).2
  let F₀ : Lp V 2 μ →ₗ[ℂ] FourierSpace n :=
    { toFun := fun u => ⟨_, (hm u).mono' (hwc u)⟩
      map_add' := fun u v => by
        apply Subtype.ext
        funext k
        change negativeWeight s k • c (u + v) k = _
        have he : c (u + v) k = c u k + c v k := by
          calc
            c (u + v) k = ∫ x, (squareMode a L (-k) x • u x +
                squareMode a L (-k) x • v x) ∂μ := by
              apply integral_congr_ae
              filter_upwards [Lp.coeFn_add u v] with x hx
              change (u + v) x = u x + v x at hx
              rw [hx, smul_add]
            _ = c u k + c v k := integral_add (squareCoeff_integrable hL u k)
              (squareCoeff_integrable hL v k)
        change _ = negativeWeight s k • c u k + negativeWeight s k • c v k
        rw [he, smul_add]
      map_smul' := fun r u => by
        apply Subtype.ext
        funext k
        change negativeWeight s k • c (r • u) k = r • (negativeWeight s k • c u k)
        have he : c (r • u) k = r • c u k := by
          simp only [c, ← integral_smul]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul r u] with x hx
          rw [hx, Pi.smul_apply, smul_comm]
        rw [he, smul_comm] }
  have hF (u : Lp V 2 μ) : ‖F₀ u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul, ← hz]
    exact lp.norm_mono (by norm_num) (hwc u)
  refine ⟨F₀.mkContinuous 1 hF, F₀.mkContinuous_norm_le zero_le_one hF, ?_, ?_⟩
  · rintro rfl u
    have he : F₀ u = z u := by
      apply Subtype.ext
      funext k
      change negativeWeight 0 k • c u k = c u k
      simp [negativeWeight]
    exact (congrArg norm he).trans (hz u)
  · intro g hg k
    change negativeWeight s k • c (hg.toLp g) k = _
    unfold weightedSquareCoeff
    congr 1
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]

end SigmaModel.Bg
