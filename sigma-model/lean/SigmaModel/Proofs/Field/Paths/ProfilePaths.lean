module

public import SigmaModel.Proofs.Field.Paths.LimitMoments
public import SigmaModel.Proofs.Bg.Paths.Limit.PathModification

/-! `FieldProfilePaths` (L8263–L8266), the continuous versions of finite families. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldPaths

theorem moment_eq_eLpNorm_pow {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (P : Measure Ω) (X : Ω → H) {p : ℝ} (hp : 0 < p) (hX : AEStronglyMeasurable X P) :
    (∫⁻ o, ‖X o‖ₑ ^ p ∂P) = eLpNorm X (ENNReal.ofReal p) P ^ p := by
  rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hp
  exact hX

theorem moment_of_sqrt_bound {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (P : Measure Ω) (X : Ω → H) {p d B : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hX : AEStronglyMeasurable X P) (h : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B * √d)) :
    (∫⁻ o, ‖X o‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (B ^ p) * ENNReal.ofReal d ^ (p / 2) := by
  rw [moment_eq_eLpNorm_pow P X hp hX]
  refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
  rw [ENNReal.ofReal_mul hB, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hd (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg hB hp.le]
  congr 2
  ring

private noncomputable def familyValue {n k : ℕ} {Ω : Type*}
    (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h : E2 → ℝ)
    (f : Fin k → E2 → ℝ) (t : ℝ) (o : Ω) : EuclideanSpace ℝ (Fin k × Fin n) :=
  WithLp.toLp 2 fun i => limitField E W h t (f i.1) o i.2

private theorem family_measurable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n} (hd : IsLimitData P E W)
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {t : ℝ}
    (hf : ∀ i, MemLp (limitKernel h t (f i)) 2 volume) :
    Measurable (familyValue E W h f t) := by
  have hcoord (i : Fin k × Fin n) : Measurable (fun o => limitField E W h t (f i.1) o i.2) :=
    (EuclideanSpace.proj i.2).continuous.measurable.comp (measurable_projectedNoise hd (hf i.1))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k × Fin n => ℝ)).measurable.comp
    (Measurable.of_eval hcoord)

private theorem family_increment {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {s t K d : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hK : 0 ≤ K) (_hd : 0 ≤ d)
    (hs : Measurable (familyValue E W h f s)) (ht : Measurable (familyValue E W h f t))
    (hf : ∀ i, MemLp (f i) 2 volume)
    (hinc : ∀ i, eLpNorm (fun o => limitField E W h t (f i) o -
      limitField E W h s (f i) o) p P ≤ ENNReal.ofReal (K * √d) * eLpNorm (f i) 2 volume) :
    eLpNorm (fun o => familyValue E W h f t o - familyValue E W h f s o) p P ≤
      ENNReal.ofReal ((K * ∑ i : Fin k × Fin n, (eLpNorm (f i.1) 2 volume).toReal) * √d) := by
  refine (euclidean_eLpNorm_le_sum _ (ht.sub hs).aestronglyMeasurable hp).trans ?_
  have hi (i : Fin k × Fin n) :
      eLpNorm (fun o => (familyValue E W h f t o - familyValue E W h f s o) i) p P ≤
        ENNReal.ofReal (K * √d) * eLpNorm (f i.1) 2 volume := by
    refine (eLpNorm_mono_ae ((EuclideanSpace.proj i).continuous.measurable.comp
      (ht.sub hs)).aestronglyMeasurable ?_).trans (hinc i.1)
    exact Filter.Eventually.of_forall fun o => PiLp.norm_apply_le
      (limitField E W h t (f i.1) o - limitField E W h s (f i.1) o) i.2
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [← Finset.mul_sum, mul_right_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ K * √d)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top]

end SigmaModel.FieldPaths

namespace SigmaModel

open FieldPaths

theorem FieldProfilePaths.proof : FieldProfilePaths.Stmt := by
  intro n hn h hh T hT Ω _ P _ E W hd k f hf hsupp
  obtain ⟨ρ, hρ, hs⟩ := hsupp
  obtain ⟨_, _, H⟩ := FieldPast.proof h hh T ρ hT.le hρ
  obtain ⟨C, hC, hmoment⟩ := FieldLimitMoments.proof n hn h hh T ρ hT hρ 2 (by norm_num)
  let X := fun (t : Icc (0 : ℝ) T) => familyValue E W h f t
  have hX (t : Icc (0 : ℝ) T) : Measurable (X t) :=
    family_measurable hd (fun i => (H (f i) (hf i) (hs i) t t.2).1)
  let B : ℝ := C * ∑ i : Fin k × Fin n, (eLpNorm (f i.1) 2 volume).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hinc (s t : Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ t) :
      (∫⁻ o, ‖X t o - X s o‖ₑ ^ (4 : ℝ) ∂P) ≤
        ENNReal.ofReal (B ^ (4 : ℝ)) * edist s t ^ (2 : ℝ) := by
    have hd₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
    have he : (s : ℝ) + ((t : ℝ) - s) = t := by ring
    have hh := family_increment (P := P) (p := 4) (by norm_num) hC.le hd₀ (hX s) (hX t) hf
      (fun i => by
        have H := (hmoment Ω P E W hd (f i) (hf i) (hs i) s s.2).1
          ((t : ℝ) - s) hd₀ (by rw [he]; exact t.2.2)
        rw [he] at H
        convert H using 1; norm_num)
    have h := moment_of_sqrt_bound P (fun o => X t o - X s o)
      (by norm_num : (0 : ℝ) < 4) hd₀ hB ((hX t).sub (hX s)).aestronglyMeasurable
      (by simpa [B] using hh)
    have hedist : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
      rw [edist_dist, dist_comm]
      change ENNReal.ofReal (dist (t : ℝ) (s : ℝ)) = _
      rw [Real.dist_eq, abs_of_nonneg hd₀]
    rw [hedist]
    norm_num at h ⊢
    exact h
  have hsym (s t : Icc (0 : ℝ) T) :
      (∫⁻ o, ‖X t o - X s o‖ₑ ^ (4 : ℝ) ∂P) ≤
        ENNReal.ofReal (B ^ (4 : ℝ)) * edist s t ^ (2 : ℝ) := by
    rcases le_total (s : ℝ) t with hst | hts
    · exact hinc s t hst
    · rw [edist_comm]
      simp only [enorm_sub_rev (X t _) (X s _)]
      exact hinc t s hts
  obtain ⟨Y, hY, hEq⟩ :=
    Bg.PathModification.proof P T hT.le X 4 2 (B ^ (4 : ℝ)).toNNReal
      (by norm_num) (by norm_num) (fun t => (hX t).aemeasurable) hsym
  refine ⟨Y, hd.measurable_dir.aemeasurable.prodMk hY, fun t => ?_⟩
  filter_upwards [hEq t] with o ho i c
  exact congrArg (fun v : EuclideanSpace ℝ (Fin k × Fin n) => v (i, c)) ho

end SigmaModel
