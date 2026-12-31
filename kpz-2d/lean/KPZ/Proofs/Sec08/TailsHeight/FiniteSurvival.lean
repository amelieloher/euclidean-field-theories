module

public import KPZ.Proofs.Sec08.TailsHeight.Coordinates
public import Mathlib.Analysis.Convex.Function
import KPZ.Proofs.Sec08.TailsHeight.Marginal

/-!
# Log-concavity of the finite-coordinate survival integral

The affine log-density ratio and the affine log-weight yield the joint
log-concavity used in Step 3 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

noncomputable section

private def ep (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ep_pos (x : ℝ) : 0 < ep x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private theorem ep_add (a b : ℝ) : ep (a + b) = ep a * ep b := by
  rw [ep, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

private theorem ep_sub (a b : ℝ) : ep (a - b) = ep a / ep b := by
  rw [ep, Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  rfl

private theorem ep_max (a b : ℝ) : ep (max a b) = max (ep a) (ep b) :=
  (ENNReal.ofReal_mono.comp Real.exp_monotone).map_max

private theorem ep_log {m : ℝ≥0∞} (h₀ : m ≠ 0) (ht : m ≠ ⊤) :
    ep (Real.log m.toReal) = m := by
  rw [ep, Real.exp_log (ENNReal.toReal_pos h₀ ht), ENNReal.ofReal_toReal ht]

private theorem normalLogDensity_concave (k : ℕ) :
    ConcaveOn ℝ univ (@normalLogDensity k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [normalLogDensity, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change a * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (x i) ^ 2 / 2) +
      b * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (y i) ^ 2 / 2) ≤
    Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (a * x i + b * y i) ^ 2 / 2
  have hsq : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
      (a * b) * (x i - y i) ^ 2 := by rw [show b = 1 - a by linarith only [hab]]; ring
  nlinarith only [hsq, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i)),
    congrArg (· * Real.log (Real.sqrt (2 * Real.pi))⁻¹) hab]

private theorem lintegral_factored {n k : ℕ} (f : (Fin (n * 2 + k) → ℝ) → ℝ≥0∞)
    (Q : (Fin n → Plane) → ℝ≥0∞) (M : (Fin n → Plane) → (Fin k → ℝ) → ℝ≥0∞)
    (hQ : Measurable Q) (hM : Measurable (Function.uncurry M))
    (hf : ∀ p : (Fin n → Plane) × (Fin k → ℝ), f (meshCoordinates n k p) =
      Q p.1 * (M p.1 p.2 * ep (normalLogDensity p.2))) :
    (∫⁻ v, f v) = ∫⁻ a, Q a * (∫⁻ t, M a t ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1)) := by
  let e := meshCoordinates n k
  have hev : MeasurePreserving e volume volume := meshCoordinates_volume n k
  rw [← hev.lintegral_comp_emb e.measurableEmbedding f]
  change (∫⁻ p, f (meshCoordinates n k p)) = _
  simp_rw [hf]
  have hN : Measurable (fun t : Fin k → ℝ => ep (normalLogDensity t)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ =>
        measurable_const.sub (((measurable_pi_apply i).pow_const 2).div_const 2)).exp
  rw [Measure.volume_eq_prod, lintegral_prod _]
  · apply lintegral_congr
    intro a
    have hMa : Measurable (M a) := hM.of_uncurry_left
    have hm : Measurable (fun t => M a t * ep (normalLogDensity t)) := hMa.mul hN
    change (∫⁻ t, Q a * (M a t * ep (normalLogDensity t))) = _
    rw [lintegral_const_mul _ hm, prod_gaussian_withDensity k]
    change Q a * (∫⁻ t, M a t * ep (normalLogDensity t)) =
      Q a * ∫⁻ t, M a t ∂(volume.withDensity (fun t => ep (normalLogDensity t)))
    rw [lintegral_withDensity_eq_lintegral_mul volume hN hMa]
    exact congrArg (Q a * ·) (lintegral_congr fun _ => mul_comm _ _)
  · exact ((hQ.comp measurable_fst).mul
      (hM.mul (hN.comp measurable_snd))).aemeasurable

/-- The expected translated quotient with finite standard Gaussian coordinates. -/
@[expose] public def finiteSurvival {n k : ℕ} (q : (Fin n → Plane) → ℝ)
    (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (Real.exp (q a)) * (∫⁻ g, ENNReal.ofReal (Real.exp (w 0 g)) /
        max (ENNReal.ofReal (Real.exp z)) (∫⁻ u, ENNReal.ofReal (Real.exp (q (a + u))) *
          ENNReal.ofReal (Real.exp (w u g))) ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1))

private theorem finiteSurvival_ne_top {n k : ℕ} (q : (Fin n → Plane) → ℝ)
    (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ) (hq : Measurable q)
    (hw : Measurable (w 0)) (hq1 : ∫⁻ a, ep (q a) = 1)
    (hwfin : (∫⁻ t, ep (w 0 t) ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1)) ≠ ⊤)
    (z : ℝ) : finiteSurvival q w z ≠ ⊤ := by
  let Ν := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
  have he : Measurable (fun t => ep (w 0 t)) := ENNReal.measurable_ofReal.comp hw.exp
  have hdiv : (∫⁻ t, ep (w 0 t) / ep z ∂Ν) < ⊤ := by
    simp only [ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul _ he]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ep_pos z)) (lt_top_iff_ne_top.mpr hwfin)
  have htop : (∫⁻ a, ep (q a) * (∫⁻ t, ep (w 0 t) / ep z ∂Ν)) < ⊤ := by
    have hm : AEMeasurable (fun a => ep (q a)) volume :=
      (ENNReal.measurable_ofReal.comp hq.exp).aemeasurable
    rw [lintegral_mul_const'' _ hm, hq1, one_mul]
    exact hdiv
  refine ne_of_lt (lt_of_le_of_lt ?_ htop)
  unfold finiteSurvival
  apply lintegral_mono
  intro a
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply lintegral_mono
  intro t
  change ep (w 0 t) / max (ep z) _ ≤ ep (w 0 t) / ep z
  simp only [ENNReal.div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (le_max_left _ _)) bot_le

private def numeratorLog {n k : ℕ} (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (p : ℝ × (Fin (n * 2 + k) → ℝ)) : ℝ :=
  w 0 ((meshCoordinates n k).symm p.2).2 + normalLogDensity ((meshCoordinates n k).symm p.2).2

private def cutoffLog {n k : ℕ} (q : (Fin n → Plane) → ℝ)
    (p : ℝ × (Fin (n * 2 + k) → ℝ)) : ℝ :=
  p.1 - q ((meshCoordinates n k).symm p.2).1

private def denominatorLogIntegrand {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (p : ℝ × (Fin (n * 2 + k) → ℝ)) (u : Fin n → Plane) : ℝ :=
  q (((meshCoordinates n k).symm p.2).1 + u) - q ((meshCoordinates n k).symm p.2).1 +
    w u ((meshCoordinates n k).symm p.2).2

private theorem finite_survival_geometry {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (hq : Measurable q) (hw : Measurable (Function.uncurry w))
    (hqc : ConcaveOn ℝ univ q)
    (hqshift : ∀ a b u α β, α + β = 1 →
      q (α • a + β • b + u) - q (α • a + β • b) =
        α * (q (a + u) - q a) + β * (q (b + u) - q b))
    (hwa : ∀ u g h α β, α + β = 1 → w u (α • g + β • h) = α * w u g + β * w u h) :
    Measurable (numeratorLog w) ∧ Measurable (cutoffLog (k := k) q) ∧
    Measurable (Function.uncurry (denominatorLogIntegrand q w)) ∧
    ConcaveOn ℝ univ (numeratorLog w) ∧ ConvexOn ℝ univ (cutoffLog (k := k) q) ∧
    (∀ u, ConvexOn ℝ univ (fun p => denominatorLogIntegrand q w p u)) := by
  let e := meshCoordinates n k
  let num := numeratorLog w
  let cut := cutoffLog (k := k) q
  let g := denominatorLogIntegrand q w
  have he (α β : ℝ) (p p' : ℝ × (Fin (n * 2 + k) → ℝ)) :
      e.symm (α • p + β • p').2 = α • e.symm p.2 + β • e.symm p'.2 :=
    meshCoordinates_symm_combo n k _ _ _ _
  have he₁ (α β : ℝ) (p p' : ℝ × (Fin (n * 2 + k) → ℝ)) :
      (e.symm (α • p + β • p').2).1 = α • (e.symm p.2).1 + β • (e.symm p'.2).1 :=
    (congrArg Prod.fst (he α β p p')).trans rfl
  have he₂ (α β : ℝ) (p p' : ℝ × (Fin (n * 2 + k) → ℝ)) :
      (e.symm (α • p + β • p').2).2 = α • (e.symm p.2).2 + β • (e.symm p'.2).2 :=
    (congrArg Prod.snd (he α β p p')).trans rfl
  have hem : Measurable (e.symm ∘ (Prod.snd : ℝ × (Fin (n * 2 + k) → ℝ) → _)) :=
    e.symm.measurable.comp measurable_snd
  have hnum : Measurable num :=
    (hw.of_uncurry_left.comp hem.snd).add
      ((Finset.measurable_sum _ fun i _ =>
        measurable_const.sub (((measurable_pi_apply i).pow_const 2).div_const 2)).comp hem.snd)
  have hcut : Measurable cut := measurable_fst.sub (hq.comp hem.fst)
  have hg : Measurable (Function.uncurry g) :=
    ((hq.comp ((hem.fst.comp measurable_fst).add measurable_snd)).sub
      (hq.comp (hem.fst.comp measurable_fst))).add
      (hw.comp (measurable_snd.prodMk (hem.snd.comp measurable_fst)))
  have hcnum : ConcaveOn ℝ univ num := by
    refine ⟨convex_univ, fun p _ p' _ α β hα hβ hαβ => ?_⟩
    change α • num p + β • num p' ≤ num (α • p + β • p')
    simp only [num, numeratorLog]
    change _ ≤ w 0 (e.symm (α • p + β • p').2).2 + normalLogDensity (e.symm (α • p + β • p').2).2
    rw [he₂]
    simp only [smul_eq_mul]
    rw [hwa _ _ _ _ _ hαβ]
    have h := (normalLogDensity_concave k).2 (mem_univ (e.symm p.2).2)
      (mem_univ (e.symm p'.2).2) hα hβ hαβ
    simp only [smul_eq_mul] at h
    linarith only [h]
  have hccut : ConvexOn ℝ univ cut := by
    refine ⟨convex_univ, fun p _ p' _ α β hα hβ hαβ => ?_⟩
    change (α • p + β • p').1 - q (e.symm (α • p + β • p').2).1 ≤
      α • (p.1 - q (e.symm p.2).1) + β • (p'.1 - q (e.symm p'.2).1)
    rw [he₁]
    change α * p.1 + β * p'.1 - q (α • (e.symm p.2).1 + β • (e.symm p'.2).1) ≤
      α * (p.1 - q (e.symm p.2).1) + β * (p'.1 - q (e.symm p'.2).1)
    have h := hqc.2 (mem_univ (e.symm p.2).1) (mem_univ (e.symm p'.2).1) hα hβ hαβ
    simp only [smul_eq_mul] at h
    linarith only [h]
  have hcg (u : Fin n → Plane) : ConvexOn ℝ univ fun p => g p u := by
    refine ⟨convex_univ, fun p _ p' _ α β _ _ hab => ?_⟩
    change q ((e.symm (α • p + β • p').2).1 + u) -
      q (e.symm (α • p + β • p').2).1 + w u (e.symm (α • p + β • p').2).2 ≤
        α • (q ((e.symm p.2).1 + u) - q (e.symm p.2).1 + w u (e.symm p.2).2) +
        β • (q ((e.symm p'.2).1 + u) - q (e.symm p'.2).1 + w u (e.symm p'.2).2)
    rw [he₁, he₂]
    simp only [smul_eq_mul]
    rw [hqshift _ _ _ _ _ hab, hwa _ _ _ _ _ hab]
    exact le_of_eq (by ring)
  exact ⟨hnum, hcut, hg, hcnum, hccut, hcg⟩

private noncomputable def denominatorIntegral {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (p : ℝ × (Fin (n * 2 + k) → ℝ)) : ℝ≥0∞ :=
  ∫⁻ u, ep (denominatorLogIntegrand q w p u)

private noncomputable def flattenedSurvival {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ep (numeratorLog w (z, v) - max (cutoffLog (k := k) q (z, v))
    (Real.log (denominatorIntegral q w (z, v)).toReal))

private theorem flattenedSurvival_eq {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (hq : Measurable q) (hw : Measurable (Function.uncurry w))
    (hg : Measurable (Function.uncurry (denominatorLogIntegrand q w)))
    (hfin : ∀ a g, (∫⁻ u, ep (q (a + u)) * ep (w u g)) ≠ ⊤) :
    (∀ p, denominatorIntegral q w p ≠ ⊤) ∧ ∀ z, flattenedSurvival q w z = finiteSurvival q w z := by
  let e := meshCoordinates n k
  let num := numeratorLog w
  let cut := cutoffLog (k := k) q
  let g := denominatorLogIntegrand q w
  let Q := fun a => ep (q a)
  let W := fun u t => ep (w u t)
  let B := fun a t => ∫⁻ u, Q (a + u) * W u t
  let Ν := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
  let D := denominatorIntegral q w
  have hD (p : ℝ × (Fin (n * 2 + k) → ℝ)) :
      D p = B (e.symm p.2).1 (e.symm p.2).2 / Q (e.symm p.2).1 := by
    have hWm : Measurable (fun u => W u (e.symm p.2).2) :=
      ENNReal.measurable_ofReal.comp hw.of_uncurry_right.exp
    have hQa : Measurable (fun u => Q ((e.symm p.2).1 + u)) :=
      ENNReal.measurable_ofReal.comp (hq.comp (measurable_const.add measurable_id)).exp
    change (∫⁻ u, ep (g p u)) = _
    simp only [g, denominatorLogIntegrand, ep_add, ep_sub, ENNReal.div_eq_inv_mul]
    change (∫⁻ u, (Q (e.symm p.2).1)⁻¹ * Q ((e.symm p.2).1 + u) * W u (e.symm p.2).2) =
      (Q (e.symm p.2).1)⁻¹ * B (e.symm p.2).1 (e.symm p.2).2
    have hm : Measurable (fun u => Q ((e.symm p.2).1 + u) * W u (e.symm p.2).2) := hQa.mul hWm
    change _ = (Q (e.symm p.2).1)⁻¹ * ∫⁻ u, Q ((e.symm p.2).1 + u) * W u (e.symm p.2).2
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun _ => mul_assoc _ _ _
  have hDt (p : ℝ × (Fin (n * 2 + k) → ℝ)) : D p ≠ ⊤ := by
    rw [hD, ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ep_pos _).ne') (hfin _ _)
  have hDp (p : ℝ × (Fin (n * 2 + k) → ℝ)) : D p ≠ 0 := by
    have hm : Measurable (fun u => ep (g p u)) :=
      ENNReal.measurable_ofReal.comp hg.of_uncurry_left.exp
    have hs : Function.support (fun u => ep (g p u)) = univ :=
      eq_univ_of_forall fun _ => (ep_pos _).ne'
    change (∫⁻ u, ep (g p u)) ≠ 0
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support hm, hs]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hfac (z : ℝ) (v : Fin (n * 2 + k) → ℝ) :
      ep (num (z, v) - max (cut (z, v)) (Real.log (D (z, v)).toReal)) =
        Q (e.symm v).1 * (W 0 (e.symm v).2 /
          max (ep z) (B (e.symm v).1 (e.symm v).2) * ep (normalLogDensity (e.symm v).2)) := by
    rw [ep_sub, ep_max, ep_log (hDp _) (hDt _), hD]
    simp only [num, cut, numeratorLog, cutoffLog, ep_add, ep_sub]
    change (W 0 (e.symm v).2 * ep (normalLogDensity (e.symm v).2)) /
        max (ep z / Q (e.symm v).1) (B (e.symm v).1 (e.symm v).2 / Q (e.symm v).1) = _
    simp only [ENNReal.div_eq_inv_mul, ← mul_max]
    have hQ₀ : Q (e.symm v).1 ≠ 0 := (ep_pos _).ne'
    have hQt : Q (e.symm v).1 ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hQt))
      (Or.inl (ENNReal.inv_ne_top.mpr hQ₀)), inv_inv]
    ac_rfl
  let I := flattenedSurvival q w
  have hI (z : ℝ) : I z = ∫⁻ a, Q a * (∫⁻ t, W 0 t / max (ep z) (B a t) ∂Ν) := by
    have hBm : Measurable (fun p : (Fin n → Plane) × (Fin k → ℝ) => B p.1 p.2) :=
      (((ENNReal.measurable_ofReal.comp hq.exp).comp (measurable_fst.fst.add measurable_snd)).mul
        ((ENNReal.measurable_ofReal.comp hw.exp).comp
          (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
    have hM : Measurable (Function.uncurry fun a t => W 0 t / max (ep z) (B a t)) :=
      ((ENNReal.measurable_ofReal.comp hw.of_uncurry_left.exp).comp measurable_snd).div
        (measurable_const.max hBm)
    exact lintegral_factored _ Q _ (ENNReal.measurable_ofReal.comp hq.exp) hM (fun p => by
      simpa only [e.symm_apply_apply] using hfac z (e p))
  exact ⟨hDt, hI⟩

private theorem denominatorIntegral_coordinates {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (hg : Measurable (Function.uncurry (denominatorLogIntegrand q w)))
    (p : ℝ × (Fin (n * 2 + k) → ℝ)) :
    denominatorIntegral q w p =
      ∫⁻ u, ep (denominatorLogIntegrand q w p (((meshCoordinates n 0).symm u).1)) := by
  let ea := meshCoordinates n 0
  let g := denominatorLogIntegrand q w
  change _ = ∫⁻ u, ep (g p (ea.symm u).1)
  have hev : MeasurePreserving ea volume volume := meshCoordinates_volume n 0
  rw [← hev.lintegral_comp_emb ea.measurableEmbedding (fun u => ep (g p (ea.symm u).1))]
  simp only [MeasurableEquiv.symm_apply_apply]
  have hzero : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
    Measure.volume_pi_eq_dirac 0
  rw [Measure.volume_eq_prod, hzero, lintegral_prod _]
  · simp only [lintegral_dirac]
    rfl
  · exact (ENNReal.measurable_ofReal.comp (hg.of_uncurry_left.comp measurable_fst).exp).aemeasurable

private theorem flattenedSurvival_concave {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (hnum : Measurable (numeratorLog w)) (hcut : Measurable (cutoffLog (k := k) q))
    (hg : Measurable (Function.uncurry (denominatorLogIntegrand q w)))
    (hcnum : ConcaveOn ℝ univ (numeratorLog w)) (hccut : ConvexOn ℝ univ (cutoffLog (k := k) q))
    (hcg : ∀ u, ConvexOn ℝ univ (fun p => denominatorLogIntegrand q w p u))
    (hDt : ∀ p, denominatorIntegral q w p ≠ ⊤)
    (hIt : ∀ z, flattenedSurvival q w z ≠ ⊤) :
    ConcaveOn ℝ univ (fun z => Real.log (flattenedSurvival q w z).toReal) := by
  let ea := meshCoordinates n 0
  let g := denominatorLogIntegrand q w
  have heD (p : ℝ × (Fin (n * 2 + k) → ℝ)) :
      denominatorIntegral q w p = ∫⁻ u, ep (g p (ea.symm u).1) :=
    denominatorIntegral_coordinates q w hg p
  let g' : (ℝ × (Fin (n * 2 + k) → ℝ)) → (Fin (n * 2 + 0) → ℝ) → ℝ :=
    fun p u => g p (ea.symm u).1
  have hg' : Measurable (Function.uncurry g') := by
    have hm : Measurable (fun u : Fin (n * 2 + 0) → ℝ => (ea.symm u).1) :=
      ea.symm.measurable.fst
    let S : (ℝ × (Fin (n * 2 + k) → ℝ)) × (Fin (n * 2 + 0) → ℝ) →
        (ℝ × (Fin (n * 2 + k) → ℝ)) × (Fin n → Plane) := fun p => (p.1, (ea.symm p.2).1)
    have hS : Measurable S := measurable_fst.prodMk (hm.comp measurable_snd)
    change Measurable (Function.uncurry (denominatorLogIntegrand q w) ∘ S)
    exact hg.comp hS
  have hc' (u : Fin (n * 2 + 0) → ℝ) : ConvexOn ℝ univ fun p => g' p u := hcg _
  have ht' (p : ℝ × (Fin (n * 2 + k) → ℝ)) : (∫⁻ u, ep (g' p u)) ≠ ⊤ := by
    change (∫⁻ u, ep (g p (ea.symm u).1)) ≠ ⊤
    rw [← heD p]
    exact hDt p
  have hi' (z : ℝ) : (∫⁻ v, ep (numeratorLog w (z, v) -
      max (cutoffLog (k := k) q (z, v)) (Real.log (∫⁻ u, ep (g' (z, v) u)).toReal))) ≠ ⊤ := by
    have hh (v : Fin (n * 2 + k) → ℝ) :
        (∫⁻ u, ep (g' (z, v) u)) = denominatorIntegral q w (z, v) := (heD _).symm
    simp_rw [hh]
    exact hIt z
  have hh := concave_log_max_laplace_marginal (numeratorLog w) (cutoffLog (k := k) q)
    g' hnum hcut hg' hcnum hccut hc' ht' hi'
  refine hh.congr fun z _ => ?_
  have hD' (v : Fin (n * 2 + k) → ℝ) :
      (∫⁻ u, ep (g' (z, v) u)) = denominatorIntegral q w (z, v) := (heD _).symm
  change Real.log (∫⁻ v, ep (numeratorLog w (z, v) -
    max (cutoffLog (k := k) q (z, v)) (Real.log (∫⁻ u, ep (g' (z, v) u)).toReal))).toReal =
      Real.log (flattenedSurvival q w z).toReal
  simp_rw [hD']
  rfl

/-- The expected translated quotient has a concave logarithm for affine projected log-weights. -/
public theorem finite_survival_concave {n k : ℕ}
    (q : (Fin n → Plane) → ℝ) (w : (Fin n → Plane) → (Fin k → ℝ) → ℝ)
    (hq : Measurable q) (hw : Measurable (Function.uncurry w))
    (hqc : ConcaveOn ℝ univ q)
    (hqshift : ∀ a b u α β, α + β = 1 →
      q (α • a + β • b + u) - q (α • a + β • b) =
        α * (q (a + u) - q a) + β * (q (b + u) - q b))
    (hwa : ∀ u g h α β, α + β = 1 → w u (α • g + β • h) = α * w u g + β * w u h)
    (hq1 : ∫⁻ a, ENNReal.ofReal (Real.exp (q a)) = 1)
    (hfin : ∀ a g, (∫⁻ u, ENNReal.ofReal (Real.exp (q (a + u))) *
      ENNReal.ofReal (Real.exp (w u g))) ≠ ⊤)
    (hnfin : (∫⁻ g, ENNReal.ofReal (Real.exp (w 0 g)) ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1)) ≠ ⊤) :
    ConcaveOn ℝ univ (fun z => Real.log (finiteSurvival q w z).toReal) := by
  obtain ⟨hnum, hcut, hg, hcnum, hccut, hcg⟩ := finite_survival_geometry q w hq hw hqc hqshift hwa
  obtain ⟨hDt, hI⟩ := flattenedSurvival_eq q w hq hw hg hfin
  have hIt (z : ℝ) : flattenedSurvival q w z ≠ ⊤ :=
    (hI z).symm ▸ finiteSurvival_ne_top q w hq hw.of_uncurry_left hq1 hnfin z
  exact (flattenedSurvival_concave q w hnum hcut hg hcnum hccut hcg hDt hIt).congr
    (fun z _ => congrArg (fun x : ℝ≥0∞ => Real.log x.toReal) (hI z))

end

end KPZ.TailsHeight
