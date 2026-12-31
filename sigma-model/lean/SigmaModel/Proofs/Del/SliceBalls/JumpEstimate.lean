module

public import SigmaModel.Proofs.Del.SliceBalls.LocalEstimate
public import SigmaModel.Proofs.Del.SliceBalls.InsertionArea

/-! One-jump cost for `DelSliceBalls`, P2:L3939–3942. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

private lemma jump_integral_le (F : FibreBounds R) {ψ : ℝ → ℝ} {D s : ℝ}
    {frame : Sph 3 → Sph 3} {p : Site R R} {faces : Finset (Site R R)} (hp : p ∈ faces)
    {q : Spins R 3} {d H : ℝ} (hd : d ≤ F.r) (hq : agreesOff F.patch F.exterior q)
    (hm : marginAt F.tests F.patch F.δ q) (hi : marginInsertion D s p F.δ q)
    (sgn : Fin 2) :
    F.density H *
      (∫⁻ a in ball q d, ∫⁻ v, sqDist
        (F.f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sgn a)) (F.f a)
          ∂sphUnif 2 ∂F.areaMeasure) ≤
        2 * F.expFactor (F.E q + F.eps - H) *
          insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces := by
  let g (a : Spins R 3) := ∫⁻ v, sqDist
      (F.f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sgn a)) (F.f a) ∂sphUnif 2
  let J := insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces
  have hd' : d ≤ 3 * F.r := by linarith [F.r_pos]
  have h := lintegral_mono' (F.comparison hq hm hd').1 (f := g) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at h
  have hdom : ball q d ⊆ insertionEvent D s p := fun a ha =>
    hi a ((dist_comm _ _).trans_lt ((mem_ball.mp ha).trans_le
      (hd'.trans F.r_small.le)))
  have hJ : (∫⁻ a in ball q d, g a ∂F.μ) ≤ 2 * J := by
    let A (a : Spins R 3) := (∑ sign : Fin 2, ∫⁻ v,
      sqDist (F.f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign a)) (F.f a)
      ∂sphUnif 2) / 2
    have hA (a : Spins R 3) : g a ≤ 2 * A a := by
      unfold A
      rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
      exact Finset.single_le_sum (f := fun sign => ∫⁻ v, sqDist
        (F.f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign a)) (F.f a) ∂sphUnif 2)
        (fun _ _ => bot_le) (Finset.mem_univ sgn)
    have hh := lintegral_mono' (Measure.restrict_mono hdom (le_refl F.μ)) hA
    rw [lintegral_const_mul' _ _ (by norm_num)] at hh
    refine hh.trans (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum (f := fun p => ∫⁻ a in insertionEvent D s p,
      (∑ sign : Fin 2, ∫⁻ v,
        sqDist (F.f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign a)) (F.f a)
          ∂sphUnif 2) / 2 ∂F.μ) (fun _ _ => bot_le) hp
  change F.density H * (∫⁻ a in ball q d, g a ∂F.areaMeasure) ≤ _ * J
  rw [F.density_ratio H (F.E q + F.eps), mul_assoc]
  exact (mul_le_mul_right (h.trans hJ) _).trans_eq (by ac_rfl)

private lemma jump_aux (F : FibreBounds R) {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s d : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 100000 * (D*s+1) < R)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) {p : Site R R}
    {faces : Finset (Site R R)} (hp : p ∈ faces) (hP : testSquare D s p ⊆ F.patch)
    {q w : Spins R 3} {sign : Fin 2} {k c : ℝ≥0∞} (hd : d ≤ F.r)
    (hq : agreesOff F.patch F.exterior q) (hw : agreesOff F.patch F.exterior w)
    (hmq : marginAt F.tests F.patch F.δ q) (hmw : marginAt F.tests F.patch F.δ w)
    (hi : marginInsertion D s p F.δ q)
    (hk : k ≠ 0) (hkt : k ≠ ∞)
    (hmass : k ≤ c * F.areaMeasure (ball q d))
    (hphase : ∀ a ∈ ball q d, c ≤ sphUnif 2 {u |
      insertionMap ψ (D*s) s frame p (baseSite D s p) u sign a ∈ ball w F.r})
    {H l l' : ℝ} (hHq : F.E q + F.eps - H ≤ l) (hHw : F.E w + F.eps - H ≤ l)
    (hJump : F.E q + F.eps - H ≤ l') :
    F.density H * sqDist (F.average q) (F.average w) ≤
      6 * k⁻¹ * (F.poincare * F.cap⁻¹ * F.expFactor l * F.G +
        F.expFactor l' * insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces) := by
  have hs₀ : 0 < s := by linarith
  let T := fun z : Spins R 3 × Sph 2 => insertionMap ψ (D*s) s frame p
    (baseSite D s p) z.2 sign z.1
  have hT : Measurable T := measurable_insert hψ hD hs₀ hf p _ _
  let S := Prod.fst ⁻¹' ball q d ∩ T ⁻¹' ball w F.r
  have hS : MeasurableSet S :=
    (measurableSet_ball.preimage measurable_fst).inter (measurableSet_ball.preimage hT)
  have : IsProbabilityMeasure (sphUnif 2) := isProbabilityMeasure_sphUnif (by decide)
  have := area_probability F.patch F.exterior
  let A := F.areaMeasure.prod (sphUnif 2)
  let ν := A.restrict S
  have hν : k ≤ ν univ := by
    rw [Measure.restrict_apply_univ, Measure.prod_apply hS]
    have hl : ∫⁻ x, (sphUnif 2) (Prod.mk x ⁻¹' S) ∂F.areaMeasure ≥
        ∫⁻ x in ball q d, c ∂F.areaMeasure := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun a => ?_
      by_cases ha : a ∈ ball q d
      · rw [indicator_of_mem ha]
        exact (hphase a ha).trans (measure_mono fun u hu => ⟨ha, hu⟩)
      · simp [indicator_of_notMem ha]
    exact hmass.trans (by simpa using hl)
  have hmap₁ : ν.map Prod.fst ≤ F.areaMeasure := by
    refine (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq ?_
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap₂ : ν.map T ≤ F.areaMeasure :=
    (Measure.map_mono Measure.restrict_le_self hT).trans_eq
      (insert_map_phase_area hψ hD hs hR hf p sign hP F.exterior)
  have ha₁ : ∀ᵐ z ∂ν, z.1 ∈ ball q F.r :=
    (ae_restrict_mem hS).mono fun _ hz => ball_subset_ball hd hz.1
  have ha₂ : ∀ᵐ z ∂ν, T z ∈ ball w F.r := (ae_restrict_mem hS).mono fun _ hz => hz.2
  have hV₁ := (lintegral_marginal_le measurable_fst measurableSet_ball hmap₁ ha₁
    (F.measurable_variation q)).trans (lintegral_mono' (F.raw_ball_le_prob q) le_rfl)
  have hV₂ := (lintegral_marginal_le hT measurableSet_ball hmap₂ ha₂
    (F.measurable_variation w)).trans (lintegral_mono' (F.raw_ball_le_prob w) le_rfl)
  let g := fun z : Spins R 3 × Sph 2 => sqDist (F.f (T z)) (F.f z.1)
  have hg : Measurable g := by
    unfold g sqDist
    exact (((F.f_meas.comp hT).sub (F.f_meas.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal
  have hJ : (∫⁻ z, g z ∂ν) ≤ ∫⁻ a in ball q d, ∫⁻ u, g (a,u) ∂sphUnif 2 ∂F.areaMeasure := by
    have hle : ν ≤ (F.areaMeasure.restrict (ball q d)).prod (sphUnif 2) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      apply Measure.restrict_mono (s := S) _ (le_refl A)
      exact fun z hz => ⟨hz.1, mem_univ z.2⟩
    exact (lintegral_mono' hle le_rfl).trans_eq (lintegral_prod g hg.aemeasurable)
  have h := integrate_split (μ := ν) (F.f_meas.comp measurable_fst) (F.f_meas.comp hT)
    (F.average q) (F.average w)
  simp_rw [Function.comp_apply, sqDist_comm (F.average q) (F.f _),
    sqDist_comm (F.f _) (F.f (T _))] at h
  have hcomp := mul_le_mul_right ((mul_le_mul_left hν _).trans
    (h.trans (mul_le_mul_right (add_le_add (add_le_add hV₁ hJ) hV₂) (3 : ℝ≥0∞))))
      (F.density H * k⁻¹)
  rw [mul_assoc (F.density H), ← mul_assoc k⁻¹, ENNReal.inv_mul_cancel hk hkt, one_mul] at hcomp
  refine hcomp.trans ?_
  change F.density H * k⁻¹ * (3 * (F.variation q +
    (∫⁻ a in ball q d, ∫⁻ u, g (a,u) ∂sphUnif 2 ∂F.areaMeasure) + F.variation w)) ≤ _
  rw [show F.density H * k⁻¹ * (3 * (F.variation q +
      (∫⁻ a in ball q d, ∫⁻ u, g (a,u) ∂sphUnif 2 ∂F.areaMeasure) + F.variation w)) =
    3 * k⁻¹ * (F.density H * F.variation q + F.density H *
      (∫⁻ a in ball q d, ∫⁻ u, g (a,u) ∂sphUnif 2 ∂F.areaMeasure) +
        F.density H * F.variation w) by rw [← mul_add, ← mul_add]; ac_rfl]
  let L := F.poincare * F.cap⁻¹ * F.expFactor l * F.G
  let J := F.expFactor l' * insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces
  have huv : F.density H * F.variation q ≤ L :=
    (F.weighted_variation hq hmq).trans (mul_le_mul_left
      (mul_le_mul_right (F.expFactor_mono hHq) _) _)
  have hwv : F.density H * F.variation w ≤ L :=
    (F.weighted_variation hw hmw).trans (mul_le_mul_left
      (mul_le_mul_right (F.expFactor_mono hHw) _) _)
  have hj : F.density H *
      (∫⁻ a in ball q d, ∫⁻ u, g (a,u) ∂sphUnif 2 ∂F.areaMeasure) ≤ 2 * J := by
    have hh := jump_integral_le F (ψ := ψ) (frame := frame) hp hd hq hmq hi (H := H) sign
    exact hh.trans ((mul_le_mul_left (mul_le_mul_right (F.expFactor_mono hJump) 2) _).trans_eq
      (by dsimp only [J]; ac_rfl))
  refine (mul_le_mul_right (add_le_add (add_le_add huv hj) hwv) _).trans_eq ?_
  change 3 * k⁻¹ * (L + 2 * J + L) = 6 * k⁻¹ * (L + J)
  ring

/-- A single radius and mass budget works for all jump balls on the bounded patch. -/
theorem uniform_jump_average {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s r : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hr : 0 < r) (N : ℕ) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      ∀ (R : ℕ) [NeZero R], 100000 * (D*s+1) < R →
      ∀ (F : FibreBounds R), F.r = r → F.patch.card ≤ N →
      ∀ (frame : Sph 3 → Sph 3), Del.IsFrame frame →
      ∀ (faces : Finset (Site R R)), (∀ p ∈ faces, testSquare D s p ⊆ F.patch) →
      ∀ (u v : Spins R 3) (M : ℝ), agreesOff F.patch F.exterior u →
      agreesOff F.patch F.exterior v →
      marginAt F.tests F.patch F.δ u → marginAt F.tests F.patch F.δ v →
      F.E u ≤ M + 4 * F.eps → F.E v ≤ M + 4 * F.eps →
      profileJump ψ D s frame faces F.E M F.eps F.δ u v →
      F.density (M - F.eps) * sqDist (F.average u) (F.average v) ≤
        6 * k⁻¹ * (F.poincare * F.cap⁻¹ * F.expFactor (7 * F.eps) * F.G +
          F.expFactor (7 * F.eps - 4 * Real.pi) *
            insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces) := by
  have hs₀ : 0 < s := by linarith
  obtain ⟨η₀, hη₀, hclose⟩ := insertion_close hψ hD hs₀ hr
  let η := min 1 η₀
  have hη : 0 < η := lt_min one_pos hη₀
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη₂ : η ≤ η₀ := min_le_right _ _
  let d := min (r / 2) (η / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hd₂ : d ≤ r := (min_le_left _ _).trans (by linarith)
  obtain ⟨c, hc₀, hc₁, hcap⟩ := product_ball_mass N hd hd₁
  obtain ⟨c', hc'₀, hc'₁, hphase⟩ := phase_mass hη hη₁
  refine ⟨c' * c, mul_ne_zero hc'₀ hc₀, ENNReal.mul_ne_top hc'₁ hc₁, ?_⟩
  intro R _ hR F hFr hP frame hf faces hfaces u v M hu hv hmu hmv hEu hEv hj
  obtain ⟨p, hp, phase, sign, flat, high, hends, hmap, hmflat, hEflat⟩ := hj
  have hsmall : d ≤ F.r := hFr ▸ hd₂
  have hlocal : ∀ a ∈ ball flat d, c' ≤ sphUnif 2 {z |
      insertionMap ψ (D*s) s frame p (baseSite D s p) z sign a ∈ ball high F.r} := by
    intro a ha
    have ha' := (mem_ball.mp ha).trans_le (min_le_right (r / 2) (η / 2))
    have hb := (dist_le_pi_dist a flat (baseSite D s p)).trans_lt ha'
    refine (hphase frame hf _ _ phase hb).trans (measure_mono ?_)
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    rw [mem_ball, hFr, hmap]
    exact hclose R frame hf p (baseSite D s p) phase z sign flat a
      (ha'.trans_le (by linarith)) (hz.trans_le hη₂)
  have estimate (hq : agreesOff F.patch F.exterior flat)
      (hw : agreesOff F.patch F.exterior high) (hmq : marginAt F.tests F.patch F.δ flat)
      (hmw : marginAt F.tests F.patch F.δ high)
      (hEq : F.E flat ≤ M + 4 * F.eps) (hEw : F.E high ≤ M + 4 * F.eps) :
      F.density (M - F.eps) * sqDist (F.average flat) (F.average high) ≤
        6 * (c' * c)⁻¹ * (F.poincare * F.cap⁻¹ * F.expFactor (7 * F.eps) * F.G +
          F.expFactor (7 * F.eps - 4 * Real.pi) *
            insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces) := by
    have hmq' : c ≤ F.areaMeasure (ball flat d) := by
      rw [area_ball_eq hq]
      exact hcap F.patch (by simpa) _
    exact jump_aux F hψ hD hs hR hf hp (hfaces p hp) (sign := sign) hsmall hq hw hmq hmw
      hmflat (mul_ne_zero hc'₀ hc₀) (ENNReal.mul_ne_top hc'₁ hc₁)
      (mul_le_mul_right hmq' _) hlocal (by linarith [F.eps_pos]) (by linarith [F.eps_pos])
      (by linarith)
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact estimate hu hv hmu hmv hEu hEv
  · rw [sqDist_comm]
    exact estimate hv hu hmv hmu hEv hEu

end

end SigmaModel.DelSliceBalls

