module

public import SigmaModel.Statements.Del.Profiles
import SigmaModel.Proofs.Compact.Laws.LawGuards
import SigmaModel.Proofs.Compact.LocalCentres.Pullback
import SigmaModel.Proofs.Del.InsertionImage.Core
import SigmaModel.Proofs.Del.InsertionImage.Energy
import SigmaModel.Proofs.Del.InsertionImage.Profile

/-!
# DelInsertionImage (P2:L3992–3995)

The image under the insertion map of the compact law restricted to the insertion event is
at most `exp ((4π + eps) b)` times the compact law. The map preserves the product measure
(`DelInsertionGeometry`), and on the event the density decreases by at most that factor,
since the flat-field increment (`DelCompactProfileEnergy`) is at most `4π + 3 eps / 4` and
the change of the exterior costs at most `eps / 4`.
-/

public section

namespace SigmaModel

open Compact Stiff Del Hist MeasureTheory
open scoped ENNReal

namespace DelInsertionImage

/-- A measure-preserving map of the product law which raises the compact energy by at most
`c` on an event, keeping chart and cutoffs, has a bounded image density there. -/
theorem map_restrict_compactLaw_le {R : ℕ} [NeZero R] (hR : 3 ≤ R) {t : Tests}
    (hg : CutoffGuards (R := R) (n := 3) t) {b : ℝ} (hb : 0 < b) (U : Spins R 3 → ℝ)
    (hU : ContinuousOn U (chart t.τ)) {T : Spins R 3 → Spins R 3} (hT : Measurable T)
    (hmp : (productUnif (Site R R) 3).map T = productUnif (Site R R) 3)
    (Ev : Set (Spins R 3)) (c : ℝ)
    (hpt : ∀ q ∈ Ev, q ∈ chart t.τ → (∀ x, t.χ q x ≠ 0) →
      T q ∈ chart t.τ ∧ (∀ x, t.χ (T q) x = t.χ q x) ∧
        spinEnergy t U (T q) ≤ spinEnergy t U q + c) :
    ((compactLaw t b U).restrict Ev).map T ≤
      ENNReal.ofReal (Real.exp (c * b)) • compactLaw t b U := by
  classical
  have hmeas := (CompactLawGuards.proof 3 R le_rfl hR t hg.1 hg.2.1 hg.2.2 b U hb hU).1
  set f : Spins R 3 → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (compactWeight t b U q / compactZ t b U) with hfdef
  have hf : Measurable f := (hmeas.div_const _).ennreal_ofReal
  have hw0 (q : Spins R 3) : 0 ≤ compactWeight t b U q := by
    unfold compactWeight
    split_ifs
    · exact mul_nonneg (Real.exp_nonneg _)
        (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
    · exact le_rfl
  have hZ : 0 ≤ compactZ t b U := integral_nonneg hw0
  have hle : ∀ q ∈ Ev, f q ≤ ENNReal.ofReal (Real.exp (c * b)) * f (T q) := by
    intro q hq
    have key : compactWeight t b U q ≤ Real.exp (c * b) * compactWeight t b U (T q) := by
      by_cases h0 : compactWeight t b U q = 0
      · rw [h0]
        exact mul_nonneg (Real.exp_nonneg _) (hw0 _)
      have hsupp : q ∈ chart t.τ ∧ ∀ x, t.χ q x ≠ 0 := by
        unfold compactWeight at h0
        split_ifs at h0 with hc
        · exact ⟨hc, fun x => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) x
            (Finset.mem_univ _)⟩
        · exact absurd rfl h0
      obtain ⟨hc, hχ, hE⟩ := hpt q hq hsupp.1 hsupp.2
      unfold compactWeight
      rw [ite_eq_left hsupp.1, ite_eq_left hc]
      simp only [hχ]
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
      have := mul_le_mul_of_nonneg_left hE hb.le
      unfold spinEnergy at this
      linarith
    change ENNReal.ofReal _ ≤ _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right key hZ)
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.map_apply hT hS, Measure.restrict_apply (hT hS), Measure.smul_apply, smul_eq_mul]
  change (productUnif (Site R R) 3).withDensity f (T ⁻¹' S ∩ Ev) ≤
    _ * (productUnif (Site R R) 3).withDensity f S
  have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
  have : IsProbabilityMeasure (productUnif (Site R R) 3) := by
    unfold productUnif; infer_instance
  rw [withDensity_apply' _, withDensity_apply _ hS]
  refine (setLIntegral_mono ((hf.comp hT).const_mul _) fun q hq => hle q hq.2).trans ?_
  refine (lintegral_mono_set Set.inter_subset_left).trans_eq ?_
  calc
    _ = ENNReal.ofReal (Real.exp (c * b)) *
        ∫⁻ q in T ⁻¹' S, f (T q) ∂productUnif (Site R R) 3 :=
      lintegral_const_mul _ (hf.comp hT)
    _ = _ := by rw [← setLIntegral_map hS hf hT, hmp]

private theorem continuousOn_of_smooth_extension {R n : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension U)
      (ambientChart (chart τ))) : ContinuousOn U (chart τ) := by
  have hc : Continuous fun (q : Config (Site R R) n) (x : Site R R) => (q x : Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h1 := h.continuousOn.comp hc.continuousOn
    (fun q hq => CompactLocalCentres.ambientChart_coe _ q hq)
  exact h1.congr fun q _ => (CompactLocalCentres.normalizedExtension_coe U q).symm

private theorem div_le_of_div_le {a d s : ℝ} (hd : 0 < d) (hs : 0 < s) (h : a / d ≤ s) :
    a / s ≤ d := by
  rw [div_le_iff₀ hs, mul_comm]
  exact (div_le_iff₀ hd).mp h

/-- The conclusion of DelInsertionImage for one energy on one torus. -/
private theorem image_on_torus (hgeom : DelInsertionGeometry.Stmt) {R : ℕ} [NeZero R]
    (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := 3) t) {ψ : ℝ → ℝ}
    (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    {U : Spins R 3 → ℝ} (hU : ContinuousOn U (chart t.τ)) {b K Cp eps ratio scale err : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (hCp : 0 ≤ Cp) (hz : Sizes R t K Cp eps ratio scale)
    (herr : err ≤ 3 * eps / 4)
    (hlip : ∀ (q q' : Spins R 3) (A : Finset (Site R R)), q ∈ chart t.τ →
      (∀ x ∉ A, q' x = q x) →
      (∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q e ≤ t.τ / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε < t.τ / 8 → ε ≤ 1 / 2 → (∀ x, ‖(q' x : Amb 3) - q x‖ ≤ ε) →
      |spinEnergy t U q' - spinEnergy t U q| ≤ K * A.card * ε)
    (hround :
      let w := insertionProfile ψ (ratio * scale) scale (ContinuousLinearEquiv.refl ℝ E2)
      (∀ z, ‖w z‖ = 1) ∧
      (∀ z, 2 * ratio * scale ≤ ‖z‖ → w z = EuclideanSpace.single 2 1) ∧
      ∀ z z', ‖w z - w z'‖ ≤ Cp / scale * ‖z - z'‖)
    (p : Site R R) (phase : Sph 2) (sign : Fin 2)
    (hprof : ∀ (q' : Spins R 3) (c : Sph 3), q' ∈ chart t.τ → Ecut t.rate q' < 3 * t.T →
      (∀ x, ‖faceOffset p x - 0‖ ≤ 4 * ratio * scale → q' x = c) →
      |spinEnergy t U (exactInsert ψ (ratio * scale) scale frame p 0 c phase sign q') -
        spinEnergy t U q' - 4 * Real.pi| ≤ err) :
    Measurable (insertionMap ψ (ratio * scale) scale frame p (baseSite ratio scale p)
        phase sign) ∧
      ((compactLaw t b U).restrict (insertionEvent ratio scale p)).map
          (insertionMap ψ (ratio * scale) scale frame p (baseSite ratio scale p) phase sign) ≤
        ENNReal.ofReal (Real.exp ((4 * Real.pi + eps) * b)) • compactLaw t b U := by
  have h1r := hz.ratio_one
  have h4s := hz.scale_four
  have hs0 : 0 < scale := by linarith
  have hDs : 4 ≤ ratio * scale := h4s.trans (le_mul_of_one_le_left hs0.le h1r)
  obtain ⟨hmeas, hfar, hmp⟩ := (hgeom ψ hψ frame hf ratio scale h1r (by linarith) hDs R
    hz.side).2 scale hs0.le le_rfl p
  have hTm : Measurable (insertionMap ψ (ratio * scale) scale frame p
      (baseSite ratio scale p) phase sign) :=
    (hmeas.comp (measurable_id.prodMk (measurable_const (a := (phase, sign)))) :)
  refine ⟨hTm, ?_⟩
  refine map_restrict_compactLaw_le hR hg hb U hU hTm (hmp phase sign) _ _
    fun q hev hq hχ => ?_
  exact insertion_pointwise (E := spinEnergy t U) hg hf hK hCp hz herr hlip hround p phase
    sign q hprof (hfar phase sign q) hq hχ hev

end DelInsertionImage

open DelInsertionImage

/-- DelInsertionImage from the geometry of the insertion map and the flat-field energy. -/
theorem DelInsertionImage.proof_of (h₁ : DelCompactProfileEnergy.Stmt)
    (h₂ : DelInsertionGeometry.Stmt) : DelInsertionImage.Stmt := by
  intro L r hr ψ hψ frame hf eps heps
  obtain ⟨C, hC, hCP⟩ := h₁ L r hr ψ hψ frame hf
  obtain ⟨K, hK, hlip⟩ := level_energy_lipschitz r hr
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  have hε : 0 < r.t.ε := ht.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨max 1 (4 * C / eps), le_max_left _ _, fun ratio hratio => ?_⟩
  have h1r : 1 ≤ ratio := (le_max_left _ _).trans hratio
  obtain ⟨CD, smin₁, H₁, hCD, -, -, hprof⟩ := hCP ratio h1r
  obtain ⟨Cp, hCp, hround⟩ := round_profile_bounds hψ h1r
  set m := min r.t.ε (min (r.t.τ / 16) (1 / 2)) with hmdef
  have hm : 0 < m := lt_min hε (lt_min (by positivity) (by norm_num))
  set smin := max 4 (max smin₁ (max ((80 * ratio + Cp) / m)
    (max (200000 * ratio ^ 4 / (r.t.T / 2))
      (max (K * (2420 * ratio ^ 3) / (eps / 8)) (CD / (eps / 4)))))) with hsmin
  have h4 : 4 ≤ smin := le_max_left _ _
  refine ⟨smin, le_trans (by norm_num) h4, fun scale hscale => ?_⟩
  simp only [hsmin, max_le_iff] at hscale
  obtain ⟨hs4, hs1, hsm, hsw, hsK, hsC⟩ := hscale
  have hs0 : 0 < scale := by linarith
  refine ⟨max (scale ^ 2) (max H₁ (CD / (eps / 4))), le_max_left _ _,
    fun H β R hH hs D hD i => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨-, hH₁, hHC⟩ := hH
  let _ := (r.schedule H β R).levelNeZero hs false i
  intro hside p phase sign
  have hside' : 100000 * (ratio * scale + 1) <
      ((r.schedule H β R).sideAt false i : ℝ) := by
    have : (0 : ℝ) ≤ (r.s₀ : ℝ) := Nat.cast_nonneg _
    linarith
  have h3 : 3 ≤ (r.schedule H β R).sideAt false i :=
    hs.2.2.2.2.2.2.2.2.1 false i (by omega)
  have hCG := (hD.2.2.2.2.1 false i).1
  have hbH : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 i.val (by omega)
  have hH1 : (1 : ℝ) ≤ H := hs.2.2.2.2.1
  have hb : 0 < D.b i.val := by linarith
  have hUc := continuousOn_of_smooth_extension ((hD.2.1 i).1 false).1.1
  have herr : C / ratio ^ 2 + CD / scale + CD / D.b i.val ≤ 3 * eps / 4 := by
    have e1 : C / ratio ^ 2 ≤ eps / 4 := by
      refine div_le_of_div_le (by positivity) (by positivity) ?_
      refine le_trans ?_ (le_self_pow₀ h1r two_ne_zero)
      refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans hratio)
      field_simp
    have e2 : CD / scale ≤ eps / 4 := div_le_of_div_le (by positivity) hs0 hsC
    have e3 : CD / D.b i.val ≤ eps / 4 :=
      div_le_of_div_le (by positivity) hb (hHC.trans hbH)
    linarith
  have hz : Sizes ((r.schedule H β R).sideAt false i) r.t K Cp eps ratio scale :=
    ⟨h1r, hs4, hside', div_le_of_div_le hm hs0 hsm,
      div_le_of_div_le (by positivity) hs0 hsw,
      div_le_of_div_le (by positivity) hs0 hsK⟩
  have hprof' := hprof H β R hH₁ hs D hD i scale hs1 hside p 0 (by simp)
  exact image_on_torus h₂ h3 hCG hψ hf hUc hb hK.le hCp.le hz herr (hlip H β R hs D hD i)
    (hround scale hs0) p phase sign
    (fun q' c hq' hE hflat => hprof' q' c hq' hE hflat phase sign)

end SigmaModel
