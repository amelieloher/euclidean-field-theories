module

public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Disintegration
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.Convex.Integral

/-!
# Jensen's inequality at the cuts

The cut identity and the ratio estimate give a single error for all densities in
(9.1), in Section 9.1.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ

private theorem log_join_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p H q : X → ℝ} (hp : Measurable p) (hH : Measurable H) (hq : Measurable q)
    (hp_pos : ∀ z, 0 < p z) (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : (∫ z, q z ∂μ) = 1)
    (hcut : Integrable (fun z => p z * Real.exp (H z)) μ)
    (hqH : Integrable (fun z => q z * (H z + Real.log (p z / q z))) μ) :
    (∫ z, q z * (H z + Real.log (p z / q z)) ∂μ) ≤
      Real.log (∫ z, p z * Real.exp (H z) ∂μ) := by
  let f (z : X) := H z + Real.log (p z / q z)
  let ν := μ.withDensity fun z => ENNReal.ofReal (q z)
  have hqm : Measurable (fun z => ENNReal.ofReal (q z)) :=
    ENNReal.measurable_ofReal.comp hq
  have hqt : ∀ᵐ z ∂μ, ENNReal.ofReal (q z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hq_one' : (∫⁻ z, ENNReal.ofReal (q z) ∂μ) = 1 := by
    have hqi : Integrable q μ := by
      by_contra hn
      rw [integral_undef hn] at hq_one
      exact zero_ne_one hq_one
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq_nonneg), hq_one,
      ENNReal.ofReal_one]
  let : IsProbabilityMeasure ν := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hq_one']⟩
  have hf : Measurable f := hH.add (Real.measurable_log.comp (hp.div hq))
  have hi {g : X → ℝ} : Integrable g ν ↔ Integrable (fun z => q z * g z) μ := by
    simpa only [ν, ENNReal.toReal_ofReal (hq_nonneg _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (g := g) hqm hqt)
  have hle (z : X) : q z * Real.exp (f z) ≤ p z * Real.exp (H z) := by
    rcases (hq_nonneg z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
      exact mul_nonneg (hp_pos _).le (Real.exp_pos _).le
    · dsimp only [f]
      rw [Real.exp_add, Real.exp_log (div_pos (hp_pos _) hz)]
      exact le_of_eq (by field_simp [hz.ne'])
  have hexp : Integrable (fun z => q z * Real.exp (f z)) μ :=
    hcut.mono' (hq.mul hf.exp).aestronglyMeasurable <| ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hq_nonneg z) (Real.exp_pos _).le)]
      exact hle z
  have hrewrite (g : X → ℝ) : (∫ z, g z ∂ν) = ∫ z, q z * g z ∂μ := by
    simpa only [ν, ENNReal.toReal_ofReal (hq_nonneg _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul hqm hqt g
  have hj := (convexOn_exp.map_integral_le (μ := ν) (f := f) Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) (hi.mpr hqH) (hi.mpr hexp))
  rw [hrewrite f, hrewrite (fun z => Real.exp (f z))] at hj
  have hA := hj.trans (integral_mono hexp hcut hle)
  exact (Real.exp_le_exp.mp (by rw [Real.exp_log ((Real.exp_pos _).trans_le hA)]; exact hA))

private theorem cut_integral_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ ⊤)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) (ω : Ω) (g : ℝ≥0∞) (hg : g < ⊤)
    (hω : cutMass η d v ξ r x y ω = g) (q : (Fin k → Plane) → ℝ)
    (hq : Measurable q) (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : (∫ z, q z) = 1) :
    let H (z : Fin k → Plane) := ∑ j : Fin (k + 1), twoEndedHeight η d v ξ
      (r j.castSucc) (r j.succ) (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω
    let p := bridgeCutDensity r x y
    Integrable (fun z => q z * (H z + Real.log (p z / q z))) →
      (∫ z, q z * (H z + Real.log (p z / q z))) ≤ Real.log g.toReal := by
  intro H p hqH
  have hp := CutsProof.measurable_bridgeCutDensity r x y
  have hpos := CutsProof.bridgeCutDensity_pos r (CutsProof.strictMono_times r hr) x y
  have hHj (j : Fin (k + 1)) : Measurable (fun z : Fin k → Plane =>
      twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω) := by
    have hc : Continuous (fun z : Plane × Plane =>
        twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) z.1 z.2 ω) :=
      (Foundations.twoEndedConvex η d v ⊤ hd hv hdl Ω P ξ
        hξ (r j.castSucc) (r j.succ) (hr j)).2.2.2 ω
    let endpoints (z : Fin k → Plane) := (cutPositions x y z j.castSucc, cutPositions x y z j.succ)
    have he : Measurable endpoints :=
      (CutsProof.measurable_cutPositions (k := k) x y j.castSucc).prodMk
        (CutsProof.measurable_cutPositions (k := k) x y j.succ)
    change Measurable ((fun z : Plane × Plane =>
      twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) z.1 z.2 ω) ∘ endpoints)
    exact hc.measurable.comp he
  have hH : Measurable H := Finset.measurable_sum _ fun j _ => hHj j
  have hM : (∫⁻ z, ENNReal.ofReal (p z * Real.exp (H z))) = g := by
    rw [← hω, cutMass]
    refine lintegral_congr fun z => ?_
    dsimp only [H, p]
    rw [Real.exp_sum, ENNReal.ofReal_mul (hpos z).le,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  have hn (z : Fin k → Plane) : 0 ≤ p z * Real.exp (H z) :=
    mul_nonneg (hpos z).le (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (fun z => p z * Real.exp (H z)) volume :=
    (hp.mul hH.exp).aestronglyMeasurable
  have hI : Integrable (fun z => p z * Real.exp (H z)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ hn)).1 (hM.trans_ne hg.ne)
  have hJ := log_join_integral hp hH hq hpos hq_nonneg hq_one hI hqH
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm, hM] at hJ
  exact hJ

/-- The free join inequality (9.1), with the error shared by all densities. -/
public theorem jensenJoin_of (h1 : CutsJoins.partBounds.Stmt) :
    JensenJoin.Stmt := by
  intro η Cw hCw
  obtain ⟨C, hC, hbounds⟩ := h1 η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw k hk r hr x y
  let s := r 0
  let t := r (Fin.last (k + 1))
  let F := twoEndedHeight η d v ξ s t x y
  let M := cutMass η d v ξ r x y
  have hw' := hw.toWindow
  have hdl : ENNReal.ofReal d ≤ ⊤ := le_top
  have hr' := CutsProof.strictMono_times r hr
  have hst : s + 2 ≤ t := (hr 0).trans (hr'.monotone (Fin.le_last _))
  have hF := Foundations.twoEndedConvex η d v ⊤ hw'.d_pos hw'.v_pos.le hdl Ω P ξ
    hξ.toIsWhiteNoise s t hst
  obtain ⟨g, hg, hMg, hcond⟩ :=
    (cutsJoins_partIdentity η d v ⊤ hw'.d_pos hw'.v_pos hdl Ω P ξ hξ k hk r hr x y).1
  have hg' := hg.mono (CutsProof.cutSigma_le r hξ.toIsWhiteNoise) le_rfl
  have hgfin : (∫⁻ ω, g ω ∂P) ≠ ⊤ := by
    have hh := hcond univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hh
    rw [← hh, ← lintegral_congr_ae (hF.1.mono fun ω hω => hω x y)]
    exact (Foundations.massMeanOne η d v ⊤ hw'.d_pos hw'.v_pos.le hdl Ω P ξ
      hξ.toIsWhiteNoise (Icc (s + 1) (t - 1)) measurableSet_Icc s t
      (by linarith only [hst]) (Measure.dirac (x, y)) inferInstance).2.trans_ne
        ENNReal.one_ne_top
  let L (ω : Ω) := F ω - Real.log (g ω).toReal
  let Ξ (ω : Ω) := Real.exp (L ω)
  have hL : Measurable L :=
    (hF.2.1 x y).sub (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hg'))
  have hlog : (fun ω => Real.log (Ξ ω)) = L := funext fun _ => Real.log_exp _
  have hL_eq : L =ᵐ[P] fun ω => F ω - Real.log (M ω).toReal :=
    hMg.mono fun ω hω => by dsimp only [L, M]; rw [hω]
  obtain ⟨hmean, htail⟩ := hbounds d v hw' ⊤ le_top hdl Ω P ξ hξ k hk r hr x y
  have hmean' : (∫⁻ ω, ENNReal.ofReal |L ω| ∂P) ≤ ENNReal.ofReal (C * k) :=
    (lintegral_congr_ae (hL_eq.mono fun _ h => congrArg (fun a : ℝ => ENNReal.ofReal |a|) h)).trans_le hmean
  have hLi : Integrable L P :=
    ⟨hL.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2
      (by simpa only [Real.norm_eq_abs] using hmean'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Ξ, hL.exp, fun _ => Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · rw [hlog]
    exact hLi
  · simp only [Ξ, Real.log_exp]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hLi.abs.1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean').trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le (Nat.cast_nonneg k)))
  · intro z hz
    simp only [Ξ, Real.log_exp]
    have hevent : {ω | z < |L ω|} =ᵐ[P] {ω | z < |F ω - Real.log (M ω).toReal|} :=
      hL_eq.mono fun ω hω => by simp only [Set.mem_ofPred_eq, hω]
    rw [measureReal_def, measure_congr hevent]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail z hz)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · filter_upwards [hMg, ae_lt_top hg' hgfin] with ω hω hgt q hq hq_nonneg hq_one hqH
    have hJ := cut_integral_le hξ.toIsWhiteNoise hw'.d_pos hw'.v_pos.le hdl r hr
      x y ω (g ω) hgt hω q hq hq_nonneg hq_one hqH
    simp only [Ξ, Real.log_exp]
    exact (add_le_add_left hJ (L ω)).trans_eq (add_sub_cancel _ _)

end KPZ
