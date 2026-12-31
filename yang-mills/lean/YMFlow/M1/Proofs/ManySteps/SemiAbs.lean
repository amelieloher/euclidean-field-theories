module

public import YMFlow.M1.Proofs.ManySteps.JexpEq
public import YMFlow.M1.Proofs.ManySteps.Vanish
public import YMFlow.M1.Proofs.ManySteps.Moments
public import YMFlow.M1.Proofs.ManySteps.Expect
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Misc.Misc09

/-!
# The semigroup law, abstractly: independent blocks
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem growsPoly_common {B1 B2 : Field ℤ (Lie N)} (h1 : GrowsPoly B1) (h2 : GrowsPoly B2) :
    ∃ (CB : ℝ) (q : ℕ), 0 ≤ CB ∧ (∀ e : Link ℤ, ‖B1 e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) ∧
      ∀ e : Link ℤ, ‖B2 e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨C, q, hC, h⟩ := growsPoly_uniform (l := 2) ![B1, B2] (fun s => by
    fin_cases s
    · simpa using h1
    · simpa using h2)
  exact ⟨C, q, hC, fun e => h 0 e, fun e => h 1 e⟩

theorem act_add {K : Kern} {q : ℕ} {R CB : ℝ} (hK : RowQ K q R) {B1 B2 : Field ℤ (Lie N)}
    (hCB : 0 ≤ CB) (h1 : ∀ e : Link ℤ, ‖B1 e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (h2 : ∀ e : Link ℤ, ‖B2 e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    K.act (B1 + B2) = K.act B1 + K.act B2 := by
  funext e
  simp only [Kern.act, Pi.add_apply, smul_add]
  exact Summable.tsum_add (Summable.of_norm (act_bound hK B1 hCB h1 e).1)
    (Summable.of_norm (act_bound hK B2 hCB h2 e).1)

theorem integrable_eval {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    Integrable (fun ω => Pl.eval (A + Y ω)) P :=
  integrable_finsetSum _ fun l _ => integrable_term_tsum hYm hM hν hP hCA hA l

/-- The semigroup law for two independent blocks `Y1`, `Y2` with `Y = Y1 + J_{m',i} Y2`. -/
theorem semigroup_abs {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C)
    (hMo : _root_.YMFlow.Facts.Gauss.MomentStmt) {m' i i' : ℕ} {V1 V2 V : ℝ}
    (hV1 : ∀ e, covMulti p m' i e e ≤ V1) (hV2 : ∀ e, covMulti p (m' + i) i' e e ≤ V2)
    (hV : ∀ e, covMulti p m' (i + i') e e ≤ V) {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {Y1 Y2 Y : Ω₀ → Field ℤ (Lie N)}
    (hY1 : IsCentredGaussianField μ Y1 (scalarCov (covMulti p m' i)))
    (hY2 : IsCentredGaussianField μ Y2 (scalarCov (covMulti p (m' + i) i')))
    (hY : IsCentredGaussianField μ Y (scalarCov (covMulti p m' (i + i'))))
    (hind : IndepFun Y1 Y2 μ)
    (hsplit : ∀ᵐ ω ∂μ, Y ω = Y1 ω + (Jmulti p m' i).act (Y2 ω))
    {d : ℕ} {P Q : Poly N d} {ν ν' : ℝ} (hν : 0 < ν) (hν' : 0 < ν') (hP : P.wnorm ν ≠ ⊤)
    (hQ' : Q.wnorm ν' ≠ ⊤) (hQ : ∀ B, GrowsPoly B → Jexp p m' i P B = Q.eval B)
    {B : Field ℤ (Lie N)} (hB : GrowsPoly B) :
    Jexp p (m' + i) i' Q B = Jexp p m' (i + i') P B := by
  classical
  have hM1 : MomBound μ Y1 (momConst N V1) :=
    gauss_momBound hMo hY1 (fun e a => by simpa [scalarCov] using hV1 e)
  have hM2 : MomBound μ Y2 (momConst N V2) :=
    gauss_momBound hMo hY2 (fun e a => by simpa [scalarCov] using hV2 e)
  have hM : MomBound μ Y (momConst N V) :=
    gauss_momBound hMo hY (fun e a => by simpa [scalarCov] using hV e)
  rw [Jexp_eq_integral hJ hMo hV2 hY2 Q hν' hQ' hB, Jexp_eq_integral hJ hMo hV hY P hν hP hB]
  obtain ⟨CB, q, hBb⟩ := hB
  have hCB0 : 0 ≤ CB := GrowsPoly.const_nonneg hBb
  obtain ⟨R2, hR2⟩ := jrowQ hJ (m' + i) i' q
  set J := Jmulti p m' i with hJdef
  set A : Field ℤ (Lie N) := (Jmulti p (m' + i) i').act B with hAdef
  have hAg : GrowsPoly A := GrowsPoly_act hR2 hCB0 hBb
  have hJB : Jmulti p m' (i + i') = J.comp (Jmulti p (m' + i) i') :=
    Jmulti_add hJ.hb hJ.hc hJ.hC hJ.hL m' i i'
  -- the integrand on the pair
  set G : Field ℤ (Lie N) × Field ℤ (Lie N) → ℝ := fun y => P.eval (J.act (A + y.2) + y.1) with hG
  have hGm : Measurable G :=
    (Lib.Misc.measurable_eval P).comp (((Lib.Misc.measurable_act' J).comp (measurable_const.add measurable_snd)).add
      measurable_fst)
  have hpair : Measurable fun ω => (Y1 ω, Y2 ω) := hY1.1.prodMk hY2.1
  have hae : ∀ᵐ ω ∂μ, P.eval ((Jmulti p m' (i + i')).act B + Y ω) = G (Y1 ω, Y2 ω) := by
    filter_upwards [hsplit, ae_growsPoly hY2.1 hM2] with ω hs hg2
    obtain ⟨CB2, q2, hCB2, hAb, hYb⟩ := growsPoly_common hAg hg2
    obtain ⟨R1, hR1⟩ := jrowQ hJ m' i q2
    have hcomp : (Jmulti p m' (i + i')).act B = J.act A := by
      rw [hJB]
      funext e
      obtain ⟨R2', hR2'⟩ := jrowQ hJ m' i q
      obtain ⟨R2'', hR2''⟩ := jrowQ hJ (m' + i) i' q
      exact comp_act hR2' hR2'' B hCB0 hBb e
    have hadd := act_add hR1 hCB2 hAb hYb
    simp only [hG]
    rw [hcomp, hs, hadd]
    congr 1
    abel
  have hint0 : Integrable (fun ω => P.eval ((Jmulti p m' (i + i')).act B + Y ω)) μ := by
    obtain ⟨R, hR⟩ := jrowQ hJ m' (i + i') q
    exact integrable_eval hY.1 hM hν hP (mul_nonneg hCB0 hR.nonneg)
      (fun e => (act_bound hR B hCB0 hBb e).2)
  have hint1 : Integrable (fun ω => G (Y1 ω, Y2 ω)) μ := hint0.congr hae
  have hmap : μ.map (fun ω => (Y1 ω, Y2 ω)) = (μ.map Y1).prod (μ.map Y2) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY1.1.aemeasurable hY2.1.aemeasurable).1 hind
  have hint2 : Integrable G ((μ.map Y1).prod (μ.map Y2)) := by
    rw [← hmap]
    exact (integrable_map_measure hGm.aestronglyMeasurable hpair.aemeasurable).2 hint1
  have step1 : ∫ ω, P.eval ((Jmulti p m' (i + i')).act B + Y ω) ∂μ =
      ∫ y2, ∫ y1, G (y1, y2) ∂(μ.map Y1) ∂(μ.map Y2) := by
    rw [integral_congr_ae hae, ← integral_prod_symm G hint2, ← hmap,
      integral_map hpair.aemeasurable hGm.aestronglyMeasurable]
  rw [step1]
  have hH : StronglyMeasurable fun y2 => ∫ y1, G (y1, y2) ∂(μ.map Y1) :=
    hGm.stronglyMeasurable.integral_prod_left'
  rw [integral_map hY2.1.aemeasurable hH.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_growsPoly hY2.1 hM2] with ω hg2
  have hgp : GrowsPoly (A + Y2 ω) := growsPoly_add hAg hg2
  obtain ⟨CB2, q2, hCB2, hAb, hYb⟩ := growsPoly_common hAg hg2
  have hmeas : Measurable fun y1 : Field ℤ (Lie N) => G (y1, Y2 ω) :=
    hGm.comp (measurable_id.prodMk measurable_const)
  have e1 : ∫ y1, G (y1, Y2 ω) ∂(μ.map Y1) =
      ∫ ω', P.eval (J.act (A + Y2 ω) + Y1 ω') ∂μ := by
    rw [integral_map hY1.1.aemeasurable hmeas.aestronglyMeasurable]
  rw [e1, ← Jexp_eq_integral hJ hMo hV1 hY1 P hν hP hgp, hQ _ hgp]

end YMFlow.M1.ManySteps
