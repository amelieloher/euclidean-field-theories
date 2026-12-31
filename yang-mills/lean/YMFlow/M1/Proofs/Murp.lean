module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Murp.Pos
import YMFlow.Lib.Torus.Torus01

/-!
# Statement 9.4 (s:murp): invariance and reflection positivity of an infinite-volume limit

(a) is `limit_translate`, `limit_refl` (`Murp/Limit.lean`); (b) is the algebra of `Murp/Forms.lean`;
(c) is `B_nonneg` (Statement 5.2) and `B1_nonneg` (Statement 9.2), below.
-/

public section

namespace YMFlow.M1.Murp

open YMFlow MeasureTheory Filter Topology

variable {N : ℕ}

theorem proj_unit (L : ℕ+) : proj L (unit 3 : Pt ℤ) = unit 3 := by
  funext k
  by_cases hk : k = 3 <;> simp [proj, unit, hk]

theorem periodic_translate_unit (L : ℕ+) (U : Field (Torus L) (SU N)) :
    periodic L (translate (unit 3) U) = translate (unit 3) (periodic L U) := by
  have := Lib.Torus.periodic_translate L (unit 3) U
  rwa [proj_unit] at this

theorem tilde_dependsOn_half (L : ℕ+) (h K : ℕ) (hLh : (L : ℕ) = 2 * h) (hKh : K + 3 ≤ h)
    {F : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hY : DependsOn F ↑Y)
    (hYK : ∀ e ∈ Y, 0 ≤ e.1 3 ∧ e.1 3 ≤ K) :
    DependsOn (tilde L F) (linksWithin (InHalf L 3 0)) := fun U U' hUU =>
  tilde_dependsOn L h K hLh hKh hY hYK U U' fun e he => hUU e (plus_sub_half L h hLh he)

/-- `B(F,F) ≥ 0` (Statement 9.4(c)), by Statement 5.2 on `L_k ≥ 2K+6`. -/
theorem B_nonneg (hS : SiteRP.Stmt N) {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))}
    {L : ℕ → ℕ+} (hev : ∀ k, Even (L k : ℕ)) (hL : Tendsto (fun k => (L k : ℕ)) atTop atTop)
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) : 0 ≤ Murp.B μ F F := by
  obtain ⟨K, Y, hY, hYK⟩ := exists_bound hF
  have hc := hF.1
  have h1 := InfVol.tendsto_integral_of_tendsto hconv
    (Ψ := fun U => F (reflect4.pull U) * F U) ((continuous_comp_refl hc).mul hc)
  refine ge_of_tendsto h1 ?_
  filter_upwards [hL.eventually (eventually_ge_atTop (2 * K + 6))] with k hk
  obtain ⟨h, hh⟩ := hev k
  have hLh : (L k : ℕ) = 2 * h := by omega
  have hnn := ((hS (L k) (by omega) (hev k) β 3 0).1 (tilde (L k) F)
    ⟨tilde_measurable _ hc, tilde_bounded _ hc⟩
    (tilde_dependsOn_half (L k) h K hLh (by omega) hY hYK)).2
  have e : (fun U : Field (Torus (L k)) (SU N) =>
      F (reflect4.pull (periodic (L k) U)) * F (periodic (L k) U)) =
      fun U => tilde (L k) F U * tilde (L k) F ((reflSym (L k) 3 0).pull U) := by
    funext U
    simp only [tilde, periodic_refl, mul_comm]
  simp only [e]
  exact hnn

/-- `B_1(F,F) ≥ 0` (Statement 9.4(c)), by translation invariance and Statement 9.2 on `L_k ≥ 2K+6`. -/
theorem B1_nonneg (hR : LinkRP.Stmt N) {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (Field ℤ (SU N))}
    {L : ℕ → ℕ+} (hev : ∀ k, Even (L k : ℕ)) (hL : Tendsto (fun k => (L k : ℕ)) atTop atTop)
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) : 0 ≤ Murp.B1 μ F F := by
  obtain ⟨K, Y, hY, hYK⟩ := exists_bound hF
  have hc := hF.1
  have h1 := InfVol.tendsto_integral_of_tendsto hconv
    (Ψ := fun U => F (reflect4.pull U) * F (translate (unit 3) U))
    ((continuous_comp_refl hc).mul (continuous_theta hc))
  refine ge_of_tendsto h1 ?_
  filter_upwards [hL.eventually (eventually_ge_atTop (2 * K + 6))] with k hk
  obtain ⟨h, hh⟩ := hev k
  have hLh : (L k : ℕ) = 2 * h := by omega
  have hnn := hR (L k) h hLh (by omega) β hβ (tilde (L k) F)
    (tilde_measurable _ hc) (tilde_bounded _ hc)
    (tilde_dependsOn (L k) h K hLh (by omega) hY hYK) (tilde_gaugeInv _ hF.2.1)
  set Φ : Field (Torus (L k)) (SU N) → ℝ := fun V =>
    tilde (L k) F ((reflSym (L k) 3 0).pull (translate (-unit 3) V)) * tilde (L k) F V with hΦ
  have e1 : ∫ U : Field (Torus (L k)) (SU N),
      F (reflect4.pull (periodic (L k) U)) * F (translate (unit 3) (periodic (L k) U))
        ∂wilsonLaw (L k) β = ∫ U, Φ (translate (unit 3) U) ∂wilsonLaw (L k) β := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [hΦ, tilde, translate_translate, add_neg_cancel, translate_zero, periodic_refl,
      periodic_translate_unit]
  have e2 : ∀ V, Φ V = tilde (L k) F V * tilde (L k) F ((LinkRP.reflT (L k)).pull V) := by
    intro V
    simp only [hΦ, refl_translate, mul_comm]
  rw [e1, integral_wilsonLaw_translate (L k) β (unit 3) Φ]
  simp only [e2]
  exact hnn

/-- **Statement 9.4.** -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.SiteRP.Stmt N) →
    (_root_.YMFlow.LinkRP.Stmt N) → _root_.YMFlow.Murp.Stmt N := by
  intro N _ hS hR β hβ L₂ hL₂ μ ⟨L, hdiv, hL, hconv⟩
  have hev : ∀ k, Even (L k : ℕ) := fun k =>
    even_iff_two_dvd.2 ((even_iff_two_dvd.1 hL₂).trans (hdiv k))
  have hI : Invariant μ := ⟨fun Ψ hΨ v => limit_translate hconv hΨ v,
    fun Ψ hΨ => limit_refl hS hev hL hconv hΨ⟩
  refine ⟨fun Ψ hΨ v => ⟨hI.shift Ψ hΨ.1 v, hI.refl Ψ hΨ.1⟩, ?_, ?_, ?_⟩
  · intro F hF G hG
    exact ⟨B_symm hI hF.1 hG.1, B1_symm hI hF.1 hG.1, B1_eq_B_theta hI hF.1 hG.1,
      B_theta hI hF.1 hG.1⟩
  · intro F hF F' hF' G hG c
    exact ⟨B_add F F' G hF.1 hF'.1 hG.1, B_smul c F G, B1_add F F' G hF.1 hF'.1 hG.1,
      B1_smul c F G⟩
  · intro F hF
    exact ⟨B_nonneg hS hev hL hconv hF, B1_nonneg hR hβ hev hL hconv hF⟩

end YMFlow.M1.Murp
