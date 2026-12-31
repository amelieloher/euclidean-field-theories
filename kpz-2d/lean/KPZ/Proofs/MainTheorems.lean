module

public import KPZ.Statements.MainTheorems
public import KPZ.Statements.Sec06.Measurements
public import KPZ.Statements.Sec10.TheoremAiii
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Sec06.Step
import KPZ.Proofs.Sec06.TheoremAi.WeakRadius
import KPZ.Proofs.Sec07.Skew
import KPZ.Proofs.TheoremAii

/-!
Theorems A and B with the common constants of Table 2
(Theorem A, Theorem B and Section 4.7).

The weak-radius arguments use a strength cutoff chosen before the grid factor and the
directional bump.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

private abbrev WeakDomain (η : Mollifier) (uStar v₀ : ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ ε : ℝ, 0 < ε →
    ε ≤ exitRadius η v uStar ε ∧
    ∀ R : ℝ, ε ≤ R → R ≤ exitRadius η v uStar ε →
      WeakCoupling η uStar (ε / R) v ∧
      (referenceCoupling η (ε / R) v)⁻¹ =
        (cutoffCoupling η v)⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε)

private theorem stepBoundMono {g ε Ri Rj L θ θ' C C' : ℝ}
    (hg : 0 < g) (hε : 0 < ε) (hεi : ε ≤ Ri) (hεj : ε ≤ Rj) (hjL : Rj ≤ L)
    (hθ : θ' ≤ θ) (hC : 0 ≤ C) (hCC : C ≤ C') :
    C * (g + (ε / Ri) ^ θ + (Rj / L) ^ θ) ≤
      C' * (g + (ε / Ri) ^ θ' + (Rj / L) ^ θ') := by
  have hi := hε.trans_le hεi
  have hj := hε.trans_le hεj
  have hL := hj.trans_le hjL
  have h₁ := Real.rpow_le_rpow_of_exponent_ge (div_pos hε hi)
    ((div_le_one hi).mpr hεi) hθ
  have h₂ := Real.rpow_le_rpow_of_exponent_ge (div_pos hj hL)
    ((div_le_one hL).mpr hjL) hθ
  have hs : 0 ≤ g + (ε / Ri) ^ θ + (Rj / L) ^ θ := by positivity
  exact (mul_le_mul_of_nonneg_right hCC hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h₁ g) h₂) (hC.trans hCC))

/-- The weak part of A with the disk cutoff already supplied (Section 6.7). -/
private theorem weakBoundsAtCutoff (h : WeakRadiusMeasurements.Stmt)
    (η : Mollifier) {a : ℝ} (ha : 1 < a) :
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
      ∀ {uStar v₀ θ' C' : ℝ}, uStar ≤ u₀ → WeakDomain η uStar v₀ →
        θ' ≤ θ → C₀ ≤ C' → WeakRadiiBounds η a uStar v₀ θ' C' := by
  obtain ⟨uw, θ, Cw, c₀, c₁, huw, hθ, hCw, hw⟩ := h η
  obtain ⟨us, Cs, hus, hCs, hs⟩ :=
    sumInverseCouplingStepErrorsAtRadii sumInverseCouplingStepErrors ha hθ hCw (c₀ := c₀) (c₁ := c₁)
  refine ⟨min uw us, θ, max Cw Cs, lt_min huw hus, hθ, hCw.trans (le_max_left _ _), ?_⟩
  intro uStar v₀ θ' C' hu₀ hd hθ' hC'
  have hCw' := (le_max_left Cw Cs).trans hC'
  have hwStrength := hu₀.trans (min_le_left uw us)
  intro Ω _ P _ v ε L hv hv' hε hεL
  obtain ⟨hExit, hdomain⟩ := hd v hv hv' ε hε
  refine ⟨hExit, ?_, ?_⟩
  · intro R hεR hR μ hμ ξ hξ
    obtain ⟨hl, hlt, _⟩ := periodAtRadius hε hεR (le_min_iff.mp hR).2
    obtain ⟨hW, _⟩ := hdomain R hεR (le_min_iff.mp hR).1
    have hw' : WeakCoupling η uw (ε / R) v :=
      {hW with coupling_le := hW.coupling_le.trans hwStrength}
    obtain ⟨hg, hN, hV, _⟩ := hw Ω P _ ξ hξ hl hlt (ε / R) v hw' μ hμ
    exact ⟨hg, hN.trans (mul_le_mul_of_nonneg_right hCw' hW.coupling_pos.le),
      hV.trans (mul_le_mul_of_nonneg_right hCw' (sq_nonneg _))⟩
  intro i j hij R hR μ hμ ξ hξ g
  let u := fun k => referenceCoupling η (ε / R k) v
  have hεR (k : ℕ) : ε ≤ R k := le_mul_of_one_le_right hε.le (one_le_pow₀ ha.le)
  have huj : u j ≤ us :=
    (hdomain _ (hεR j) (le_min_iff.mp hR).1).1.coupling_le.trans (hu₀.trans (min_le_right _ _))
  have hg (k : ℕ) (hk : k ∈ Finset.Icc i j) :
      0 < u k ∧ 0 < g k ∧ (u k)⁻¹ = (cutoffCoupling η v)⁻¹ -
        k * Real.log a / (2 * Real.pi) ∧
      |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
        Cw * (u k ^ 2 + (ε / R k) ^ θ + (R k / L) ^ θ) := by
    have hkR : R k ≤ min (exitRadius η v uStar ε) L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Finset.mem_Icc.mp hk).2) hε.le).trans hR
    obtain ⟨hl, hlt, hreal⟩ := periodAtRadius hε (hεR k) (le_min_iff.mp hkR).2
    obtain ⟨hW, hinv⟩ := hdomain _ (hεR k) (le_min_iff.mp hkR).1
    have hw' : WeakCoupling η uw (ε / R k) v :=
      {hW with coupling_le := hW.coupling_le.trans hwStrength}
    obtain ⟨hpos, _, _, herr⟩ := hw Ω P _ (ξ k) (hξ k hk) hl hlt _ v hw' (μ k) (hμ k hk)
    refine ⟨hW.coupling_pos, hpos, inverseReferenceAtGeometricRadius hε hinv, ?_⟩
    rw [hreal, periodRatioRpow (hε.trans_le (hεR k)) (hε.trans_le hεL)] at herr
    exact herr
  have hjL := (le_min_iff.mp hR).2
  have hsum := hs ε L (cutoffCoupling η v)⁻¹ hε hεL g u i j hij huj hjL hg
  exact hsum.trans (stepBoundMono (hg j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩)).2.1
    hε (hεR i) (hεR j) hjL hθ' hCs.le ((le_max_right Cw Cs).trans hC'))

/-- The directional bounds with a fixed normalization and disk cutoff (the proof of Theorem B). -/
private theorem directionalBoundsAtCutoff (h : WeakDirectionalMeasurements.Stmt)
    (η : Mollifier) (ψ : MatrixBump) {τ c C : ℝ} {s : ℝ → ℝ≥0∞ → ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hc : 0 < c) (hcC : c ≤ C)
    (hskew : HasUniformSkewNormalization η ψ τ c C s) {a : ℝ} (ha : 1 < a) :
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
      ∀ {uStar v₀ θ' C' : ℝ}, uStar ≤ u₀ → WeakDomain η uStar v₀ →
        θ' ≤ θ → C₀ ≤ C' → DirectionalRadiiBounds η ψ τ s a uStar v₀ θ' C' := by
  obtain ⟨um, θ, Cm, c₀, c₁, hum, hθ, hCm, hm⟩ := h η ψ τ c C s hτ hτ₁ hc hcC hskew
  obtain ⟨us, Cs, hus, hCs, hs⟩ :=
    sumInverseCouplingStepErrorsAtRadii sumInverseCouplingStepErrors ha hθ hCm (c₀ := c₀) (c₁ := c₁)
  refine ⟨min um us, θ, max Cm Cs, lt_min hum hus, hθ, hCm.trans (le_max_left _ _), ?_⟩
  intro uStar v₀ θ' C' hu₀ hd hθ' hC'
  have hCm' := (le_max_left Cm Cs).trans hC'
  have hmStrength := hu₀.trans (min_le_left um us)
  intro Ω _ P _ v ε L hv hv' hε hεL
  obtain ⟨_, hdomain⟩ := hd v hv hv' ε hε
  refine ⟨?_, ?_⟩
  · intro R hεR hR μ hμ ξ hξ
    obtain ⟨hl, hlt, _⟩ := periodAtRadius hε hεR (le_min_iff.mp hR).2
    obtain ⟨hW, _⟩ := hdomain R hεR (le_min_iff.mp hR).1
    have hWm : WeakCoupling η um (ε / R) v :=
      {hW with coupling_le := hW.coupling_le.trans hmStrength}
    obtain ⟨_, hN, hp⟩ := hm Ω P _ ξ hξ hl hlt _ v hWm μ hμ
    refine ⟨hN, fun N hN' => ?_⟩
    obtain ⟨hg, hQ, hNL, _⟩ := hp N hN'
    exact ⟨hg, hQ.trans (mul_le_mul_of_nonneg_right hCm' (sq_nonneg _)),
      hNL.trans (mul_le_mul_of_nonneg_right hCm' hW.coupling_pos.le)⟩
  intro i j hij R hR μ hμ ξ hξ N hN g
  let u := fun k => referenceCoupling η (ε / R k) v
  have hεR (k : ℕ) : ε ≤ R k := le_mul_of_one_le_right hε.le (one_le_pow₀ ha.le)
  have huj : u j ≤ us :=
    (hdomain _ (hεR j) (le_min_iff.mp hR).1).1.coupling_le.trans (hu₀.trans (min_le_right _ _))
  have hg (k : ℕ) (hk : k ∈ Finset.Icc i j) :
      0 < u k ∧ 0 < g k ∧ (u k)⁻¹ = (cutoffCoupling η v)⁻¹ -
        k * Real.log a / (2 * Real.pi) ∧
      |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
        Cm * (u k ^ 2 + (ε / R k) ^ θ + (R k / L) ^ θ) := by
    have hkR : R k ≤ min (exitRadius η v uStar ε) L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Finset.mem_Icc.mp hk).2) hε.le).trans hR
    obtain ⟨hl, hlt, hreal⟩ := periodAtRadius hε (hεR k) (le_min_iff.mp hkR).2
    obtain ⟨hW, hinv⟩ := hdomain _ (hεR k) (le_min_iff.mp hkR).1
    have hWm : WeakCoupling η um (ε / R k) v :=
      {hW with coupling_le := hW.coupling_le.trans hmStrength}
    have hrate := (hm Ω P _ (ξ k) (hξ k hk) hl hlt _ v hWm (μ k) (hμ k hk)).2.2
    obtain ⟨hpos, _, _, herr⟩ := hrate (N k) (hN k hk)
    refine ⟨hW.coupling_pos, hpos, inverseReferenceAtGeometricRadius hε hinv, ?_⟩
    rw [hreal, periodRatioRpow (hε.trans_le (hεR k)) (hε.trans_le hεL)] at herr
    exact herr
  have hjL := (le_min_iff.mp hR).2
  have hsum := hs ε L (cutoffCoupling η v)⁻¹ hε hεL g u i j hij huj hjL hg
  exact hsum.trans (stepBoundMono (hg j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩)).2.1
    hε (hεR i) (hεR j) hjL hθ' hCs.le ((le_max_right Cm Cs).trans hC'))

private theorem growthBoundsMono {η : Mollifier} {uStar v₀ v₁ δ cStar C C' : ℝ}
    (h : GrowthBounds η uStar v₀ δ cStar C) (hv : v₁ ≤ v₀) (hC : 0 < C) (hCC : C ≤ C') :
    GrowthBounds η uStar v₁ δ cStar C' := by
  intro Ω _ P _ ξ hξ v hvp hv' S T hS hST
  obtain ⟨hl, hu⟩ := h Ω P ξ hξ v hvp (hv'.trans hv) S T hS hST
  have hratio : 0 ≤ T / S := by
    exact div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (hS.trans hST))
      ((by norm_num : (0 : ℝ) ≤ 2).trans hS)
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC) (Real.rpow_nonneg hratio _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hratio _))⟩

private theorem strongBoundsMono {η : Mollifier} {uStar v₀ v₁ C C' K : ℝ}
    (h : StrongRadiiBounds η uStar v₀ C K) (hv : v₁ ≤ v₀) (hC : 0 < C) (hCC : C ≤ C') :
    StrongRadiiBounds η uStar v₁ C' K := by
  intro l hl Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl v ε L R hvp hv' hε hεL hR heq Re T A d μ hμ g err
  obtain ⟨hstrong, hweak⟩ :=
    h l hl Ω P ξ hξ Ωl Pl ξl hξl v ε L R hvp (hv'.trans hv) hε hεL hR heq μ hμ
  have hinterval := Set.Icc_subset_Icc (inv_anti₀ hC hCC) hCC
  refine ⟨?_, fun hεR hRL => (hweak hεR hRL).trans hCC⟩
  intro hRe hL
  obtain ⟨hN, hV, hQ, hg, he⟩ := hstrong hRe hL
  exact ⟨hinterval hN, hinterval hV, hinterval hQ, hinterval hg, he.trans hCC⟩

/-- Choose the strength cutoffs, growth exponents and period factor at fixed η,
as in Table 2 (Section 4.7). -/
private theorem commonConstants (h : StrongCouplingMeasurements.Stmt) (η : Mollifier) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ v₀ δ cStar K : ℝ → ℝ,
      ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
        0 < v₀ uStar ∧ 0 < δ uStar ∧ δ uStar ≤ cStar uStar ∧ cStar uStar < 1 / 2 ∧
        1 ≤ K uStar ∧ WeakDomain η uStar (v₀ uStar) ∧
        ∃ C : ℝ, 1 ≤ C ∧ GrowthBounds η uStar (v₀ uStar) (δ uStar) (cStar uStar) C ∧
          StrongRadiiBounds η uStar (v₀ uStar) C (K uStar) := by
  classical
  obtain ⟨ug, hug, hg⟩ := Proofs.theoremA_ii η
  obtain ⟨us, hus, hs⟩ := h η
  have growth : ∀ u : ℝ, ∃ v δ cStar C : ℝ, (0 < u → u ≤ ug →
      0 < v ∧ 0 < δ ∧ δ ≤ cStar ∧ cStar < 1 / 2 ∧ 1 ≤ C ∧ GrowthBounds η u v δ cStar C) := by
    intro u
    by_cases hu : 0 < u ∧ u ≤ ug
    · obtain ⟨v, hv, δ, cStar, hδ, hδc, hc, C, hC, hbound⟩ := hg u hu.1 hu.2
      exact ⟨v, δ, cStar, C, fun _ _ => ⟨hv, hδ, hδc, hc, hC, hbound⟩⟩
    · exact ⟨0, 0, 0, 0, fun hp hb => (hu ⟨hp, hb⟩).elim⟩
  have strong : ∀ u : ℝ, ∃ v C K : ℝ, (0 < u → u ≤ us →
      0 < v ∧ 1 ≤ C ∧ 1 ≤ K ∧ StrongRadiiBounds η u v C K) := by
    intro u
    by_cases hu : 0 < u ∧ u ≤ us
    · obtain ⟨v, hv, C, K, hC, hK, hbound⟩ := hs u hu.1 hu.2
      refine ⟨v, C, K, fun _ _ => ⟨hv, hC, hK, ?_⟩⟩
      intro l hl Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl v ε L R hvp hv' hε hεL hR heq Re T A d μ hμ g err
      obtain ⟨hs', hw'⟩ := hbound l hl Ω P ξ hξ Ωl Pl ξl hξl v ε L R hvp hv' hε hεL hR heq μ hμ
      exact ⟨hs', fun hεR hRL => (hw' hεR hRL).2⟩
    · exact ⟨0, 0, 0, fun hp hb => (hu ⟨hp, hb⟩).elim⟩
  have disk : ∀ u : ℝ, ∃ v : ℝ, (0 < u → 0 < v ∧ WeakDomain η u v) := by
    intro u
    by_cases hu : 0 < u
    · obtain ⟨v, hv, hd⟩ := weakRadiusDomainOfDisk diskProblem η u hu
      exact ⟨v, fun _ => ⟨hv, hd⟩⟩
    · exact ⟨0, fun hp => (hu hp).elim⟩
  choose vg δ cStar Cg hg using growth
  choose vs Cs K hs using strong
  choose vd hd using disk
  refine ⟨min ug us, lt_min hug hus, (fun u => min (vd u) (min (vg u) (vs u))), δ, cStar, K, ?_⟩
  intro u hu hu₀
  obtain ⟨hvg, hδ, hδc, hc, hCg, hg⟩ := hg u hu (hu₀.trans (min_le_left _ _))
  obtain ⟨hvs, hCs, hK, hs⟩ := hs u hu (hu₀.trans (min_le_right _ _))
  obtain ⟨hvd, hd⟩ := hd u hu
  refine ⟨lt_min hvd (lt_min hvg hvs), hδ, hδc, hc, hK, ?_,
    max (Cg u) (Cs u), hCg.trans (le_max_left _ _), ?_, ?_⟩
  · intro v hv hv₀
    exact hd v hv (hv₀.trans (min_le_left _ _))
  · exact growthBoundsMono hg ((min_le_right _ _).trans (min_le_left _ _))
      (zero_lt_one.trans_le hCg) (le_max_left _ _)
  · exact strongBoundsMono hs ((min_le_right _ _).trans (min_le_right _ _))
      (zero_lt_one.trans_le hCs) (le_max_right _ _)

/-- Theorem A with the dependency of constants given in Table 2. -/
public theorem theoremA_of (h1 : WeakRadiusMeasurements.Stmt) (h2 : StrongCouplingMeasurements.Stmt) : TheoremA.Stmt := by
  intro η
  obtain ⟨uc, huc, v₀, δ, cStar, K, hcommon⟩ := commonConstants h2 η
  refine ⟨v₀, δ, cStar, K, ?_⟩
  intro a ha
  obtain ⟨uw, θ, C₀, huw, hθ, hC₀, hweak⟩ := weakBoundsAtCutoff h1 η ha
  refine ⟨min uc uw, θ, C₀, lt_min huc huw, hθ, hC₀, ?_⟩
  intro uStar hu hu₀
  obtain ⟨hv, hδ, hδc, hc, hK, hd, C, hC, hg, hs⟩ :=
    hcommon uStar hu (hu₀.trans (min_le_left _ _))
  exact ⟨hv, hδ, hδc, hc, hK, C, hC,
    hweak (hu₀.trans (min_le_right _ _)) hd le_rfl le_rfl, hg, hs⟩

/-- Theorem B together with Theorem A, using the same constants on both weak windows. -/
public theorem theoremAB_of (h1 : WeakRadiusMeasurements.Stmt) (h2 : StrongCouplingMeasurements.Stmt)
    (h3 : WeakDirectionalMeasurements.Stmt) : TheoremAB.Stmt := by
  intro η
  obtain ⟨uc, huc, v₀, δ, cStar, K, hcommon⟩ := commonConstants h2 η
  refine ⟨v₀, δ, cStar, K, ?_⟩
  intro ψ
  obtain ⟨τ, c, C', s, hτ, hτ₁, hc, hcC, hskew, _⟩ := directionalSkewLeadingCoefficient η ψ
  have hnorm := hskew τ ⟨hτ, le_rfl⟩
  refine ⟨τ, c, C', (fun d l => s d l τ), hτ, hτ₁, hc, hcC, hnorm, ?_⟩
  intro a ha
  obtain ⟨uw, θw, Cw, huw, hθw, hCw, hweak⟩ := weakBoundsAtCutoff h1 η ha
  obtain ⟨ud, θd, Cd, hud, hθd, hCd, hdir⟩ :=
    directionalBoundsAtCutoff h3 η ψ hτ hτ₁ hc hcC hnorm ha
  let C₀ := max Cw Cd
  have hC₀ : 0 ≤ C₀ := hCw.trans (le_max_left _ _)
  have hsmall : 0 < 1 / (2 * (C₀ + 1)) := by positivity
  refine ⟨min (min uc (min uw ud)) (1 / (2 * (C₀ + 1))), min θw θd, C₀,
    lt_min (lt_min huc (lt_min huw hud)) hsmall, lt_min hθw hθd, hC₀, ?_⟩
  intro uStar hu hu₀
  have hu' := hu₀.trans (min_le_left _ _)
  have huwd := hu'.trans (min_le_right _ _)
  obtain ⟨hv, hδ, hδc, hcStar, hK, hd, C, hC, hg, hs⟩ :=
    hcommon uStar hu (hu'.trans (min_le_left _ _))
  exact ⟨hv, hδ, hδc, hcStar, hK, C, hC,
    hweak (huwd.trans (min_le_left _ _)) hd (min_le_left _ _) (le_max_left _ _), hg, hs,
    hdir (huwd.trans (min_le_right _ _)) hd (min_le_right _ _) (le_max_right _ _)⟩

end KPZ
