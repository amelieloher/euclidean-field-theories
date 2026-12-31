module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.XM1
public import YMFlow.M2.Proofs.CovExp.Alg
public import YMFlow.M2.Proofs.CovExp.Flow
public import YMFlow.M2.Proofs.CovExp.Quad

/-!
# x.covexp (05:10-31): the expansion of the covariances of local functions

Proposition p.local of the order `q + 2` for `F₀ = F - F(1)`, `F₀' = F' - F'(1)` and `F₀F₀'`, read on the links
of `X ∪ X'` (`exists_coeff`); the algebra of the expansions is `cov_expand` (CovExp/Alg), the leading
coefficient `lead_cov` (CovExp/Quad). The coefficients are unique since at a fixed level `β_m → ∞` with `β`
(`shared_unique`; the exit data come from c.exit, the flows from CovExp/Flow).
-/

public section

open MeasureTheory Filter Topology

namespace YMFlow.M2.Proofs.CovExp

variable {N : ℕ} {ε : ℝ}

/-- An expansion in `β⁻¹` written in powers of `x = β⁻¹`. -/
theorem sum_zpow (b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, f i * b ^ (-(i : ℤ)) = ∑ i ∈ Finset.range n, f i * (b⁻¹) ^ i :=
  Finset.sum_congr rfl fun i _ => by rw [zpow_neg, zpow_natCast, inv_pow]

theorem bound_iff (b z C : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    |z - ∑ i ∈ Finset.range (n + 1), f i * b ^ (-(i : ℤ))| ≤ C * b ^ (-((n : ℤ) + 1)) ↔
      |z - ∑ i ∈ Finset.range (n + 1), f i * (b⁻¹) ^ i| ≤ C * (b⁻¹) ^ (n + 1) := by
  rw [sum_zpow, YMFlow.Lib.Misc.zpow_neg_succ]

/-- The covariance does not change when constants are subtracted. -/
theorem covM_sub_const {K : Construction N ε} (Fl : Flow K) (m : ℕ) (hm : Fl.Def m)
    (F F' : Field ℤ (SU N) → ℝ) (c c' : ℝ) [IsProbabilityMeasure (Fl.law m hm)]
    (h1 : Integrable (torusObs (Fl.side m) F) (Fl.law m hm))
    (h2 : Integrable (torusObs (Fl.side m) F') (Fl.law m hm))
    (h3 : Integrable (fun U => torusObs (Fl.side m) F U * torusObs (Fl.side m) F' U) (Fl.law m hm)) :
    expM Fl m hm (fun U => (F U - c) * (F' U - c')) -
      expM Fl m hm (fun U => F U - c) * expM Fl m hm (fun U => F' U - c') = covM Fl m hm F F' := by
  set μ := Fl.law m hm
  set u := torusObs (Fl.side m) F
  set v := torusObs (Fl.side m) F'
  have e1 : ∫ U, (u U - c) * (v U - c') ∂μ = ∫ U, u U * v U ∂μ - c' * ∫ U, u U ∂μ - c * ∫ U, v U ∂μ + c * c' := by
    have e : (fun U => (u U - c) * (v U - c')) = fun U => u U * v U - c' * u U - c * v U + c * c' := by
      funext U; ring
    have k1 : Integrable (fun U => u U * v U - c' * u U) μ := h3.sub (h1.const_mul c')
    have k2 : Integrable (fun U => u U * v U - c' * u U - c * v U) μ := k1.sub (h2.const_mul c)
    rw [e, integral_add k2 (integrable_const _), integral_sub k1 (h2.const_mul c),
      integral_sub h3 (h1.const_mul c'), integral_const_mul, integral_const_mul]
    simp
  have e2 : ∫ U, (u U - c) ∂μ = ∫ U, u U ∂μ - c := by
    rw [integral_sub h1 (integrable_const _)]; simp
  have e3 : ∫ U, (v U - c') ∂μ = ∫ U, v U ∂μ - c' := by
    rw [integral_sub h2 (integrable_const _)]; simp
  show ∫ U, (u U - c) * (v U - c') ∂μ - (∫ U, (u U - c) ∂μ) * ∫ U, (v U - c') ∂μ =
    ∫ U, u U * v U ∂μ - (∫ U, u U ∂μ) * ∫ U, v U ∂μ
  rw [e1, e2, e3]
  ring

/-- `F - F(1)` is flat on every larger set of links (the remark 04:345 of p.local). -/
theorem flat_sub (hR : M2.LocalExp.Remark N) {F : Field ℤ (SU N) → ℝ} {X Y : Finset (Link ℤ)} (h : X ⊆ Y)
    (hd : DependsOn F (X : Set (Link ℤ))) (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hg : GaugeInv F) :
    (DependsOn (fun U => F U - F 1) (X : Set (Link ℤ)) ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun U => F U - F 1) X ∧ GaugeInv fun U => F U - F 1) ∧
    Flat (fun U => F U - F 1) Y := by
  have d0 : DependsOn (fun U => F U - F 1) (X : Set (Link ℤ)) := fun U V hUV => by
    simp only [hd U V hUV]
  have s0 : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun U => F U - F 1) X := fun U => (hs U).sub contDiffAt_const
  have g0 : GaugeInv fun U => F U - F 1 := fun g U => by simp only [hg g U]
  have dY : DependsOn (fun U => F U - F 1) (Y : Set (Link ℤ)) :=
    YMFlow.Lib.Misc.dependsOn_mono (Finset.coe_subset.2 h) d0
  have sY := YMFlow.Lib.Resolvent.isCk_restrict h d0 s0
  exact ⟨⟨d0, s0, g0⟩, ⟨dY, sY, sub_self _, (hR _ Y dY sY g0).1⟩⟩

/-- **The expansion** (05:12-31): shared coefficients exist for every order. -/
theorem exists_coeff {K : Construction N ε} (hL : M2.LocalExp.Stmt N ε K) (hKm : M2.KmAll.Stmt N ε K)
    {θ : ℝ} (hθ : K.IsTwoLoopNumber θ) (q : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ))
    (hd : DependsOn F (X : Set (Link ℤ))) (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hg : GaugeInv F)
    (hd' : DependsOn F' (X' : Set (Link ℤ))) (hs' : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X')
    (hg' : GaugeInv F') : ∃ vbar : ℕ → ℕ → ℝ, M2.SharedCovExp K θ F F' X X' q vbar := by
  obtain ⟨⟨-, hE⟩, hR, -⟩ := hL
  have hXY : X ⊆ X ∪ X' := Finset.subset_union_left
  have hXY' : X' ⊆ X ∪ X' := Finset.subset_union_right
  set Y := X ∪ X'
  obtain ⟨⟨d0, s0, g0⟩, fl⟩ := flat_sub hR hXY hd hs hg
  obtain ⟨⟨d0', s0', g0'⟩, fl'⟩ := flat_sub hR hXY' hd' hs' hg'
  set F₀ : Field ℤ (SU N) → ℝ := fun U => F U - F 1 with hF₀
  set F₀' : Field ℤ (SU N) → ℝ := fun U => F' U - F' 1 with hF₀'
  have dG : DependsOn (fun U => F₀ U * F₀' U) (Y : Set (Link ℤ)) := fun U V hUV => by
    simp only [fl.dep U V hUV, fl'.dep U V hUV]
  have sG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun U => F₀ U * F₀' U) Y := fun U =>
    (fl.smooth U).mul (fl'.smooth U)
  have gG : GaugeInv fun U => F₀ U * F₀' U := fun g U => by simp only [g0 g U, g0' g U]
  obtain ⟨f, lf, f0, f1, -, bf⟩ := hE θ hθ (q + 2) F₀ Y fl.dep fl.smooth g0
  obtain ⟨f', lf', f0', f1', -, bf'⟩ := hE θ hθ (q + 2) F₀' Y fl'.dep fl'.smooth g0'
  obtain ⟨g, lg, g0v, g1, g2, bg⟩ := hE θ hθ (q + 2) (fun U => F₀ U * F₀' U) Y dG sG gG
  have z : ∀ m, f m 0 = 0 := fun m => (f0 m).trans fl.zero
  have z' : ∀ m, f' m 0 = 0 := fun m => (f0' m).trans fl'.zero
  have zg : ∀ m, g m 0 = 0 := fun m => (g0v m).trans (by simp only [fl.zero, zero_mul])
  have zg1 : ∀ m, g m 1 = 0 := fun m => (g1 (by omega) m).trans (lead_two_mul _ _ fl fl')
  obtain ⟨B, -, hB⟩ := exists_bound (q + 2) f lf
  obtain ⟨B', -, hB'⟩ := exists_bound (q + 2) f' lf'
  refine ⟨fun m i => g m (i + 2) - conv (q + 2) (f m) (f' m) (i + 2),
    ⟨hKm.1, hd, hs, hg, hd', hs', hg'⟩, fun m => ?_, fun i hi => ?_, fun Cx hCx => ?_⟩
  · show g m 2 - conv (q + 2) (f m) (f' m) 2 = _
    rw [conv_two _ (by omega) _ _ (z m) (z' m), f1 (by omega) m, f1' (by omega) m,
      g2 (by omega) (fun i h1 h3 => derivForm_mul_vanish fl fl' i h1 h3) m,
      lead_cov hKm m hXY hXY' fl fl' d0 s0 d0' s0']
    exact quadCov_sub_const K m F F' (F 1) (F' 1) X X'
  · obtain ⟨l, hl⟩ := lg (i + 2) (by omega)
    obtain ⟨l', hl'⟩ := tendsto_conv (q + 2) f f' lf lf' (i + 2)
    exact ⟨l - l', hl.sub hl'⟩
  · obtain ⟨Cf, hCf⟩ := bf Cx hCx
    obtain ⟨Cf', hCf'⟩ := bf' Cx hCx
    obtain ⟨Cg, hCg⟩ := bg Cx hCx
    refine ⟨Cg + Cf * (((q + 2 : ℕ) + 1) * B' + Cf') + ((q + 2 : ℕ) + 1) * B * Cf' +
      ((q + 2 : ℕ) + 1) * (((q + 2 : ℕ) + 1) * (B * B')), ?_⟩
    intro βss δ j βbar hX β hβ M hM Fl hFl m hmM
    obtain ⟨hm, ⟨hP, i1⟩, b1⟩ := hCf βss δ j βbar hX β hβ M hM Fl hFl m hmM
    obtain ⟨_hm2, ⟨-, i2⟩, b2⟩ := hCf' βss δ j βbar hX β hβ M hM Fl hFl m hmM
    obtain ⟨_hm3, ⟨-, i3⟩, b3⟩ := hCg βss δ j βbar hX β hβ M hM Fl hFl m hmM
    have j1 : Integrable (torusObs (Fl.side m) F) (Fl.law m hm) :=
      (i1.add (integrable_const (F 1))).congr (Eventually.of_forall fun U => sub_add_cancel _ _)
    have j2 : Integrable (torusObs (Fl.side m) F') (Fl.law m hm) :=
      (i2.add (integrable_const (F' 1))).congr (Eventually.of_forall fun U => sub_add_cancel _ _)
    have j3 : Integrable (fun U => torusObs (Fl.side m) F U * torusObs (Fl.side m) F' U) (Fl.law m hm) := by
      refine (((i3.add (j1.const_mul (F' 1))).add (j2.const_mul (F 1))).sub
        (integrable_const (F 1 * F' 1))).congr (Eventually.of_forall fun U => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, torusObs, hF₀, hF₀']
      ring
    refine ⟨hm, ⟨hP, j1, j2, j3⟩, ?_⟩
    have h3 : 3 ≤ Fl.βs m := YMFlow.Lib.Misc.three_le_beta hm
    have hx0 : 0 < (Fl.βs m)⁻¹ := by positivity
    have hx1 : (Fl.βs m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have key := cov_expand q (f m) (f' m) (g m) hx0 hx1 (hB m) (hB' m) (z m) (z' m) (zg m) (zg1 m)
      ((bound_iff _ _ _ _ _).1 b1) ((bound_iff _ _ _ _ _).1 b2) ((bound_iff _ _ _ _ _).1 b3)
    rw [inv_inv, covM_sub_const Fl m hm F F' (F 1) (F' 1) j1 j2 j3] at key
    exact (bound_iff _ _ _ _ fun i => g m (i + 2) - conv (q + 2) (f m) (f' m) (i + 2)).2 key

/-- **The coefficients are unique**: at a fixed level `β_m → ∞` with `β`. -/
theorem shared_unique {K : Construction N ε} (hExit : M2.Exit.Stmt N ε K) {θ : ℝ}
    (hθ : K.IsTwoLoopNumber θ) (q q' : ℕ) (F F' : Field ℤ (SU N) → ℝ) (X X' : Finset (Link ℤ))
    (v v' : ℕ → ℕ → ℝ) (h : M2.SharedCovExp K θ F F' X X' q v) (h' : M2.SharedCovExp K θ F F' X X' q' v')
    (m : ℕ) : ∀ i, i ≤ min q q' → v m i = v' m i := by
  obtain ⟨Cx, hCx, hex⟩ := hExit θ hθ
  obtain ⟨δ, j, βbar, hat⟩ := hex 0
  obtain ⟨C, hC⟩ := h.2.2.2 Cx hCx
  obtain ⟨C', hC'⟩ := h'.2.2.2 Cx hCx
  refine coeff_unique_of_small q q' (v m) (v' m) C C' fun r hr => ?_
  obtain ⟨β, hβ, M, hM, hmM, Fl, hFl, hlarge⟩ := exists_large_beta hat.1 m (r⁻¹)
  obtain ⟨hm, -, b1⟩ := hC 0 δ j βbar hat β hβ M hM Fl hFl m hmM
  obtain ⟨_hm2, -, b2⟩ := hC' 0 δ j βbar hat β hβ M hM Fl hFl m hmM
  have hR := hlarge hm
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  exact ⟨(Fl.βs m)⁻¹, Fl.βs m ^ 2 * covM Fl m hm F F', inv_pos.2 (hr'.trans_le hR),
    inv_le_of_inv_le₀ hr hR, (bound_iff _ _ _ _ _).1 b1, (bound_iff _ _ _ _ _).1 b2⟩

/-- **x.covexp** (05:10-31). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.LocalExp.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Exit.Stmt N ε K) → _root_.YMFlow.M2.CovExp.Stmt N ε K := by
  intro N ε K hL hKm hExit θ hθ
  exact ⟨hKm.1, fun q F F' X X' hd hs hg hd' hs' hg' =>
      exists_coeff hL hKm hθ q F F' X X' hd hs hg hd' hs' hg',
    fun q q' F F' X X' v v' h h' m => shared_unique hExit hθ q q' F F' X X' v v' h h' m⟩

end YMFlow.M2.Proofs.CovExp
