module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Proofs.Gap.GoodRing.BadSide
public import SigmaModel.Proofs.Gap.GoodRing.Disintegrate

/-!
# GapGoodRing

Good ring mass is dominated by the unconditional ring law, P2:L5989–5999. The exponent
constant is `2 * D + 17`, where `D` is the constant of the factorization premise.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap GapBadSide GapGoodRing

namespace GapGoodRing

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

/-- The second bad-side test reads only the coordinates in `Y`. -/
def lowerFails (v : VertexLaw X) (Y U : v.Sites) (z : v.Array) : Prop :=
  1 / 32 < v.law {z' | v.sideRatio Y U (probPatch Y z z') < 1 / 2}

/-- The two-sided factorization bound in terms of side ratios. -/
theorem conditionalDensity_bounds (h : v.increments C c) {A U : v.Sites}
    {Y U₀ : Fin 8 → v.Sites} {V : v.Sites} {K : ℝ} (z : v.Array)
    (hfac : |Real.log (v.conditionalDensity A U z /
      (v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ K) :
    v.conditionalDensity A U z ≤ Real.exp K *
        ((v.density V z * ∏ i, v.density (Y i) z) * ∏ i, v.sideRatio (Y i) (U₀ i) z) ∧
      Real.exp (-K) *
        ((v.density V z * ∏ i, v.density (Y i) z) * ∏ i, v.sideRatio (Y i) (U₀ i) z) ≤
        v.conditionalDensity A U z := by
  have hd : ∀ S : v.Sites, 0 < v.density S z := fun S =>
    div_pos (mass_pos h _ z) (mass_pos h _ z)
  have hc : ∀ S T : v.Sites, 0 < v.conditionalDensity S T z := fun S T =>
    div_pos (mass_pos h _ z) (mass_pos h _ z)
  have hprod : (v.density V z * ∏ i, v.density (Y i) z) * ∏ i, v.sideRatio (Y i) (U₀ i) z =
      v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact mul_div_cancel₀ _ (hd (Y i)).ne'
  rw [hprod]
  set Q := v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z
  have hQ : 0 < Q := mul_pos (hd V) (Finset.prod_pos fun i _ => hc _ _)
  have hr : 0 < v.conditionalDensity A U z / Q := div_pos (hc A U) hQ
  obtain ⟨h1, h2⟩ := abs_le.1 hfac
  constructor
  · have := (Real.log_le_iff_le_exp hr).1 h2
    rwa [div_le_iff₀ hQ] at this
  · have := (Real.le_log_iff_exp_le hr).1 h1
    rwa [le_div_iff₀ hQ] at this

/-- The numerical factor lost by the eight sides is at most `exp 17`. -/
theorem sides_constant_le (K : ℝ) {M Q : ℝ} (hQ : 0 ≤ Q)
    (hlow : Real.exp (-K) * (Q * (1 / 2) ^ 8) * (3 / 4) ≤ M) :
    Real.exp K * (Q * 2 ^ 8) ≤ Real.exp (2 * K + 17) * M := by
  have h17 : (2 : ℝ) ^ 17 ≤ Real.exp 17 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : Real.exp 17 = Real.exp 1 ^ 17 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    exact pow_le_pow_left₀ (by norm_num) h2 17
  have h1 : Real.exp (2 * K + 17) * (Real.exp (-K) * (Q * (1 / 2) ^ 8) * (3 / 4)) =
      Real.exp K * Q * (Real.exp 17 * ((1 / 2) ^ 8 * (3 / 4))) := by
    have : Real.exp (2 * K + 17) * Real.exp (-K) = Real.exp K * Real.exp 17 := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination (Q * (1 / 2) ^ 8 * (3 / 4)) * this
  calc Real.exp K * (Q * 2 ^ 8) = Real.exp K * Q * 2 ^ 8 := by ring
    _ ≤ Real.exp K * Q * (Real.exp 17 * ((1 / 2) ^ 8 * (3 / 4))) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hQ)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h17 (by norm_num))
        norm_num
    _ = _ := h1.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

/-- Pointwise domination: if the second tests pass at `y` and no upper test fails at the
point `patch A y w`, then its conditional density is at most a multiple of the density. -/
theorem condE_le_density (h : v.increments C c) {A U : v.Sites}
    {Y U₀ : Fin 8 → v.Sites} {V : v.Sites} {K : ℝ} (hAU : Disjoint A U)
    (hVA : V ⊆ A) (hYA : ∀ i, Y i ⊆ A) (hU₀ : ∀ i, U₀ i ⊆ U)
    (hfac : ∀ z : v.Array, |Real.log (v.conditionalDensity A U z /
      (v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ K)
    (y w : v.Array) (hlow : ∀ i, ¬lowerFails v (Y i) (U₀ i) y)
    (hup : ∀ i, v.sideRatio (Y i) (U₀ i) (probPatch A y w) ≤ 2) :
    condE v A U (probPatch A y w) ≤
      ENNReal.ofReal (Real.exp (2 * K + 17)) * (lmass v A y / lmass v ∅ y) := by
  have := isProbabilityMeasure_law h
  set Q : ℝ := v.density V y * ∏ i, v.density (Y i) y with hQdef
  have hQ : 0 ≤ Q := by
    have hd : ∀ S : v.Sites, 0 ≤ v.density S y := fun S =>
      (div_pos (mass_pos h _ y) (mass_pos h _ y)).le
    exact mul_nonneg (hd V) (Finset.prod_nonneg fun i _ => hd _)
  have hQpatch : ∀ w' : v.Array,
      (v.density V (probPatch A y w') * ∏ i, v.density (Y i) (probPatch A y w')) = Q := by
    intro w'
    have hd : ∀ S : v.Sites, S ⊆ A → v.density S (probPatch A y w') = v.density S y := by
      intro S hS
      unfold VertexLaw.density
      rw [mass_congr v (S := S) (q' := y) fun x hx => by simp [probPatch, hS hx],
        mass_congr v (S := ∅) (q := probPatch A y w') (q' := y) (by simp)]
    rw [hQdef, hd V hVA]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => hd _ (hYA i))
  -- the set on which some side ratio at `y` is below one half is small
  set B : Fin 8 → Set v.Array :=
    fun i => {w' | v.sideRatio (Y i) (U₀ i) (probPatch (Y i) y w') < 1 / 2} with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_lt ((measurable_sideRatio v _ _).comp
      (Prescribed.measurable_patch_right _ y)) measurable_const
  have hBsum : v.law (⋃ i, B i) ≤ 1 / 4 := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (not_lt.1 (hlow i) : v.law (B i) ≤ 1 / 32)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      ENNReal.div_le_iff (by norm_num) (by norm_num), one_div, mul_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  have hBc : ENNReal.ofReal (3 / 4) ≤ v.law (⋃ i, B i)ᶜ := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hBm)]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hBsum 1)
    have h1 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  set m : ℝ := Real.exp (-K) * (Q * (1 / 2) ^ 8) with hm
  have hm0 : 0 ≤ m := mul_nonneg (Real.exp_pos _).le (mul_nonneg hQ (by positivity))
  have hlower : ∀ w' ∈ (⋃ i, B i)ᶜ, ENNReal.ofReal m ≤ condE v A U (probPatch A y w') := by
    intro w' hw'
    rw [← ofReal_conditionalDensity h]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_
      (conditionalDensity_bounds h _ (hfac (probPatch A y w'))).2)
    rw [hQpatch]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ) (Real.exp_pos _).le
    have hh : ∀ i, (1 / 2 : ℝ) ≤ v.sideRatio (Y i) (U₀ i) (probPatch A y w') := by
      intro i
      have hi : ¬v.sideRatio (Y i) (U₀ i) (probPatch (Y i) y w') < 1 / 2 := fun hlt =>
        hw' (Set.mem_iUnion.2 ⟨i, hlt⟩)
      rw [sideRatio_congr v (q' := probPatch (Y i) y w') fun x hx => ?_]
      · exact not_lt.1 hi
      · by_cases hxY : x ∈ Y i
        · simp [probPatch, hxY, hYA i hxY]
        · have hxU := hU₀ i ((Finset.mem_union.1 hx).resolve_left hxY)
          simp [probPatch, hxY, Finset.disjoint_right.1 hAU hxU]
    calc ((1 : ℝ) / 2) ^ 8 = ∏ _i : Fin 8, (1 : ℝ) / 2 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => hh i
  have hdens : ENNReal.ofReal (m * (3 / 4)) ≤ lmass v A y / lmass v ∅ y := by
    rw [density_eq_lintegral_condE h hAU y, ENNReal.ofReal_mul hm0]
    calc ENNReal.ofReal m * ENNReal.ofReal (3 / 4)
        ≤ ENNReal.ofReal m * v.law (⋃ i, B i)ᶜ := mul_le_mul_right hBc _
      _ = ∫⁻ _ in (⋃ i, B i)ᶜ, ENNReal.ofReal m ∂v.law := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w' in (⋃ i, B i)ᶜ, condE v A U (probPatch A y w') ∂v.law :=
          setLIntegral_mono ((measurable_condE v A U).comp
            (Prescribed.measurable_patch_right A y)) hlower
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hupper : v.conditionalDensity A U (probPatch A y w) ≤ Real.exp K * (Q * 2 ^ 8) := by
    refine (conditionalDensity_bounds h _ (hfac (probPatch A y w))).1.trans ?_
    rw [hQpatch]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ) (Real.exp_pos _).le
    calc _ ≤ ∏ _i : Fin 8, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => (sideRatio_pos h _ _ _).le) fun i _ => hup i
      _ = 2 ^ 8 := by simp
  have hfin : lmass v A y / lmass v ∅ y ≠ ∞ :=
    ENNReal.div_ne_top (lmass_regular h A y).2 (lmass_regular h ∅ y).1
  have hreal : m * (3 / 4) ≤ (lmass v A y / lmass v ∅ y).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 hdens
  rw [← ofReal_conditionalDensity h, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hupper.trans (sides_constant_le K hQ hreal))

end GapGoodRing

theorem GapGoodRing.proof : GapGoodRing.Stmt := by
  intro C c D hC hc hD
  refine ⟨2 * D + 17, by linarith, ?_⟩
  intro X _ v h k hk Y U₀ V U Yall hdisj hU₀ hfac P hPU q Good
  have hVA : V ⊆ Yall := Finset.subset_union_left
  have hYA : ∀ i, Y i ⊆ Yall := fun i =>
    (Finset.subset_biUnion_of_mem Y (Finset.mem_univ i)).trans Finset.subset_union_right
  have hbad : ∀ i, MeasurableSet {z | v.badSide (Y i) (U₀ i) z} := fun i =>
    (GapBadSide.proof X v C c hC hc h (Y i) (U₀ i)
      ((hdisj.mono_left (hYA i)).mono_right (hU₀ i))).1
  have hGood : MeasurableSet Good := by
    have : Good = ⋂ i, {z | v.badSide (Y i) (U₀ i) z}ᶜ := by
      ext z
      simp [Good]
    rw [this]
    exact MeasurableSet.iInter fun i => (hbad i).compl
  refine ⟨hGood, Measure.le_iff.2 fun E hE => ?_⟩
  let r : v.Array → (Yall → X) := fun z x => z x
  have hr : Measurable r := measurable_pi_iff.2 fun x => measurable_pi_apply _
  change ((v.given P q).restrict Good).map r E ≤
    ENNReal.ofReal (Real.exp ((2 * D + 17) * k)) * (v.law.map r) E
  rw [Measure.map_apply hr hE, Measure.map_apply hr hE, Measure.restrict_apply (hr hE)]
  have := isProbabilityMeasure_given h P q
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  set T := r ⁻¹' E with hT
  set F : v.Array → ℝ≥0∞ := (T ∩ Good).indicator 1 with hF
  have hFm : Measurable F := measurable_const.indicator ((hr hE).inter hGood)
  have hTcongr : ∀ a b : v.Array, (∀ x ∈ Yall, a x = b x) → (a ∈ T ↔ b ∈ T) := by
    intro a b hab
    have : r a = r b := funext fun x => hab x x.2
    simp [hT, this]
  have hGoodcongr : ∀ a b : v.Array, (∀ x ∈ Yall ∪ U, a x = b x) → (a ∈ Good ↔ b ∈ Good) := by
    intro a b hab
    refine forall_congr' fun i => not_congr ?_
    have hY : ∀ x ∈ Y i, a x = b x := fun x hx =>
      hab x (Finset.mem_union_left _ (hYA i hx))
    have h1 : v.sideRatio (Y i) (U₀ i) a = v.sideRatio (Y i) (U₀ i) b :=
      sideRatio_congr v fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hY x hx
        · exact hab x (Finset.mem_union_right _ (hU₀ i hx))
    unfold VertexLaw.badSide
    rw [h1, Prescribed.patch_eq_of_agree (Y i) hY]
  have hFdep : ∀ a b : v.Array, (∀ x ∈ Yall ∪ U, a x = b x) → F a = F b := by
    intro a b hab
    have hiff : a ∈ T ∩ Good ↔ b ∈ T ∩ Good :=
      and_congr (hTcongr a b fun x hx => hab x (Finset.mem_union_left _ hx))
        (hGoodcongr a b hab)
    by_cases ha : a ∈ T ∩ Good
    · simp [hF, ha, hiff.1 ha]
    · simp [hF, ha, mt hiff.2 ha]
  set ρ : v.Array → ℝ≥0∞ := fun y => lmass v Yall y / lmass v ∅ y with hρ
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((2 * D + 17) * k))
  have hconst : ENNReal.ofReal (Real.exp (2 * (D * k) + 17)) ≤ M := by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hpoint : ∀ y w : v.Array, F (probPatch Yall y w) * condE v Yall U (probPatch Yall y w) ≤
      M * T.indicator ρ y := by
    intro y w
    by_cases hz : probPatch Yall y w ∈ T ∩ Good
    swap
    · simp [hF, hz]
    have hag : ∀ x ∈ Yall, probPatch Yall y w x = y x := fun x hx => by
      simp [probPatch, hx]
    have hyT : y ∈ T := (hTcongr _ _ hag).1 hz.1
    have hlow : ∀ i, ¬lowerFails v (Y i) (U₀ i) y := by
      intro i hi
      refine hz.2 i (Or.inr ?_)
      rwa [Prescribed.patch_eq_of_agree (Y i) fun x hx => hag x (hYA i hx)]
    have hup : ∀ i, v.sideRatio (Y i) (U₀ i) (probPatch Yall y w) ≤ 2 := fun i =>
      not_lt.1 fun hi => hz.2 i (Or.inl hi)
    rw [hF, Set.indicator_of_mem hz, Set.indicator_of_mem hyT, Pi.one_apply, one_mul]
    exact (condE_le_density h hdisj hVA hYA hU₀ hfac y w hlow hup).trans
      (mul_le_mul_left hconst _)
  have hρm : Measurable ρ := (measurable_lmass v _).div (measurable_lmass v _)
  have hρT : ∫⁻ y, T.indicator ρ y ∂prodBase v = v.law T := by
    have hg : Measurable (T.indicator (1 : v.Array → ℝ≥0∞)) :=
      measurable_const.indicator (hr hE)
    rw [← lintegral_indicator_one (hr hE), ← hT,
      GapBadSide.lintegral_law v (S := Yall) q₀ hg fun a b hab => by
        by_cases ha : a ∈ T
        · simp [ha, (hTcongr a b hab).1 ha]
        · simp [ha, mt (hTcongr a b hab).2 ha],
      ← lintegral_const_mul _ (show Measurable fun z => lmass v Yall z * T.indicator 1 z from
        (measurable_lmass v _).mul hg)]
    refine lintegral_congr fun y => ?_
    have h0 : lmass v ∅ y = lmass v ∅ q₀ := lmass_congr v (by simp)
    by_cases hy : y ∈ T
    · simp only [Set.indicator_of_mem hy, hρ, Pi.one_apply, mul_one, h0]
      rw [div_eq_mul_inv, mul_comm]
    · simp [hy]
  calc v.given P q (T ∩ Good)
      = ∫⁻ z, F z ∂v.given P q := (lintegral_indicator_one ((hr hE).inter hGood)).symm
    _ = ∫⁻ w, ∫⁻ y, F (probPatch Yall y w) * condE v Yall U (probPatch Yall y w)
          ∂prodBase v ∂v.given P q := lintegral_given_eq_condE h hdisj hPU q hFm hFdep
    _ ≤ ∫⁻ _, ∫⁻ y, M * T.indicator ρ y ∂prodBase v ∂v.given P q :=
        lintegral_mono fun w => lintegral_mono fun y => hpoint y w
    _ = M * v.law T := by
        rw [lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (hρm.indicator (hr hE)), hρT]

end SigmaModel
