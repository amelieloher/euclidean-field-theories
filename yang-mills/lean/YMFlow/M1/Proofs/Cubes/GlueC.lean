module

public import YMFlow.M1.Proofs.Cubes.GlueB
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent09

/-!
# Cubes: `𝒵 ≥ e^{-err} (∫_𝒞 e^{-S_{Y₀}})^{|𝒴|} Haar{|v| ≤ ρ}^{#external}`

The good set is the intersection of the events `U^{Θ_k} ∈ 𝒞` (functions of the links internal to the
cube `k`) and `|U_e ref_e⁻¹| ≤ ρ` for the external links; these are independent, `Θ_k` preserves the
Haar measure, and on the good set `e^{-H(U)+H(1)} ≥ e^{-err} ∏_k e^{-S_{Y₀}(U^{Θ_k})}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem integrable_Zfull (F : Flow K) (m : ℕ) (hm : F.Def m) :
    Integrable (fun U => Real.exp (-F.energyAt m hm U + F.energyAt m hm 1))
      (haarField (N := N) (F.side m)) := by
  have hg : Continuous fun U : Field (Torus (F.side m)) (SU N) =>
      Real.exp (-F.energyAt m hm U + F.energyAt m hm 1) :=
    Real.continuous_exp.comp ((F.adm m hm).continuous.neg.add continuous_const)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x trivial)

theorem ofReal_Zfull (F : Flow K) (m : ℕ) (hm : F.Def m) :
    ENNReal.ofReal (F.Zfull m hm) = ∫⁻ U, ENNReal.ofReal
      (Real.exp (-F.energyAt m hm U + F.energyAt m hm 1)) ∂haarField (N := N) (F.side m) := by
  unfold Flow.Zfull
  exact ofReal_integral_eq_lintegral_ofReal (integrable_Zfull F m hm)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem gfun_pull_restrict (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ} (hR : 0 < R)
    (V0 : Field (Torus (F.side m)) (SU N)) (ρ : ℝ) (k : CubeIdx ((F.side m : ℕ+) : ℕ) R)
    (U : Field (Torus (F.side m)) (SU N)) :
    gfun F m hm R V0 ρ ((cubeSym R k).pull (Lib.Resolvent.restrictK R k U)) =
      gfun F m hm R V0 ρ ((cubeSym R k).pull U) := by
  rw [← Lib.Resolvent.restrictY0_pull hR k U, gfun_restrict]

open Classical in
/-- The lower bound of `𝒵`. -/
theorem glue_lower (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (hinvH : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hS : Continuous (F.S m hm)) {R : ℕ}
    (hR : 2 ≤ R) (hRL : R ^ 2 ≤ ((F.side m : ℕ+) : ℕ)) (V0 : Field (Torus (F.side m)) (SU N))
    (hV0 : V0 ∈ F.G0 m hm R) {ρ : ℝ} (hρ : 4 * ρ ≤ F.tau m hm / 2) {err : ℝ}
    (hadd : ∀ U, |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U)| ≤ err) :
    ENNReal.ofReal (Real.exp (-err)) *
      (∫⁻ V, gfun F m hm R V0 ρ V ∂haarField (F.side m)) ^
        Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) *
      haarSU N {v | absSU v ≤ ρ} ^ (Finset.univ.filter fun e : Link (Torus (F.side m)) =>
        ¬ ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, InternalK R k e).card ≤
      ENNReal.ofReal (F.Zfull m hm) := by
  have hR0 : 0 < R := by omega
  set ref := pullP (foldPt R) V0 with href
  set ext : Link (Torus (F.side m)) → Prop := fun e =>
    ¬ ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, InternalK R k e with hext
  set T : CubeIdx ((F.side m : ℕ+) : ℕ) R ⊕ Link (Torus (F.side m)) → Set (Link (Torus (F.side m))) :=
    Sum.elim (fun k => {e | InternalK R k e}) (fun e => {e' | e' = e ∧ ext e}) with hT
  set B : Link (Torus (F.side m)) → SU N → ℝ≥0∞ := fun e =>
    Set.indicator {v : SU N | absSU (v * (ref e)⁻¹) ≤ ρ} (fun _ => (1 : ℝ≥0∞)) with hB
  set f : CubeIdx ((F.side m : ℕ+) : ℕ) R ⊕ Link (Torus (F.side m)) →
      Field (Torus (F.side m)) (SU N) → ℝ≥0∞ :=
    Sum.elim (fun k U => gfun F m hm R V0 ρ ((cubeSym R k).pull (Lib.Resolvent.restrictK R k U)))
      (fun e U => if ext e then B e (U e) else 1) with hf
  -- disjointness of the blocks
  have hTd : ∀ a b, a ≠ b → Disjoint (T a) (T b) := by
    intro a b hab
    rw [Set.disjoint_left]
    rcases a with k | e <;> rcases b with k' | e'
    · intro l h1 h2
      exact hab (congrArg Sum.inl (Lib.Misc.cube_unique h1.1 h2.1))
    · intro l h1 h2
      exact h2.2 ⟨k, h2.1 ▸ h1⟩
    · intro l h1 h2
      exact h1.2 ⟨k', h1.1 ▸ h2⟩
    · intro l h1 h2
      exact hab (congrArg Sum.inr (h1.1.symm.trans h2.1))
  -- measurability
  have hBm : ∀ e, Measurable (B e) := fun e =>
    measurable_const.indicator (measurableSet_le (measurable_dist (ref e)) measurable_const)
  have hfm : ∀ a, Measurable[Lib.Misc.sigLinks (T a)] (f a) := by
    intro a
    rcases a with k | e
    · have h1 := Lib.Misc.measurable_restrictSet (N := N) (T (Sum.inl k))
      have h2 := (measurable_gfun hS R V0 ρ).comp (Lib.Misc.measurable_pull (cubeSym R k))
      have e1 : f (Sum.inl k) = (fun V => gfun F m hm R V0 ρ ((cubeSym R k).pull V)) ∘
          (fun U : Field (Torus (F.side m)) (SU N) =>
            fun e => if e ∈ T (Sum.inl k) then U e else 1) := by
        funext U
        simp only [hf, Sum.elim_inl, Function.comp, hT, Set.mem_setOf_eq]
        rfl
      rw [e1]
      exact h2.comp h1
    · by_cases he : ext e
      · have hmem : e ∈ T (Sum.inr e) := ⟨rfl, he⟩
        have e1 : f (Sum.inr e) = fun U => B e (U e) := by
          funext U; simp only [hf, Sum.elim_inr, if_pos he]
        rw [e1]
        exact (hBm e).comp (Lib.Misc.measurable_coord_sig hmem)
      · have e1 : f (Sum.inr e) = fun _ => 1 := by
          funext U; simp only [hf, Sum.elim_inr, if_neg he]
        rw [e1]
        exact measurable_const
  -- the integrals of the factors
  have hfk : ∀ k U, f (Sum.inl k) U = gfun F m hm R V0 ρ ((cubeSym R k).pull U) := fun k U => by
    simp only [hf, Sum.elim_inl]
    exact gfun_pull_restrict F m hm hR0 V0 ρ k U
  have hik : ∀ k, ∫⁻ U, f (Sum.inl k) U ∂haarField (F.side m) =
      ∫⁻ V, gfun F m hm R V0 ρ V ∂haarField (F.side m) := fun k => by
    simp only [hfk]
    exact Lib.Resolvent.lintegral_pull hinvH (Lib.Resolvent.cubeSym_perm R k) (measurable_gfun hS R V0 ρ)
  have hie : ∀ e, ∫⁻ U, f (Sum.inr e) U ∂haarField (F.side m) =
      if ext e then haarSU N {v | absSU v ≤ ρ} else 1 := fun e => by
    by_cases he : ext e
    · simp only [hf, Sum.elim_inr, if_pos he, hB]
      exact lintegral_ball hright e (ref e) ρ
    · simp only [hf, Sum.elim_inr, if_neg he]
      rw [lintegral_const, measure_univ, mul_one]
  -- the pointwise bound
  have hpt : ∀ U, ENNReal.ofReal (Real.exp (-err)) * ∏ a, f a U ≤
      ENNReal.ofReal (Real.exp (-F.energyAt m hm U + F.energyAt m hm 1)) := by
    intro U
    rw [Fintype.prod_sum_type]
    by_cases hgood : (∀ k, (cubeSym R k).pull U ∈ faceCls F m hm R V0 ρ) ∧
        ∀ e, ext e → absSU (U e * (ref e)⁻¹) ≤ ρ
    · obtain ⟨hk, he⟩ := hgood
      have h1 : ∀ e, f (Sum.inr e) U = 1 := fun e => by
        by_cases hx : ext e
        · simp only [hf, Sum.elim_inr, if_pos hx, hB]
          exact Set.indicator_of_mem (s := {v : SU N | absSU (v * (ref e)⁻¹) ≤ ρ})
            (show U e ∈ {v : SU N | absSU (v * (ref e)⁻¹) ≤ ρ} from he e hx) _
        · simp only [hf, Sum.elim_inr, if_neg hx]
      have h2 : ∀ k, f (Sum.inl k) U =
          ENNReal.ofReal (Real.exp (-F.SY0 m hm R ((cubeSym R k).pull U))) := fun k => by
        rw [hfk]
        unfold gfun
        exact Set.indicator_of_mem (hk k) _
      simp only [h1, h2, Finset.prod_const_one, mul_one]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hsmall := plaq_small hN hprod hconj hinv F m hm hR hRL V0 hV0 hρ U hk he
      have h3 := energy_eq_S hN F m hm U hsmall
      have h4 := (abs_le.1 (hadd U)).2
      rw [Finset.sum_neg_distrib]
      linarith
    · have hzero : (∏ k, f (Sum.inl k) U) * (∏ e, f (Sum.inr e) U) = 0 := by
        rw [not_and_or] at hgood
        rcases hgood with h | h
        · push Not at h
          obtain ⟨k, hk⟩ := h
          refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ k) ?_) _
          rw [hfk]
          unfold gfun
          exact Set.indicator_of_notMem hk _
        · push Not at h
          obtain ⟨e, hx, he⟩ := h
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
          simp only [hf, Sum.elim_inr, if_pos hx, hB]
          exact Set.indicator_of_notMem (s := {v : SU N | absSU (v * (ref e)⁻¹) ≤ ρ})
            (show U e ∉ {v : SU N | absSU (v * (ref e)⁻¹) ≤ ρ} from fun h' => (not_le.2 he) h') _
      rw [hzero, mul_zero]
      exact bot_le
  -- assemble
  rw [ofReal_Zfull]
  calc ENNReal.ofReal (Real.exp (-err)) *
        (∫⁻ V, gfun F m hm R V0 ρ V ∂haarField (F.side m)) ^
          Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) *
        haarSU N {v | absSU v ≤ ρ} ^ (Finset.univ.filter fun e => ext e).card
      = ENNReal.ofReal (Real.exp (-err)) * ∏ a, ∫⁻ U, f a U ∂haarField (F.side m) := by
        rw [Fintype.prod_sum_type]
        simp only [hik, hie]
        rw [Finset.prod_const, Finset.card_univ, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one, mul_assoc]
    _ = ENNReal.ofReal (Real.exp (-err)) * ∫⁻ U, ∏ a, f a U ∂haarField (F.side m) := by
        rw [Lib.Misc.lintegral_prod_blocks T hTd f hfm]
    _ = ∫⁻ U, ENNReal.ofReal (Real.exp (-err)) * ∏ a, f a U ∂haarField (F.side m) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := lintegral_mono hpt

end YMFlow.M1.Cubes
