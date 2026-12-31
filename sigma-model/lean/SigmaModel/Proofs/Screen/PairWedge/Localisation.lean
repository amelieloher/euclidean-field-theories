module

public import SigmaModel.Proofs.Screen.SeparatedDual.Graph
public import SigmaModel.Proofs.Screen.SeparatedDual.Pairing
public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable
import Mathlib.Tactic.Positivity

/-!
Label localization for L5918–L5933, with cutoffs on the ambient sites and
support prescribed only for labels in the box. The energy only sees internal bonds.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.ScreenPairWedge

open Bg FormCalc ScreenSeparatedDual

variable {n t w p : ℕ}

private theorem minPair_mem {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (G : Submodule ℂ (WithLp 2 (E × K)))
    [G.HasOrthogonalProjection] (v : E) : minPair G v ∈ G :=
  G.starProjection_apply_mem (WithLp.toLp 2 (v, 0))

/-- A graph duality estimate bounds the squared norm of the inverse. -/
theorem inverse_le (hdual : HodgeNormDual.Stmt) {ι : Type} [Fintype ι]
    {ν : Measure (Config ι n)} (s : ι → ℝ) (F : FormSp ℂ ν (p + 1)) {C : ℝ}
    (hpair : ∀ P ∈ hodgeGraph ℂ ν s p, ‖⟪F, P.fst⟫_ℂ‖ ≤ C * ‖P‖) :
    screenInverseSq s F ≤ C ^ 2 := by
  let G := hodgeGraph ℂ ν s p
  let m := minPair G F
  have hm : m ∈ G := minPair_mem G F
  have hre : (⟪F, m.fst⟫_ℂ).re = ‖m‖ ^ 2 := (hdual ℂ ι n p ν s F).2.2
  have h := (Complex.re_le_norm _).trans (hpair m hm)
  rw [hre] at h
  change ‖m‖ ^ 2 ≤ _
  by_cases hz : ‖m‖ = 0
  · simpa [hz] using sq_nonneg C
  have hnorm : ‖m‖ ≤ C := by
    have hp : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg m) (fun e => hz e.symm)
    apply (mul_le_mul_iff_of_pos_right hp).mp
    simpa only [← sq] using h
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem inverse_integrable (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (X : Finset (Site t w)) (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (screenBoxInverse β h X V) μ := by
  obtain ⟨hm, ⟨C, hC⟩, -⟩ :=
    ScreenInverseMeasurable.proof n t w p hn β h hβ hh X V hV
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β h X V η from sq_nonneg _)]
  exact hC η

/-- The ambient cutoff may be truncated after the energy estimate, since it is only
evaluated at labels in X in the graph of X. -/
theorem pairing_localized (hrest : HodgeRestrict.Stmt) (hdual : HodgeNormDual.Stmt)
    (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    {X Y : Finset (Site t w)} (hY : Y ⊆ X) (η : Config (Site t w) n)
    (χ : (Fin (p + 1) → Site t w) → ℝ)
    (hsupp : ∀ l, (∀ k, l k ∈ X) → (∃ k, l k ∉ Y) → χ l = 0)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (hf : ∀ Z ξ q, arr (boxArr Z V ξ q) ∈ fibre ℂ q (p + 1))
    (P : FormSp ℂ (condLaw β X η) (p + 1))
    (Z : WithLp 2 (FormSp ℂ (condLaw β X η) (p + 1) × PairSp ℂ (condLaw β X η) p))
    (hZ : Z ∈ hodgeGraph ℂ (condLaw β X η) (fun _ => h / √β) p)
    (hZmul : IsLabelMul (fun l => χ (Subtype.val ∘ l)) P Z.fst) :
    ‖⟪boxCls β X V η, Z.fst⟫_ℂ‖ ≤
      √(∫ q, screenBoxInverse β h Y V (glue X q η) ∂condLaw β X η) * ‖Z‖ := by
  classical
  let ψ (l : Fin (p + 1) → Site t w) := if ∀ k, l k ∈ X then χ l else 0
  have hψ (l) (hl : ∃ k, l k ∉ Y) : ψ l = 0 := by
    by_cases h : ∀ k, l k ∈ X
    · exact (ite_eq_left h).trans (hsupp l h hl)
    · exact ite_eq_right h
  have he (l : Fin (p + 1) → X) : ψ (Subtype.val ∘ l) = χ (Subtype.val ∘ l) :=
    ite_eq_left (fun k => (l k).property)
  apply conditional_pair_le hrest hdual ScreenInverseMeasurable.proof hn hβ hh hY η ψ hψ
    V hV hf P Z hZ
  simpa only [he] using hZmul

/-- Localization on internal bonds, in a family of arbitrary finite subregions. -/
theorem localized_inverse (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hn : 2 ≤ n) {β h r M D : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (hhr : h ≤ r) (hM : 0 ≤ M)
    (X : Finset (Site t w)) (F : Type) [Fintype F]
    (Y : F → Finset (Site t w)) (hY : ∀ i, Y i ⊆ X)
    (χ : F → (Fin (p + 1) → Site t w) → ℝ)
    (hχ : ∀ i (σ : Equiv.Perm (Fin (p + 1))) l, χ i (l ∘ σ) = χ i l)
    (hsupp : ∀ i l, (∀ k, l k ∈ X) → (∃ k, l k ∉ Y i) → χ i l = 0)
    (hsq : ∀ l, ∑ i, (χ i l) ^ 2 ≤ M)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (V : F → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I)
    (hVf : ∀ i Z ξ q, arr (boxArr Z (V i) ξ q) ∈ fibre ℂ q (p + 1))
    (hVχ : ∀ i q I, V i q I ≠ 0 → χ i (labels I) = 1)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) :
    (∫ η, screenBoxInverse β r X (fun q I => ∑ i, V i q I) η ∂μ) ≤
      (2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) *
        ∑ i, ∫ η, screenBoxInverse β h (Y i) (V i) η ∂μ := by
  let C : ℝ := 2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2
  let g (i : F) := screenBoxInverse β h (Y i) (V i)
  let a (i : F) (η : Config (Site t w) n) := ∫ q, g i (glue X q η) ∂condLaw β X η
  let Vs (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) := ∑ i, V i q I
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVs (η : Config (Site t w) n) : IsClass (boxCls β X Vs η) (boxArr X Vs η) := by
    refine boxClass X η Vs (fun I => continuous_finsetSum _ fun i _ => hV i I) fun q => ?_
    have he : arr (boxArr X Vs η q) = ∑ i, arr (boxArr X (V i) η q) := by
      apply PiLp.ext
      intro I
      change (arr (boxArr X Vs η q)) I =
        (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Idx X n (p + 1) => ℂ) I)
          (∑ i, arr (boxArr X (V i) η q))
      rw [map_sum]
      change (arr (boxArr X Vs η q)) I = ∑ i, (arr (boxArr X (V i) η q)) I
      simp only [arr, boxArr, Vs, WithLp.ofLp_toLp, Finset.mul_sum]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => hVf i X η q
  have hpoint (η : Config (Site t w) n) :
      screenBoxInverse β r X Vs η ≤ C * ∑ i, a i η := by
    let v := fun _ : X => r / √β
    have ha (i : F) : 0 ≤ a i η := integral_nonneg fun _ => sq_nonneg _
    have hsum : 0 ≤ ∑ i, a i η := Finset.sum_nonneg fun i _ => ha i
    change screenInverseSq v (boxCls β X Vs η) ≤ _
    refine (inverse_le hdual v _ (C := √(C * ∑ i, a i η)) ?_).trans_eq
      (Real.sq_sqrt (mul_nonneg hC hsum))
    intro P hP
    have hr := hh.trans_le hhr
    obtain ⟨Q, hQ, hPQ, hQN⟩ := graph_decrease (h / r) (r / √β)
      (by positivity : 0 < h / r) ((div_le_one (hh.trans_le hhr)).mpr hhr) P hP
    have hspeed : h / r * (r / √β) = h / √β := by field_simp
    rw [hspeed] at hQ
    obtain ⟨Z, hZ, hZN⟩ := conditional_cutoffs hcut hn hβ hh hM X η χ hχ hsq hdiff Q hQ
    have hclass (i : F) := boxClass (β := β) X η (V i) (hV i) (hVf i X η)
    rw [← hPQ, pairing_sum X η V hclass (hVs η)]
    simp_rw [fun i => pairing_cutoff_eq X η (V i) (hclass i) (χ i) (hVχ i)
      Q.fst (Z i).fst (hZ i).2]
    calc
      _ ≤ ∑ i, ‖⟪boxCls β X (V i) η, (Z i).fst⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i, √(a i η) * ‖Z i‖ := Finset.sum_le_sum fun i _ =>
        pairing_localized hrest hdual hn hβ hh (hY i) η (χ i) (hsupp i)
          (V i) (hV i) (hVf i) Q.fst (Z i) (hZ i).1 (hZ i).2
      _ ≤ √(∑ i, a i η) * √(∑ i, ‖Z i‖ ^ 2) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => √(a i η)) (fun i => ‖Z i‖)
        simpa only [Real.sq_sqrt (ha _)] using h
      _ ≤ √(∑ i, a i η) * √(C * ‖P‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hZN.trans (mul_le_mul_of_nonneg_left hQN hC))) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC]; ring
  have hg (i : F) : Integrable (g i) μ := inverse_integrable hn hβ hh _ _ (hV i) μ
  have hfub (i : F) := CondLawFubini.proof n t w (by omega) β μ X hμ ℝ (g i) (hg i)
  have ha (i : F) : Integrable (a i) μ := (hfub i).2.1
  have hi : Integrable (screenBoxInverse β r X Vs) μ :=
    inverse_integrable hn hβ (hh.trans_le hhr) _ _
      (fun I => continuous_finsetSum _ fun i _ => hV i I) μ
  calc
    _ ≤ ∫ η, C * ∑ i, a i η ∂μ :=
      integral_mono hi ((integrable_finsetSum _ fun i _ => ha i).const_mul C) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => ha i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hfub i).2.2

end SigmaModel.ScreenPairWedge

