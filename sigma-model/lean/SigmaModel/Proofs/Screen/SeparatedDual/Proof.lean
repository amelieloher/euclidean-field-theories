module

public import SigmaModel.Statements.Screen.Pair
public import SigmaModel.Proofs.Screen.SeparatedDual.Graph
public import SigmaModel.Proofs.Screen.SeparatedDual.Pairing
import Mathlib.Tactic.Positivity

/-!
# Separated dual estimate
`ScreenSeparatedDual.Stmt` at L5918–L5933. The cutoff bound and the conditional
pairing estimate apply in each exterior; the invariant Gibbs update then averages
the inverse norms.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open Bg FormCalc ScreenSeparatedDual

private theorem minPair_mem {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (G : Submodule ℂ (WithLp 2 (E × K)))
    [G.HasOrthogonalProjection] (v : E) : minPair G v ∈ G :=
  G.starProjection_apply_mem (WithLp.toLp 2 (v, 0))

private theorem inverse_of_pairing_bound (hdual : HodgeNormDual.Stmt)
    {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}
    (s : ι → ℝ) (F : FormSp ℂ ν (p + 1)) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hpair : ∀ P ∈ hodgeGraph ℂ ν s p, ‖⟪F, P.fst⟫_ℂ‖ ≤ √A * √C * ‖P‖) :
    screenInverseSq s F ≤ C * A := by
  let G := hodgeGraph ℂ ν s p
  let m := minPair G F
  have hm : m ∈ G := minPair_mem G F
  have hre : (⟪F, m.fst⟫_ℂ).re = ‖m‖ ^ 2 := (hdual ℂ ι n p ν s F).2.2
  have h := (Complex.re_le_norm _).trans (hpair m hm)
  rw [hre] at h
  change ‖m‖ ^ 2 ≤ _
  by_cases hz : ‖m‖ = 0
  · simpa [hz] using mul_nonneg hC hA
  have hnorm : ‖m‖ ≤ √A * √C := by
    have hp : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg m) (fun e => hz e.symm)
    apply (mul_le_mul_iff_of_pos_right hp).mp
    simpa only [← sq] using h
  calc
    ‖m‖ ^ 2 ≤ (√A * √C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = C * A := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC, mul_comm]

private theorem integral_inverse (hinv : ScreenInverseMeasurable.Stmt)
    {n t w p : ℕ} (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (X : Finset (Site t w)) (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (screenBoxInverse β h X V) μ := by
  obtain ⟨hm, ⟨C, hC⟩, -⟩ := hinv n t w p hn β h hβ hh X V hV
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β h X V η from sq_nonneg _)]
  exact hC η

private theorem sum_conditional_pair_le (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hinv : ScreenInverseMeasurable.Stmt)
    {n t w p : ℕ} (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (X : Finset (Site t w)) (η : Config (Site t w) n)
    {F : Type} [Fintype F] (Y : F → Finset (Site t w)) (hY : ∀ i, Y i ⊆ X)
    (χ : F → (Fin (p + 1) → Site t w) → ℝ)
    (hsupp : ∀ i l, (∃ k, l k ∉ Y i) → χ i l = 0)
    (V : F → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I)
    (hVf : ∀ i Z ξ q, arr (boxArr Z (V i) ξ q) ∈ fibre ℂ q (p + 1))
    (hVχ : ∀ i q I, V i q I ≠ 0 → χ i (labels I) = 1)
    (P : FormSp ℂ (condLaw β X η) (p + 1))
    (Z : F → WithLp 2 (FormSp ℂ (condLaw β X η) (p + 1) × PairSp ℂ (condLaw β X η) p))
    (hZ : ∀ i, Z i ∈ hodgeGraph ℂ (condLaw β X η) (fun _ => h / √β) p ∧
      IsLabelMul (fun l => χ i (Subtype.val ∘ l)) P (Z i).fst) :
    ‖⟪boxCls β X (fun q I => ∑ i, V i q I) η, P⟫_ℂ‖ ≤
      √(∑ i, ∫ q, screenBoxInverse β h (Y i) (V i) (glue X q η) ∂condLaw β X η) *
        √(∑ i, ‖Z i‖ ^ 2) := by
  let a (i : F) := ∫ q, screenBoxInverse β h (Y i) (V i) (glue X q η) ∂condLaw β X η
  have ha (i : F) : 0 ≤ a i := integral_nonneg fun _ => sq_nonneg _
  let Vs (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) := ∑ i, V i q I
  have hVs : IsClass (boxCls β X Vs η) (boxArr X Vs η) := by
    refine boxClass X η Vs (fun I => continuous_finsetSum _ fun i _ => hV i I) fun q => ?_
    have he : arr (boxArr X Vs η q) = ∑ i, arr (boxArr X (V i) η q) := by
      apply PiLp.ext
      intro I
      change (arr (boxArr X Vs η q)) I =
        (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Idx X n (p + 1) => ℂ) I) (∑ i, arr (boxArr X (V i) η q))
      rw [map_sum]
      change (arr (boxArr X Vs η q)) I = ∑ i, (arr (boxArr X (V i) η q)) I
      simp only [arr, boxArr, Vs, WithLp.ofLp_toLp, Finset.mul_sum]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => hVf i X η q
  have hclass (i : F) := boxClass (β := β) X η (V i) (hV i) (hVf i X η)
  have hlocal (i : F) := conditional_pair_le hrest hdual hinv hn hβ hh (hY i) η (χ i)
    (hsupp i) (V i) (hV i) (hVf i) P (Z i) (hZ i).1 (hZ i).2
  have hcuts (i : F) := pairing_cutoff_eq X η (V i) (hclass i) (χ i) (hVχ i) P
    (Z i).fst (hZ i).2
  change ‖⟪boxCls β X Vs η, P⟫_ℂ‖ ≤ _
  rw [pairing_sum X η V hclass hVs]
  simp_rw [hcuts]
  calc
    _ ≤ ∑ i, ‖⟪boxCls β X (V i) η, (Z i).fst⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, √(a i) * ‖Z i‖ := Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ √(∑ i, a i) * √(∑ i, ‖Z i‖ ^ 2) := by
      have he := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => √(a i)) (fun i => ‖Z i‖)
      have hsqrt (i : F) : √(a i) ^ 2 = a i := Real.sq_sqrt (ha i)
      simpa only [hsqrt] using he

private theorem pointwise_inverse (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hinv : ScreenInverseMeasurable.Stmt)
    {n t w p : ℕ} (hn : 2 ≤ n) {β h r M D : ℝ} (hβ : 0 < β) (hh : 0 < h) (hhr : h ≤ r)
    (hM : 0 ≤ M) (X : Finset (Site t w)) (η : Config (Site t w) n)
    {F : Type} [Fintype F] (Y : F → Finset (Site t w)) (hY : ∀ i, Y i ⊆ X)
    (χ : F → (Fin (p + 1) → Site t w) → ℝ)
    (hχ : ∀ i (σ : Equiv.Perm (Fin (p + 1))) l, χ i (l ∘ σ) = χ i l)
    (hsupp : ∀ i l, (∃ k, l k ∉ Y i) → χ i l = 0)
    (hsq : ∀ l, ∑ i, (χ i l) ^ 2 ≤ M)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (V : F → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I)
    (hVf : ∀ i Z ξ q, arr (boxArr Z (V i) ξ q) ∈ fibre ℂ q (p + 1))
    (hVχ : ∀ i q I, V i q I ≠ 0 → χ i (labels I) = 1) :
    screenBoxInverse β r X (fun q I => ∑ i, V i q I) η ≤
      (2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) *
        ∑ i, ∫ q, screenBoxInverse β h (Y i) (V i) (glue X q η) ∂condLaw β X η := by
  let C : ℝ := 2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2
  let a (i : F) := ∫ q, screenBoxInverse β h (Y i) (V i) (glue X q η) ∂condLaw β X η
  have ha (i : F) : 0 ≤ a i := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Vs (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) := ∑ i, V i q I
  have hr : 0 < r := hh.trans_le hhr
  change screenInverseSq (fun _ => r / √β) (boxCls β X Vs η) ≤ C * ∑ i, a i
  refine inverse_of_pairing_bound hdual _ _ hC (Finset.sum_nonneg fun i _ => ha i) ?_
  intro P hP
  obtain ⟨Q, hQ, hPQ, hQN⟩ := ScreenSeparatedDual.graph_decrease (h / r) (r / √β)
    (by positivity) ((div_le_one hr).mpr hhr) P hP
  have hspeed : h / r * (r / √β) = h / √β := by field_simp
  rw [hspeed] at hQ
  obtain ⟨Z, hZ, hZN⟩ := conditional_cutoffs hcut hn hβ hh hM X η χ hχ hsq hdiff Q hQ
  rw [← hPQ]
  refine (sum_conditional_pair_le hrest hdual hinv hn hβ hh X η Y hY χ hsupp V hV hVf hVχ
    Q.fst Z hZ).trans ?_
  have he : ∑ i, ‖Z i‖ ^ 2 ≤ C * ‖P‖ ^ 2 :=
    hZN.trans (mul_le_mul_of_nonneg_left hQN hC)
  calc
    _ ≤ √(∑ i, a i) * √(C * ‖P‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- Separated dual bound from the shared cutoff, restriction, and inverse estimates. -/
theorem ScreenSeparatedDual.proof_of (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hinv : ScreenInverseMeasurable.Stmt) :
    ScreenSeparatedDual.Stmt := by
  intro n t w hn _ _ β h r M D hβ hh hhr hM _ X p _ F _ Y hY χ hχ hsupp hsq hdiff
    V hV hVf hVχ μ _ hμ
  let C : ℝ := 2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2
  let g (i : F) := screenBoxInverse β h (Y i) (V i)
  let a (i : F) (η : Config (Site t w) n) := ∫ q, g i (glue X q η) ∂condLaw β X η
  let Vs (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) := ∑ i, V i q I
  have hn₂ : 2 ≤ n := by omega
  have hg (i : F) : Integrable (g i) μ := integral_inverse hinv hn₂ hβ hh _ _ (hV i) μ
  have hfub (i : F) := CondLawFubini.proof n t w (by omega) β μ X hμ ℝ (g i) (hg i)
  have ha (i : F) : Integrable (a i) μ := (hfub i).2.1
  have hsum : Integrable (screenBoxInverse β r X Vs) μ :=
    integral_inverse hinv hn₂ hβ (hh.trans_le hhr) _ _
      (fun I => continuous_finsetSum _ fun i _ => hV i I) μ
  change (∫ η, screenBoxInverse β r X Vs η ∂μ) ≤ C * ∑ i, ∫ η, g i η ∂μ
  calc
    _ ≤ ∫ η, C * ∑ i, a i η ∂μ := by
      refine integral_mono hsum ((integrable_finsetSum _ fun i _ => ha i).const_mul C) ?_
      exact fun η => pointwise_inverse hcut hrest hdual hinv hn₂ hβ hh hhr hM X η
        Y hY χ hχ hsupp hsq hdiff V hV hVf hVχ
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => ha i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hfub i).2.2

end SigmaModel

