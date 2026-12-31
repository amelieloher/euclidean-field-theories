module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus14

/-!
# l.laplace, helper: part (ii) (`RegionBody`)

On `𝒱_{ε₁} \ 𝒱` some link of `U^𝒯 = exp A` is larger than `ε'`, so `‖A‖ ≥ δ` and `Φ ≥ c₁δ²/2` by the
coercivity of x.laplaceradius; on `𝒱_η`, `Φ < c₁δ²/4` by continuity at the flat field, and `|𝒱_η| > 0`
since `I_η > 0` (x.laplaceasymp). Hence `|∫_𝒱 - I_{ε₁}| ≤ e^{-βc₁δ²/2 + M} ≤ C e^{-c'β} I_{ε₁}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Laplace

open MeasureTheory Set

variable {N : ℕ} {ε : ℝ}

theorem const_frac {C x : ℝ} (hx : 0 ≤ x) : |C| * (x / (2 * (|C| + 1))) ≤ x / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg C]

theorem final_alg {M p cb β : ℝ} (hp : 0 < p) :
    Real.exp (2 * M) / p * Real.exp (-(cb / 2 * β)) * (p * Real.exp (-(β * (cb / 2)) - M)) =
      Real.exp (-(β * cb) + M) := by
  have e : Real.exp (-(β * cb) + M) =
      Real.exp (2 * M) * Real.exp (-(cb / 2 * β)) * Real.exp (-(β * (cb / 2)) - M) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  field_simp

/-- **Part (ii)** of l.laplace at a radius `ε₀` which has the logarithms, the expansion `Body`, the
coercivity of x.laplaceradius (at a radius `εR ≥ ε₀`) and the continuity radius `rF > 2ε₀`. -/
theorem regionBody (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} {C₂ ε₀ εR rF c₁ : ℝ}
    (H : HaarChart N) (hε₀δ : ε₀ ≤ K.δ₀ / 4) (hε₀R : ε₀ ≤ εR) (hε₀F : 2 * ε₀ < rF)
    (hlog : ∀ r : ℝ, 0 < r → r ≤ ε₀ → ∀ V : SU N, absSU V ≤ r →
      ∃! X : Lie N, ‖X‖ ≤ 2 * r ∧ expSU X = V)
    (hbody : _root_.YMFlow.M2.LaplaceAsymp.Body K c Cj C₂ ε₀) (hc₁ : 0 < c₁)
    (hcoer : ∀ W0 : LocalAction N c Cj, SecondDerivBounds W0.toLocalTerms C₂ →
      ∀ Lc : ℕ+, ∃ C : ℝ, ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * εR) → (∀ f, ‖B f‖ ≤ 2 * εR) →
        c₁ * ∑ e, ‖A e‖ ^ 2 - C * (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) ≤
          torusPhi K W0 (expField A) (expField B))
    (hrF1 : ∀ (W : LocalTerms N c Cj) (L : ℕ+) (A : Field (Torus L) (Lie N)),
      ‖A‖ < rF → ContinuousAt (fun A => W.onTorus (expField A)) A)
    (hrF2 : ∀ (W0 : LocalAction N c Cj) (Lc : ℕ+)
      (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)),
      ‖w‖ < rF → ContinuousAt (Lib.Taylor.Fphi K W0 Lc) w) :
    _root_.YMFlow.M2.Laplace.RegionBody K c Cj C₂ ε₀ := by
  intro q W hW0 Lc ε₁ hε₁ hε₁₀ r₀ ε' hε'
  have hN : 1 ≤ N := by have := K.two_le_N; omega
  obtain ⟨C, hC⟩ := hcoer (W 0) hW0 Lc
  obtain ⟨δ, hδ, hδX⟩ := Lib.Critical.exists_delta hN hε'
  have hMex : ∀ h : Fin (q + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ A : Field (Torus (K.fineSide Lc)) (Lie N),
      ‖A‖ ≤ 2 * ε₁ → |(W h).onTorus (expField A)| ≤ M := fun h =>
    Lib.Torus.bound_onTorus (W h).toLocalTerms _ (hrF1 (W h).toLocalTerms _) (by linarith)
  choose Mh _ hMh using hMex
  set M := ∑ h, Mh h with hMdef
  set cb := c₁ * δ ^ 2 / 2 with hcb
  have hcb0 : 0 < cb := by positivity
  obtain ⟨ρ, hρ, hρF⟩ := Metric.continuousAt_iff.1
    (hrF2 (W 0) Lc 0 (by rw [norm_zero]; linarith)) (cb / 2) (by positivity)
  set η := min ε₁ (ρ / 4) with hηdef
  have hη : 0 < η := lt_min hε₁ (by positivity)
  have hηε : η ≤ ε₁ := min_le_left _ _
  have hηρ : η ≤ ρ / 4 := min_le_right _ _
  have hηsub : regionV K Lc η ⊆ regionV K Lc ε₁ := fun U hU e => (hU e).trans hηε
  obtain ⟨-, -, hB⟩ := hbody q W hW0 H Lc
  obtain ⟨Cη, βη, hβη, hIη'⟩ := hB η hη (hηε.trans hε₁₀) 1 le_rfl 0
  have hIη := (hIη' βη le_rfl 0 (fun f => by simp)).1
  have hpos : haarField (N := N) (K.fineSide Lc) (regionV K Lc η) ≠ 0 := by
    intro h0
    rw [Ieps, laplaceOn, Measure.restrict_eq_zero.2 h0, integral_zero_measure] at hIη
    exact lt_irrefl _ hIη
  haveI := isProbabilityMeasure_haarField N (K.fineSide Lc)
  set p := (haarField (N := N) (K.fineSide Lc)).real (regionV K Lc η) with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  obtain ⟨CA, βA, hβA, hA⟩ := hB ε₁ hε₁ hε₁₀ 1 le_rfl r₀
  set σ₀ := min (2 * εR) (min (ρ / 2) (c₁ * δ / (2 * (|C| + 1)))) with hσ₀
  have hσ₀p : 0 < σ₀ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  obtain ⟨β₁, -, hβ₁s⟩ := Lib.Misc.exists_beta_s (max r₀ 0) hσ₀p
  refine ⟨cb / 2, Real.exp (2 * M) / p, max 1 (max βA β₁), by positivity,
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro 𝒱 h𝒱 β hβ B hBr
  obtain ⟨-, -, -, h𝒱m, hsub1, hsub2, -⟩ := h𝒱
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβA' : βA ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ₁' : β₁ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  have hIpos := (hA β hβA' B hBr).1
  refine ⟨hIpos, ?_⟩
  set s := β ^ (-(1 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hβ0 _
  have hsB : ∀ f, ‖(s • B) f‖ ≤ σ₀ := fun f => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left ((hBr f).trans (le_max_left _ _)) hs0).trans (hβ₁s β hβ₁')
  set F := Lib.Critical.integrandI K W β (expField (s • B)) with hF
  have hIeq : Ieps K W β ε₁ (expField (s • B)) =
      ∫ U in regionV K Lc ε₁, F U ∂(haarField (K.fineSide Lc)) := rfl
  have hInt : IntegrableOn F (regionV K Lc ε₁) (haarField (K.fineSide Lc)) := by
    by_contra hne
    rw [hIeq, integral_undef hne] at hIpos
    exact lt_irrefl _ hIpos
  have hfix : ∀ r, 0 < r → r ≤ ε₁ → ∀ U ∈ regionV K Lc r,
      ∃ A : Field (Torus (K.fineSide Lc)) (Lie N),
      (∀ e, inTreeT K.b e → A e = 0) ∧ (∀ e, ‖A e‖ ≤ 2 * r) ∧ treeFix K U = expField A ∧
      F U = Real.exp (-(β * torusPhi K (W 0) (expField A) (expField (s • B))) -
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
          β ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)) ∧
      |∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
          β ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)| ≤ M := by
    intro r hr hrε U hU
    obtain ⟨A, hA0, hAn, hAU⟩ := Lib.SUChart.exists_log_Laplace K hr.le (hlog r hr (hrε.trans hε₁₀)) U hU
    refine ⟨A, hA0, hAn, hAU, ?_, ?_⟩
    · rw [hF, ← Lib.Critical.integrandI_treeFix K W β Lc (ε' := r) (by linarith) _ U hU, hAU]
      rfl
    · refine Lib.Misc.abs_wsum_le _ hβ1 Mh fun h => hMh h A ?_
      exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun e => (hAn e).trans (by linarith)
  have hgood : ∀ U ∈ regionV K Lc η, Real.exp (-(β * (cb / 2)) - M) ≤ F U := by
    intro U hU
    obtain ⟨A, -, hAn, -, hFU, hWs⟩ := hfix η hη hηε U hU
    rw [hFU]
    refine Lib.Misc.exp_lower hβ0 ?_ hWs
    rw [Lib.Taylor.torusPhi_eq_Fphi]
    have hw : dist ((A, s • B) : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) 0
        < ρ := by
      rw [dist_zero_right]
      refine lt_of_le_of_lt (norm_prod_le_iff.2 ⟨?_, ?_⟩) (show ρ / 2 < ρ by linarith)
      · exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun e => (hAn e).trans (by linarith)
      · exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun f =>
          (hsB f).trans ((min_le_right _ _).trans (min_le_left _ _))
    have := hρF hw
    rw [Lib.Taylor.Fphi_zero, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hbad : ∀ U ∈ regionV K Lc ε₁ \ 𝒱, F U ≤ Real.exp (-(β * cb) + M) := by
    rintro U ⟨hU, hU𝒱⟩
    obtain ⟨A, hA0, hAn, hAU, hFU, hWs⟩ := hfix ε₁ hε₁ le_rfl U hU
    rw [hFU]
    refine Lib.Misc.exp_upper hβ0 ?_ hWs
    have hnot : U ∉ regionV K Lc ε' := fun h => hU𝒱 (hsub1 h)
    simp only [regionV, Set.mem_setOf_eq, not_forall, not_le] at hnot
    obtain ⟨e, he⟩ := hnot
    rw [hAU] at he
    have hδA : δ ≤ ‖A e‖ := not_lt.1 fun h => absurd (hδX _ h) (not_lt.2 he.le)
    have hS : δ ^ 2 ≤ ∑ e', ‖A e'‖ ^ 2 :=
      (pow_le_pow_left₀ hδ.le hδA 2).trans (Finset.single_le_sum (f := fun e' => ‖A e'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ e))
    have hcoe := hC A (s • B) hA0 (fun e => (hAn e).trans (by linarith))
      (fun f => (hsB f).trans (min_le_left _ _))
    have hσ0 : 0 ≤ ⨆ f, ‖(s • B) f‖ := Real.iSup_nonneg fun f => norm_nonneg _
    have hσle : (⨆ f, ‖(s • B) f‖) ≤ c₁ * δ / (2 * (|C| + 1)) :=
      Real.iSup_le (fun f => (hsB f).trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by positivity)
    have hσb : |C| * (⨆ f, ‖(s • B) f‖) ≤ c₁ * δ / 2 :=
      (mul_le_mul_of_nonneg_left hσle (abs_nonneg _)).trans (const_frac (by positivity))
    exact (Lib.Misc.coer_alg hc₁ hδ hS hσ0 hσb).trans hcoe
  have hDm : MeasurableSet (regionV K Lc ε₁ \ 𝒱) := (Lib.Critical.measurableSet_regionV K Lc ε₁).diff h𝒱m
  have hFnn : ∀ U, 0 ≤ F U := fun U => (Real.exp_pos _).le
  have hbadI : ∫ U in regionV K Lc ε₁ \ 𝒱, F U ∂(haarField (K.fineSide Lc)) ≤
      Real.exp (-(β * cb) + M) := by
    calc _ ≤ ∫ _ in regionV K Lc ε₁ \ 𝒱, Real.exp (-(β * cb) + M) ∂(haarField (K.fineSide Lc)) :=
          setIntegral_mono_on (hInt.mono_set sdiff_subset) (integrableOn_const (measure_ne_top _ _))
            hDm hbad
      _ = (haarField (N := N) (K.fineSide Lc)).real (regionV K Lc ε₁ \ 𝒱) *
          Real.exp (-(β * cb) + M) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (-(β * cb) + M) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
      _ = _ := one_mul _
  have hbadI0 : 0 ≤ ∫ U in regionV K Lc ε₁ \ 𝒱, F U ∂(haarField (K.fineSide Lc)) :=
    setIntegral_nonneg hDm fun U _ => hFnn U
  have hlow : p * Real.exp (-(β * (cb / 2)) - M) ≤ Ieps K W β ε₁ (expField (s • B)) := by
    rw [hIeq]
    calc p * Real.exp (-(β * (cb / 2)) - M) =
          ∫ _ in regionV K Lc η, Real.exp (-(β * (cb / 2)) - M) ∂(haarField (K.fineSide Lc)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ U in regionV K Lc η, F U ∂(haarField (K.fineSide Lc)) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hInt.mono_set hηsub)
            (Lib.Critical.measurableSet_regionV K Lc η) hgood
      _ ≤ ∫ U in regionV K Lc ε₁, F U ∂(haarField (K.fineSide Lc)) :=
          setIntegral_mono_set hInt (Filter.Eventually.of_forall hFnn) hηsub.eventuallyLE
  have hdiff := setIntegral_sdiff h𝒱m hInt hsub2
  have heq : laplaceOn K W β 𝒱 (expField (s • B)) - Ieps K W β ε₁ (expField (s • B)) =
      -∫ U in regionV K Lc ε₁ \ 𝒱, F U ∂(haarField (K.fineSide Lc)) := by
    have hL : laplaceOn K W β 𝒱 (expField (s • B)) =
        ∫ U in 𝒱, F U ∂(haarField (K.fineSide Lc)) := rfl
    rw [hdiff, hIeq, hL]
    ring
  rw [heq, abs_neg, abs_of_nonneg hbadI0]
  calc _ ≤ Real.exp (-(β * cb) + M) := hbadI
    _ = Real.exp (2 * M) / p * Real.exp (-(cb / 2 * β)) * (p * Real.exp (-(β * (cb / 2)) - M)) :=
        (final_alg hp0).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

end YMFlow.M2.Proofs.Laplace
