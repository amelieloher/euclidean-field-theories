module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Common
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03

/-!
# YMFlow.Lib.Taylor.Taylor07

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Extension.Radial`
- `YMFlow.M3.Proofs.Spin.Slice`
- `YMFlow.M3.Proofs.Ward.Fdb`
- `YMFlow.M3.Proofs.Ward.Log`
- `YMFlow.M3.Proofs.Ward.Slice`
- `YMFlow.M1.Proofs.Byparts.Matrix`
- `YMFlow.M1.Proofs.CondLaw.Cell`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Fluctuation.Paths`
- `YMFlow.M1.Proofs.Hessian.Geom`
- `YMFlow.M1.Proofs.Interpolation.ADeriv`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real

/-- The constant of the polar formula on `Dir → ℝ` (sup norm). -/
def c4 : ℝ := 4 * volume.real (Metric.ball (0 : Dir → ℝ) 1)

lemma c4_nonneg : 0 ≤ c4 := by unfold c4; positivity

/-- The radial profile `‖k‖^{-s}` on `ρ₁ < ‖k‖ ≤ ρ₂`. -/
def annP (ρ₁ ρ₂ s : ℝ) (y : ℝ) : ℝ := if ρ₁ < y ∧ y ≤ ρ₂ then y ^ (-s) else 0

/-- The function `‖k‖^{-s}` on the shell `ρ₁ < ‖k‖ ≤ ρ₂`, zero elsewhere. -/
def ann (ρ₁ ρ₂ s : ℝ) (k : Dir → ℝ) : ℝ := annP ρ₁ ρ₂ s ‖k‖

lemma ann_nonneg (ρ₁ ρ₂ s : ℝ) (k : Dir → ℝ) : 0 ≤ ann ρ₁ ρ₂ s k := by
  unfold ann annP; split_ifs <;> positivity

lemma ann_of_mem {ρ₁ ρ₂ s : ℝ} {k : Dir → ℝ} (h₁ : ρ₁ < ‖k‖) (h₂ : ‖k‖ ≤ ρ₂) :
    ann ρ₁ ρ₂ s k = ‖k‖ ^ (-s) := by
  unfold ann annP; rw [if_pos ⟨h₁, h₂⟩]

lemma finrank_V : Module.finrank ℝ (Dir → ℝ) = 4 := by simp

lemma annP_mul_eq {ρ₁ ρ₂ s : ℝ} :
    EqOn (fun y : ℝ => y ^ (4 - 1) • annP ρ₁ ρ₂ s y) ((Ioc ρ₁ ρ₂).indicator fun y => y ^ (3 - s))
      (Ioi 0) := by
  intro y hy
  have hy : 0 < y := hy
  simp only [annP, indicator, mem_Ioc, smul_eq_mul]
  split_ifs with h
  · have h3 : y ^ (4 - 1 : ℕ) = y ^ (3 : ℝ) := by rw [← rpow_natCast]; norm_num
    rw [h3, ← rpow_add hy]; ring_nf
  · simp

lemma integrableOn_rpow_Ioc {ρ₁ ρ₂ s : ℝ} (h : 0 < ρ₁ ∨ s < 4) :
    IntegrableOn (fun y : ℝ => y ^ (3 - s)) (Ioc ρ₁ ρ₂) := by
  rcases le_or_gt ρ₁ ρ₂ with h12 | h12
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
    rcases h with h | h
    · apply intervalIntegral.intervalIntegrable_rpow
      right; rw [uIcc_of_le h12]; intro hm; exact absurd hm.1 (not_le.2 h)
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · rw [Ioc_eq_empty (not_lt.2 h12.le)]; exact integrableOn_empty

lemma ann_integrable {ρ₁ ρ₂ s : ℝ} (h : 0 < ρ₁ ∨ s < 4) :
    Integrable (ann ρ₁ ρ₂ s) := by
  refine (integrable_fun_norm_addHaar (volume : Measure (Dir → ℝ)) (f := annP ρ₁ ρ₂ s)).2 ?_
  rw [finrank_V, integrableOn_congr_fun (annP_mul_eq) measurableSet_Ioi,
    integrableOn_indicator_iff measurableSet_Ioc]
  exact (integrableOn_rpow_Ioc h).mono_set inter_subset_left

lemma ann_integral {ρ₁ ρ₂ s : ℝ} (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    ∫ k, ann ρ₁ ρ₂ s k = c4 * ∫ y in ρ₁..ρ₂, y ^ (3 - s) := by
  have := integral_fun_norm_addHaar (volume : Measure (Dir → ℝ)) (annP ρ₁ ρ₂ s)
  simp only [ann]
  rw [this, finrank_V, setIntegral_congr_fun measurableSet_Ioi (annP_mul_eq),
    setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le h12, c4]
  have hs : Ioi (0 : ℝ) ∩ Ioc ρ₁ ρ₂ = Ioc ρ₁ ρ₂ := by
    ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_le_of_lt h0 h.1, h⟩
  rw [hs, nsmul_eq_mul, smul_eq_mul]; push_cast; ring

/-- `∫_{‖k‖ ≤ ρ} ‖k‖^{-s} = c₄ρ^{4-s}/(4-s)` for `s < 4`. -/
lemma ann_integral_ball {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : s < 4) :
    ∫ k, ann 0 ρ s k = c4 / (4 - s) * ρ ^ (4 - s) := by
  rw [ann_integral le_rfl hρ, integral_rpow (Or.inl (by linarith))]
  rw [show 3 - s + 1 = 4 - s by ring, zero_rpow (by linarith)]
  ring

/-- `∫_{ρ < ‖k‖ ≤ 1} ‖k‖^{-5} ≤ c₄/ρ`. -/
lemma ann_integral_five {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ∫ k, ann ρ 1 5 k ≤ c4 * ρ⁻¹ := by
  rw [ann_integral hρ.le h1, integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
  · have hc := c4_nonneg
    rw [show (3 : ℝ) - 5 + 1 = -1 by norm_num, rpow_neg_one, rpow_neg_one]
    gcongr
    rw [inv_one]; linarith
  · rw [uIcc_of_le h1]; intro hm; linarith [hm.1]

/-- `∫_{ρ < ‖k‖ ≤ 1} ‖k‖^{-4} = c₄ log(1/ρ)`. -/
lemma ann_integral_four {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ∫ k, ann ρ 1 4 k = c4 * Real.log (1 / ρ) := by
  rw [ann_integral hρ.le h1]
  congr 1
  rw [← integral_inv_of_pos hρ one_pos]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [show (3 : ℝ) - 4 = -1 by norm_num, rpow_neg_one]

/-- Powers of logarithms are dominated by `u^{1/2}`: `(M + log u)^C ≤ c M^C u^{1/2}`. -/
lemma logpow_le {C : ℝ} (hC : 0 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ M u : ℝ, 1 ≤ M → 1 ≤ u →
    (M + Real.log u) ^ C ≤ c * M ^ C * u ^ (1 / 2 : ℝ) := by
  set ε : ℝ := 1 / (2 * C + 2) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1 + 1 / ε) ^ C, by positivity, fun M u hM hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : 1 ≤ u ^ ε := one_le_rpow hu hε0.le
  have h2 : 1 + Real.log u ≤ (1 + 1 / ε) * u ^ ε := by
    have := Real.log_le_rpow_div hu0.le hε0
    rw [div_eq_mul_inv] at this
    calc 1 + Real.log u ≤ u ^ ε + u ^ ε * ε⁻¹ := by linarith
      _ = (1 + 1 / ε) * u ^ ε := by ring
  have h3 : M + Real.log u ≤ M * ((1 + 1 / ε) * u ^ ε) := by nlinarith
  calc (M + Real.log u) ^ C ≤ (M * ((1 + 1 / ε) * u ^ ε)) ^ C :=
        rpow_le_rpow (by linarith) h3 hC
    _ = (1 + 1 / ε) ^ C * M ^ C * u ^ (ε * C) := by
        rw [mul_rpow (by linarith) (by positivity), mul_rpow (by positivity) (by positivity),
          ← rpow_mul hu0.le]; ring
    _ ≤ (1 + 1 / ε) ^ C * M ^ C * u ^ (1 / 2 : ℝ) := by
        gcongr
        rw [hε]; field_simp; nlinarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_open_contDiffOn {F : E → H} {a : E} {n : ℕ} (h : ContDiffAt ℝ n F a) :
    ∃ u, IsOpen u ∧ a ∈ u ∧ ContDiffOn ℝ n F u := by
  obtain ⟨u, hu, hau, hc⟩ := (h.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  refine ⟨u, hu, hau, ?_⟩
  simpa using hc

/-- The iterated derivative of a slice `s ↦ F(a + L s)` at `0`. -/
theorem iteratedFDeriv_slice {F : E → H} {a : E} {n : ℕ} (hF : ContDiffAt ℝ n F a) (L : G →L[ℝ] E)
    {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv ℝ i (fun s => F (a + L s)) 0 =
      (iteratedFDeriv ℝ i F a).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨u, hu, hau, hc⟩ := exists_open_contDiffOn hF
  set Fa : E → H := fun y => F (a + y) with hFa
  set O : Set E := (fun y => a + y) ⁻¹' u with hO
  have hOo : IsOpen O := hu.preimage (continuous_const.add continuous_id)
  have h0O : (0 : E) ∈ O := by simp [hO, hau]
  have hFaO : ContDiffOn ℝ n Fa O := by
    have : ContDiffOn ℝ n (fun y => a + y) O := (contDiff_const.add contDiff_id).contDiffOn
    exact hc.comp this (fun y hy => hy)
  have hLO : IsOpen (L ⁻¹' O) := hOo.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hFaO hOo.uniqueDiffOn hLO.uniqueDiffOn
    (x := (0 : G)) (by simpa using h0O) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hLO (by simpa using h0O),
    iteratedFDerivWithin_of_isOpen i hOo (by simpa using h0O)] at h
  have e1 : (Fa ∘ L) = fun s => F (a + L s) := rfl
  rw [e1] at h
  rw [h, map_zero, hFa, iteratedFDeriv_comp_add_left, add_zero]

/-- The derivative along a line of an iterated derivative. -/
theorem hasDerivAt_iteratedFDeriv_line {F : E → ℝ} {v : E} {k : ℕ} {t₀ : ℝ}
    (hF : ContDiffAt ℝ (k + 1) F (t₀ • v)) (m : Fin k → E) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k F (t • v) m)
      (iteratedFDeriv ℝ (k + 1) F (t₀ • v) (Fin.cons v m)) t₀ := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k F) (t₀ • v) :=
    hF.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hl : HasDerivAt (fun t : ℝ => t • v) v t₀ := by
    simpa using HasDerivAt.smul_const (hasDerivAt_id t₀) v
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t₀ hl
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ m).hasFDerivAt.comp_hasDerivAt t₀ h1
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact h2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology

/-- The variables `(t, s)`. -/
abbrev E3 : Type := ℝ × (Fin 2 → ℝ)

/-- The direction of `t`. -/
def vT : E3 := (1, 0)

/-- The inclusion of the `s` variables. -/
def inrL : (Fin 2 → ℝ) →L[ℝ] E3 := ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)

/-- The vectors `(1,0), …, (1,0), e₀, e₁` (`k` copies of `(1,0)`). -/
def vecs : (k : ℕ) → Fin (k + 2) → E3
  | 0 => fun i => inrL (Pi.single i 1)
  | k + 1 => Fin.cons vT (vecs k)

/-- `D^{k+2}F(t,0)[(1,0)^k, e₀, e₁]`. -/
def hk (F : E3 → ℝ) (k : ℕ) (t : ℝ) : ℝ := iteratedFDeriv ℝ (k + 2) F (t • vT) (vecs k)

/-- `H(t) = ∂²_s F(t,s)[e₀,e₁]` at `s = 0`. -/
def sliceH (F : E3 → ℝ) (t : ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 (fun s : Fin 2 → ℝ => F (t, s)) 0 (fun i => Pi.single i 1)

theorem tvT_add (t : ℝ) (s : Fin 2 → ℝ) : t • vT + inrL s = (t, s) := by
  simp [vT, inrL]

theorem sliceH_eq {F : E3 → ℝ} {t : ℝ} (hF : ContDiffAt ℝ 2 F (t • vT)) : sliceH F t = hk F 0 t := by
  unfold sliceH hk
  have h := iteratedFDeriv_slice hF inrL (i := 2) le_rfl
  simp only [tvT_add] at h
  rw [h]
  rfl

theorem norm_vT : ‖vT‖ = 1 := by simp [vT]

theorem norm_vecs_le (k : ℕ) (i : Fin (k + 2)) : ‖vecs k i‖ ≤ 1 := by
  induction k with
  | zero =>
    simp only [vecs, inrL, ContinuousLinearMap.inr_apply, Prod.norm_def, norm_zero]
    refine max_le zero_le_one ?_
    rw [Pi.norm_single]; simp
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [vecs, norm_vT]
    · simp only [vecs, Fin.cons_succ]; exact ih j

theorem norm_hk_le (F : E3 → ℝ) (k : ℕ) (t : ℝ) :
    ‖hk F k t‖ ≤ ‖iteratedFDeriv ℝ (k + 2) F (t • vT)‖ := by
  unfold hk
  refine ((iteratedFDeriv ℝ (k + 2) F (t • vT)).le_opNorm _).trans ?_
  have : ∏ i, ‖vecs k i‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => norm_vecs_le k i)
  calc _ ≤ ‖iteratedFDeriv ℝ (k + 2) F (t • vT)‖ * 1 :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

theorem hasDerivAt_hk {F : E3 → ℝ} {k : ℕ} {t : ℝ} (hF : ContDiffAt ℝ (k + 3) F (t • vT)) :
    HasDerivAt (hk F k) (hk F (k + 1) t) t := by
  have := hasDerivAt_iteratedFDeriv_line (k := k + 2) (v := vT) hF (vecs k)
  exact this

theorem continuous_hk {F : E3 → ℝ} {k : ℕ} (hF : ∀ t : ℝ, ContDiffAt ℝ (k + 2) F (t • vT)) :
    Continuous (hk F k) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨u, hu, htu, hc⟩ := exists_open_contDiffOn (hF t)
  have h1 : ContinuousOn (iteratedFDerivWithin ℝ (k + 2) F u) u :=
    hc.continuousOn_iteratedFDerivWithin le_rfl hu.uniqueDiffOn
  have h2 : ContinuousAt (iteratedFDeriv ℝ (k + 2) F) (t • vT) := by
    have := h1.continuousAt (hu.mem_nhds htu)
    exact this.congr (Filter.eventuallyEq_of_mem (hu.mem_nhds htu)
      (iteratedFDerivWithin_of_isOpen (k + 2) hu))
  have h3 : ContinuousAt (fun s : ℝ => s • vT) t := by fun_prop
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 2) => E3) ℝ (vecs k)).continuous.continuousAt.comp
    (ContinuousAt.comp (f := fun s : ℝ => s • vT) (x := t) h2 h3))

/-- The slice `H` is `C²`, with `H^{(k)} = hk F k` for `k ≤ 2`. -/
theorem sliceH_smooth {F : E3 → ℝ} (hF : ∀ t : ℝ, ContDiffAt ℝ 4 F (t • vT)) :
    ContDiff ℝ 2 (sliceH F) ∧ ∀ k, k ≤ 2 → ∀ t, iteratedDeriv k (sliceH F) t = hk F k t := by
  have hS : sliceH F = hk F 0 := funext fun t => sliceH_eq ((hF t).of_le (by norm_num))
  have d0 : ∀ t, HasDerivAt (hk F 0) (hk F 1 t) t := fun t => hasDerivAt_hk ((hF t).of_le (by norm_num))
  have d1 : ∀ t, HasDerivAt (hk F 1) (hk F 2 t) t := fun t => hasDerivAt_hk ((hF t).of_le (by norm_num))
  have c2 : Continuous (hk F 2) := continuous_hk hF
  have e0 : deriv (hk F 0) = hk F 1 := funext fun t => (d0 t).deriv
  have e1 : deriv (hk F 1) = hk F 2 := funext fun t => (d1 t).deriv
  refine ⟨?_, ?_⟩
  · rw [hS, show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (d0 t).differentiableAt, by simp, ?_⟩
    rw [e0, contDiff_one_iff_deriv]
    exact ⟨fun t => (d1 t).differentiableAt, by rw [e1]; exact c2⟩
  · intro k hk2 t
    rw [hS]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp [iteratedDeriv_one, e0]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, e0, e1]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Faà di Bruno's bound at a point.** -/
theorem norm_iteratedFDeriv_comp_le_at_Ward {g : F → G} {f : E → F} {x : E} {n : ℕ}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * C * D ^ n := by
  obtain ⟨U, hUo, hxU, hgU⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hg
  obtain ⟨V, hVo, hxV, hfV⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hf
  have hpre : f ⁻¹' U ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (hUo.mem_nhds hxU)
  obtain ⟨S, hSsub, hSo, hxS⟩ := mem_nhds_iff.1 (Filter.inter_mem hpre (hVo.mem_nhds hxV))
  have hfS : ContDiffOn ℝ n f S := hfV.mono fun y hy => (hSsub hy).2
  have hmaps : MapsTo f S U := fun y hy => (hSsub hy).1
  have key := norm_iteratedFDerivWithin_comp_le hgU hfS le_rfl hUo.uniqueDiffOn hSo.uniqueDiffOn hmaps hxS
    (C := C) (D := D) (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ hUo hxU]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen _ hSo hxS]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen _ hSo hxS] at key

/-- The iterated derivative of `u ↦ φ (p + L u)`, `φ` of class `C^j` at `p + L x`, any codomain. -/
theorem iteratedFDeriv_comp_affine' {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E → F} {p : E} {j : ℕ} (L : E' →L[ℝ] E) {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) :
    iteratedFDeriv ℝ j (fun u => φ (p + L u)) x =
      (iteratedFDeriv ℝ j φ (p + L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hUo, hpU, hU⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hφ
  set V : Set E := (fun z => p + z) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_const.add continuous_id)
  have hψ : ContDiffOn ℝ j (fun z => φ (p + z)) V :=
    hU.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hxV : L x ∈ V := hpU
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hψ hVo.uniqueDiffOn hW.uniqueDiffOn hxV le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hW hxV, iteratedFDerivWithin_of_isOpen _ hVo hxV,
    iteratedFDeriv_comp_add_left] at key
  exact key

theorem norm_iteratedFDeriv_comp_affine_le {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E → F} {p : E} {j : ℕ} (L : E' →L[ℝ] E) {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) :
    ‖iteratedFDeriv ℝ j (fun u => φ (p + L u)) x‖ ≤ ‖iteratedFDeriv ℝ j φ (p + L x)‖ * ‖L‖ ^ j := by
  rw [iteratedFDeriv_comp_affine' L hφ]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- `‖D^k D^m H(x)‖ = ‖D^{k+m} H(x)‖`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv_Ward (x : E) (m : ℕ) :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E → F),
      ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m H) x‖ = ‖iteratedFDeriv ℝ (k + m) H x‖ := by
  induction m with
  | zero =>
      intro k F _ _ H
      rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
      rfl
  | succ m ih =>
      intro k F _ _ H
      have h1 : iteratedFDeriv ℝ (m + 1) H =
          (continuousMultilinearCurryRightEquiv' ℝ m E F).symm ∘ (iteratedFDeriv ℝ m (fderiv ℝ H)) := by
        funext y
        exact iteratedFDeriv_succ_eq_comp_right
      rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
        (g := (continuousMultilinearCurryRightEquiv' ℝ m E F).symm) (f := iteratedFDeriv ℝ m (fderiv ℝ H)),
        ih k (fderiv ℝ H), norm_iteratedFDeriv_fderiv]
      rfl

/-- The derivatives of a function with values in a finite product are bounded by those of the components. -/
theorem norm_iteratedFDeriv_pi_le_Ward {ι : Type} [Fintype ι] {Fp : E → ι → F} {x : E} {n i : ℕ}
    (hF : ContDiffAt ℝ n Fp x) (hi : i ≤ n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ f, ‖iteratedFDeriv ℝ i (fun y => Fp y f) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ i Fp x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB0 fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f => ?_
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) f).iteratedFDeriv_comp_left hF
    (i := i) (by exact_mod_cast hi)
  have h2 : (iteratedFDeriv ℝ i Fp x v) f = iteratedFDeriv ℝ i (fun y => Fp y f) x v := by
    rw [show (fun y => Fp y f) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) f) ∘ Fp from rfl, h]
    rfl
  rw [h2]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hB f) (by positivity))

/-- Evaluation of multilinear maps at a fixed vector, as a continuous linear map of the normed space. -/
def evalL {m : ℕ} (v : Fin m → E) : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun M => M v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖) fun M => by
      simpa [mul_comm] using M.le_opNorm v

theorem evalL_apply {m : ℕ} (v : Fin m → E) (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) :
    evalL v M = M v := rfl

theorem norm_evalL_le {m : ℕ} (v : Fin m → E) : ‖(evalL v : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ] F)‖ ≤
    ∏ i, ‖v i‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- `logSU` as a function of the matrix: `skewPart ∘ logSeries`. -/
def logM (N : ℕ) (M : YMFlow.Lib.SUChart.Mat N) : Lie N := skewPart (logSeries M)

theorem logSU_eq_logM (V : SU N) : logSU V = logM N (V : YMFlow.Lib.SUChart.Mat N) := rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {Ix : Type}

/-- The slice of `F` at `B` along the fields `X i`. -/
def sliceX (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k : ℕ} (X : Fin k → (Ix → Lie N))
    (t : Fin k → ℝ) : ℝ :=
  F (B + ∑ i, t i • X i)

theorem sum_embL {m K : ℕ} (ι : Fin m → Fin K) (u : Fin m → ℝ) (X : Fin K → (Ix → Lie N)) :
    ∑ i, YMFlow.Lib.Misc.embL ι u i • X i = ∑ l, u l • X (ι l) := by
  simp only [YMFlow.Lib.Misc.embL_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [ite_smul]

theorem sliceX_sub (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {m K : ℕ}
    (X : Fin K → (Ix → Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ) :
    sliceX F (B + ∑ i, p i • X i) (X ∘ ι) = fun u => sliceX F B X (p + YMFlow.Lib.Misc.embL ι u) := by
  funext u
  simp only [sliceX, Function.comp_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_embL,
    add_assoc]

/-- The derivative of a slice at a shifted base point along a sub-family. -/
theorem iteratedFDeriv_sliceX_sub (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {m K j : ℕ}
    (X : Fin K → (Ix → Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ j (sliceX F B X) p) (v : Fin j → Fin m → ℝ) :
    iteratedFDeriv ℝ j (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 v =
      iteratedFDeriv ℝ j (sliceX F B X) p (fun l => YMFlow.Lib.Misc.embL ι (v l)) := by
  rw [sliceX_sub]
  have h' : ContDiffAt ℝ j (sliceX F B X) (p + YMFlow.Lib.Misc.embL ι 0) := by simpa using h
  rw [iteratedFDeriv_comp_affine (YMFlow.Lib.Misc.embL ι) h']
  simp

theorem iteratedFDeriv_sliceX_sub_ev (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {m K : ℕ}
    (X : Fin K → (Ix → Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ m (sliceX F B X) p) :
    iteratedFDeriv ℝ m (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 (YMFlow.Lib.Misc.ev m) =
      iteratedFDeriv ℝ m (sliceX F B X) p (fun l => Pi.single (ι l) 1) := by
  rw [iteratedFDeriv_sliceX_sub F B X ι p h]
  simp [YMFlow.Lib.Misc.embL_single]

theorem contDiffAt_sliceX_sub (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {m K : ℕ} {j : ℕ∞}
    (X : Fin K → (Ix → Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ j (sliceX F B X) p) :
    ContDiffAt ℝ j (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 := by
  rw [sliceX_sub]
  exact contDiffAt_comp_affine (YMFlow.Lib.Misc.embL ι) (by simpa using h)

theorem sum_single_smul {K : ℕ} (i₀ : Fin K) (s : ℝ) (X : Fin K → (Ix → Lie N)) :
    ∑ i, (Pi.single i₀ s : Fin K → ℝ) i • X i = s • X i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- **The first direction as a derivative in one variable.** -/
theorem hasDerivAt_cons (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k : ℕ}
    (X : Fin (k + 1) → (Ix → Lie N)) (h : ContDiffAt ℝ (k + 1) (sliceX F B X) 0) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k (sliceX F (B + s • X 0) (Fin.tail X)) 0 (YMFlow.Lib.Misc.ev k))
      (iteratedFDeriv ℝ (k + 1) (sliceX F B X) 0 (YMFlow.Lib.Misc.ev (k + 1))) 0 := by
  set φ := sliceX F B X
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ) 0 :=
    (h.iteratedFDeriv_right (m := 1) (i := k) (by simp [add_comm])).differentiableAt one_ne_zero
  have hl : HasDerivAt (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ))
      (Pi.single 0 1 : Fin (k + 1) → ℝ) 0 := by
    have e : (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ)) =
        fun s => s • (Pi.single 0 1 : Fin (k + 1) → ℝ) := by
      funext s j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    rw [e]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin (k + 1) → ℝ)
  have hψ := ((hd.hasFDerivAt.continuousMultilinear_apply_const (fun l : Fin k =>
    (Pi.single l.succ 1 : Fin (k + 1) → ℝ))).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp))
  have heq : iteratedFDeriv ℝ (k + 1) φ 0 (YMFlow.Lib.Misc.ev (k + 1)) =
      ((fderiv ℝ (iteratedFDeriv ℝ k φ) 0).flipMultilinear fun l : Fin k =>
        (Pi.single l.succ 1 : Fin (k + 1) → ℝ)) (Pi.single 0 1) := by
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [heq]
  refine hψ.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in nhds (0 : Fin (k + 1) → ℝ), ContDiffAt ℝ k φ y :=
    (h.of_le (by norm_cast; omega)).eventually (by simp)
  have hc : Filter.Tendsto (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ)) (nhds 0) (nhds 0) := by
    have := hl.continuousAt.tendsto
    simpa using this
  filter_upwards [hc.eventually hev] with s hs
  have e1 := iteratedFDeriv_sliceX_sub_ev F B X Fin.succ (Pi.single 0 s) hs
  rw [sum_single_smul] at e1
  simp only [Function.comp_apply]
  exact e1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
variable (p : BlockParams) (Lc Lf : ℕ+) (Kk : Kern)

/-- The gradient of `Y₀(·, B)` at `A`, at the link `e'`. -/
def Pfield (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (e' : Link (Torus Lf)) :
    Lie N :=
  (1 / 2 : ℝ) • ∑ e'', (perKern Lf Lf Kk e' e'' + perKern Lf Lf Kk e'' e') • A e'' -
    ∑ f, TbT p Lc Lf f e' • (B f - ∑ e'', TbT p Lc Lf f e'' • A e'')

/-- `Y₀` written with the kernels. -/
def Y0K (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  (∑ e, ∑ e', perKern Lf Lf Kk e e' * inner ℝ (A e) (A e')) / 2 +
    (∑ f, ‖B f - ∑ e, TbT p Lc Lf f e • A e‖ ^ 2) / 2

theorem hasDerivAt_Y0K (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (e' : Link (Torus Lf)) (v : Lie N) :
    HasDerivAt (fun t : ℝ => Y0K p Lc Lf Kk (A + t • atLink e' v) B)
      (inner ℝ (Pfield p Lc Lf Kk A B e') v) 0 := by
  classical
  set δ : Field (Torus Lf) (Lie N) := atLink e' v with hδ
  set K := perKern Lf Lf Kk with hKd
  set T := TbT p Lc Lf with hTd
  have hl : ∀ e, HasDerivAt (fun t : ℝ => A e + t • δ e) (δ e) 0 := fun e => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ e)).const_add (A e)
  have hs : ∀ f, ∑ e, T f e • δ e = T f e' • v := by
    intro f
    rw [Finset.sum_eq_single e']
    · simp [δ, atLink]
    · intro e _ he; simp [δ, atLink, he]
    · simp
  have hT : ∀ f, HasDerivAt (fun t : ℝ => B f - ∑ e, T f e • (A e + t • δ e))
      (-(T f e' • v)) 0 := by
    intro f
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (hl e).const_smul (T f e)
    exact ((hasDerivAt_const (0 : ℝ) (B f)).sub h).congr_deriv (by rw [hs]; simp)
  have hK : HasDerivAt (fun t : ℝ => ∑ e, ∑ e'', K e e'' * inner ℝ (A e + t • δ e) (A e'' + t • δ e''))
      (∑ e, ∑ e'', K e e'' * (inner ℝ (A e) (δ e'') + inner ℝ (δ e) (A e''))) 0 := by
    refine HasDerivAt.fun_sum fun e _ => HasDerivAt.fun_sum fun e'' _ => ?_
    exact (((hl e).inner ℝ (hl e'')).const_mul (K e e'')).congr_deriv (by simp)
  have hN : HasDerivAt (fun t : ℝ => ∑ f, ‖B f - ∑ e, T f e • (A e + t • δ e)‖ ^ 2)
      (∑ f, 2 * inner ℝ (B f - ∑ e, T f e • A e) (-(T f e' • v))) 0 := by
    refine HasDerivAt.fun_sum fun f _ => ?_
    exact (hT f).norm_sq.congr_deriv (by simp)
  have hY : (fun t : ℝ => Y0K p Lc Lf Kk (A + t • atLink e' v) B) = fun t =>
      (∑ e, ∑ e'', K e e'' * inner ℝ (A e + t • δ e) (A e'' + t • δ e'')) / 2 +
        (∑ f, ‖B f - ∑ e, T f e • (A e + t • δ e)‖ ^ 2) / 2 := by
    funext t; rfl
  rw [hY]
  refine ((hK.div_const 2).add (hN.div_const 2)).congr_deriv ?_
  -- the value of the derivative
  have h1 : ∀ e, ∑ e'', K e e'' * inner ℝ (A e) (δ e'') = K e e' * inner ℝ (A e) v := by
    intro e
    rw [Finset.sum_eq_single e']
    · simp [δ, atLink]
    · intro e'' _ he; simp [δ, atLink, he]
    · simp
  have h2 : ∑ e, ∑ e'', K e e'' * inner ℝ (δ e) (A e'') = ∑ e'', K e' e'' * inner ℝ v (A e'') := by
    rw [Finset.sum_eq_single e']
    · simp [δ, atLink]
    · intro e _ he; simp [δ, atLink, he]
    · simp
  simp only [mul_add, Finset.sum_add_distrib, h1, h2]
  unfold Pfield
  rw [inner_sub_left, inner_smul_left, sum_inner, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, inner_neg_right,
    inner_smul_right, add_mul, Finset.sum_add_distrib]
  have h3 : ∀ e'', inner ℝ v (A e'') = inner ℝ (A e'') v := fun e'' => real_inner_comm _ _
  simp only [h3, hKd, hTd, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
variable (p : BlockParams) (Lc Lf : ℕ+) (Kk : Kern)
variable {p Lc Lf Kk}

theorem sum_free {M : Type*} [AddCommMonoid M] (g : Link (Torus Lf) → M)
    (hg : ∀ e, inTreeT p.b e → g e = 0) : ∑ e, g e = ∑ e' : FreeT p.b Lf, g e'.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => ¬ inTreeT p.b e) g]
  have : ∑ i : {x // ¬¬inTreeT p.b x}, g i.1 = 0 :=
    Finset.sum_eq_zero fun i _ => hg i.1 (not_not.mp i.2)
  rw [this, add_zero]

theorem stepMatT_apply (e' e'' : FreeT p.b Lf) :
    stepMatT p Lc Lf Kk e' e'' =
      perKern Lf Lf Kk e'.1 e''.1 + ∑ f, TbT p Lc Lf f e'.1 * TbT p Lc Lf f e''.1 := by
  simp [stepMatT, KMat, TbMat, Matrix.mul_apply]

theorem perKern_symm (hPD : (stepMatT p Lc Lf Kk).PosDef) (e' e'' : FreeT p.b Lf) :
    perKern Lf Lf Kk e''.1 e'.1 = perKern Lf Lf Kk e'.1 e''.1 := by
  have h := congrFun (congrFun hPD.isHermitian e' ) e''
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  rw [stepMatT_apply, stepMatT_apply] at h
  have hc : ∑ f, TbT p Lc Lf f e''.1 * TbT p Lc Lf f e'.1 =
      ∑ f, TbT p Lc Lf f e'.1 * TbT p Lc Lf f e''.1 :=
    Finset.sum_congr rfl fun f _ => mul_comm _ _
  linarith

/-- `P_{e'} = (M A)_{e'} - (T̄* B)_{e'}` for `A` vanishing on the tree. -/
theorem Pfield_eq (hPD : (stepMatT p Lc Lf Kk).PosDef) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT p.b e → A e = 0) (e' : FreeT p.b Lf) :
    Pfield p Lc Lf Kk A B e'.1 =
      ∑ e'' : FreeT p.b Lf, stepMatT p Lc Lf Kk e' e'' • A e''.1 -
        ∑ f, TbT p Lc Lf f e'.1 • B f := by
  unfold Pfield
  rw [sum_free (p := p) _ (fun e he => by simp [hA e he])]
  have h1 : ∀ f, ∑ e'', TbT p Lc Lf f e'' • A e'' = ∑ e'' : FreeT p.b Lf, TbT p Lc Lf f e''.1 • A e''.1 :=
    fun f => sum_free (p := p) _ (fun e he => by simp [hA e he])
  simp only [h1, stepMatT_apply, add_smul, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  simp only [perKern_symm hPD]
  rw [Finset.sum_comm (γ := Link (Torus Lc)), ← two_smul ℝ, smul_smul]
  norm_num
  abel

/-- `Σ_{e' ∉ 𝒯} Γ^Λ(e,e') P_{e'} = A_e - (J^Λ B)_e` for `A` vanishing on the tree and `e ∉ 𝒯`. -/
theorem sum_gamma_Pfield (hPD : (stepMatT p Lc Lf Kk).PosDef) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT p.b e → A e = 0) (e : FreeT p.b Lf) :
    ∑ e' : FreeT p.b Lf, gammaT p Lc Lf Kk e.1 e'.1 • Pfield p Lc Lf Kk A B e'.1 =
      A e.1 - ∑ f, jmapT p Lc Lf Kk e.1 f • B f := by
  have hG : ∀ e' : FreeT p.b Lf, gammaT p Lc Lf Kk e.1 e'.1 = (stepMatT p Lc Lf Kk)⁻¹ e e' := by
    intro e'; simp [gammaT, e.2, e'.2]
  have hinv : (stepMatT p Lc Lf Kk)⁻¹ * stepMatT p Lc Lf Kk = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)
  have hJ : ∀ f, jmapT p Lc Lf Kk e.1 f =
      ∑ e' : FreeT p.b Lf, (stepMatT p Lc Lf Kk)⁻¹ e e' * TbT p Lc Lf f e'.1 := by
    intro f
    unfold jmapT
    rw [sum_free (p := p) _ (fun e' he' => by simp [gammaT, he'])]
    simp only [hG]
  simp only [hG, Pfield_eq hPD A B hA, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
    hJ, Finset.sum_smul]
  rw [Finset.sum_comm (γ := FreeT p.b Lf), Finset.sum_comm (γ := Link (Torus Lc))]
  congr 1
  have h3 : ∀ e'' : FreeT p.b Lf, ∑ e' : FreeT p.b Lf,
      ((stepMatT p Lc Lf Kk)⁻¹ e e' * stepMatT p Lc Lf Kk e' e'') • A e''.1 =
      (if e = e'' then (1 : ℝ) else 0) • A e''.1 := by
    intro e''
    rw [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply]
  simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem continuous_Pfield (B : Field (Torus Lc) (Lie N)) (e' : Link (Torus Lf)) :
    Continuous fun A : Field (Torus Lf) (Lie N) => Pfield p Lc Lf Kk A B e' := by
  unfold Pfield
  fun_prop

theorem contDiff_Y0K (B : Field (Torus Lc) (Lie N)) :
    ContDiff ℝ 1 fun A : Field (Torus Lf) (Lie N) => Y0K p Lc Lf Kk A B := by
  unfold Y0K
  have hap : ∀ e, ContDiff ℝ 1 fun A : Field (Torus Lf) (Lie N) => A e := fun e =>
    contDiff_apply ℝ (Lie N) e
  refine ((ContDiff.sum fun e _ => ContDiff.sum fun e' _ =>
    contDiff_const.mul ((hap e).inner ℝ (hap e'))).div_const 2).add
    ((ContDiff.sum fun f _ => ?_).div_const 2)
  exact (contDiff_const.sub (ContDiff.sum fun e _ => (hap e).const_smul _)).norm_sq ℝ

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

theorem dirDeriv_Y0 (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e' : Link (Torus (F.side m))) (v : Lie N) :
    dirDeriv (fun A => F.Y0 m hm1 A B) A ![e'] ![v] =
      inner ℝ (Pfield K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) A B e') v := by
  rw [fin1_eq, fin1_eq]
  exact dirDeriv_one _ _ _ _ (hasDerivAt_Y0K _ _ _ _ A B e' v)

theorem contDiff_Y0 (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ContDiff ℝ 1 fun A => F.Y0 m hm1 A B :=
  contDiff_Y0K (p := K.params) (Lc := F.side (m + 1)) (Lf := F.side m) (Kk := F.Kt m hm1.prev) B

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {b : ℕ} {Lc Lf : ℕ+}

theorem inTreeT_iff (x : Pt (Torus Lf)) (i : Dir) :
    inTreeT b (x, i) ↔ (x i).val % b + 1 < b ∧ ∀ l : Dir, i < l → (x l).val % b = 0 := by
  unfold inTreeT inTree liftLink liftPt
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun l hl => ?_⟩
    have := h2 l hl
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun l hl => ?_⟩
    have := h2 l hl
    omega

theorem succ_val_lt (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (i : Dir)
    (hx : (x i).val % b + 1 < b) : (x i).val + 1 < Lf := by
  have hlt : (x i).val < (Lf : ℕ) := ZMod.val_lt _
  by_contra hcon
  have heq : (x i).val + 1 = (Lf : ℕ) := by omega
  have : ((x i).val + 1) % b = 0 := by
    rw [heq, h]
    exact Nat.mul_mod_right _ _
  have h2 : ((x i).val + 1) % b = (x i).val % b + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem val_add_unit (x : Pt (Torus Lf)) (i : Dir) (hv : (x i).val + 1 < (Lf : ℕ)) (α : Dir) :
    ((x + (unit i : Pt (Torus Lf))) α).val = if α = i then (x i).val + 1 else (x α).val := by
  by_cases hα : α = i
  · subst hα
    simp only [Pi.add_apply, unit, Pi.single_eq_same, if_true]
    have : x α + 1 = (((x α).val + 1 : ℕ) : Torus Lf) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast_of_lt hv]
  · simp [unit, hα]

theorem cellBase_add_unit (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (i : Dir)
    (hx : (x i).val % b + 1 < b) : cellBase b (x + (unit i : Pt (Torus Lf))) = (cellBase b x : Pt (Torus Lc)) := by
  have hv := succ_val_lt h x i hx
  have hb := YMFlow.Lib.Misc.b_pos h
  funext α
  simp only [cellBase, val_add_unit x i hv α]
  by_cases hα : α = i
  · subst hα
    simp only [if_true]
    congr 1
    have h1 : ((x α).val + 1) / b = (x α).val / b := by
      have := Nat.div_add_mod (x α).val b
      have h2 : ((x α).val + 1) = (x α).val % b + 1 + b * ((x α).val / b) := by omega
      rw [h2, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx]
      simp
    rw [h1]
  · simp [hα]

theorem cellOff_add_unit (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (i : Dir)
    (hx : (x i).val % b + 1 < b) :
    cellOff b (x + (unit i : Pt (Torus Lf))) = cellOff b x + (unit i : Pt ℤ) := by
  have hv := succ_val_lt h x i hx
  funext α
  have hα := val_add_unit x i hv α
  have e : cellOff b (x + (unit i : Pt (Torus Lf))) α =
      ((((x + (unit i : Pt (Torus Lf))) α).val % b : ℕ) : ℤ) := rfl
  have e2 : (cellOff b x + (unit i : Pt ℤ)) α = (((x α).val % b : ℕ) : ℤ) + (unit i : Pt ℤ) α := rfl
  rw [e, e2, hα]
  by_cases hαi : α = i
  · subst hαi
    have h2 : ((x α).val + 1) % b = (x α).val % b + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [if_true, h2, unit, Pi.single_eq_same]
    push_cast
    rfl
  · simp [hαi, unit]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow

theorem tsum_link (g : Link ℤ → ℝ) (hg : Summable g) :
    ∑' e, g e = ∑ i : Dir, ∑' x : Pt ℤ, g (x, i) := by
  rw [hg.tsum_prod]
  rw [tsum_congr fun x => tsum_fintype (fun i : Dir => g (x, i))]
  rw [Summable.tsum_finsetSum fun i _ => ?_]
  exact hg.comp_injective fun a b h => (Prod.mk.inj h).1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow

/-- The corner `s_α = (r_0, …, r_{α-1}, 0, …, 0)` of the path to `r`. -/
def sPt (r : Pt ℤ) (α : Dir) : Pt ℤ := fun l => if l < α then r l else 0

/-- The links of the path: `(s_α + t e_α, α)`, `t < r_α`. -/
def pathL (r : Pt ℤ) (α : Dir) (t : ℕ) : Link ℤ := (sPt r α + (t : ℤ) • unit α, α)

/-- The sum of a field along the path from the corner `0` to `r`. -/
def pathSum (r : Pt ℤ) (A : Field ℤ ℝ) : ℝ :=
  ∑ α, ∑ t ∈ Finset.range (r α).toNat, A (pathL r α t)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {b : ℕ} {Lc Lf : ℕ+}

theorem coarsePt_add_proj (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (z : Pt ℤ) :
    coarsePt h (y + proj Lc z) = coarsePt h y + proj Lf (coarseZ b z) := by
  funext α
  have hy : y α = (((y α).val : ℤ) : Torus Lc) := by simp
  have e1 : y α + (z α : Torus Lc) = ((((y α).val : ℤ) + z α : ℤ) : Torus Lc) := by
    push_cast; simp
  simp only [coarsePt, Pi.add_apply, proj, coarseZ]
  rw [e1, YMFlow.Lib.Misc.coarse_cast h]
  push_cast
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [Fintype ι] [FiniteDimensional ℝ W] in
theorem hasFDerivAt_XX (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (θ : ℝ) (x : EuclideanSpace ℝ ι)
    (A : W) :
    HasFDerivAt (fun A' : W => XX A' J T θ x) (θ • ContinuousLinearMap.id ℝ W) A := by
  unfold XX
  have h := ((hasFDerivAt_id (𝕜 := ℝ) A).const_smul θ).add_const ((1 - θ) • J + Real.sqrt (1 - θ ^ 2) • T x)
  convert h using 1
  · ext A'; simp [add_assoc]

/-- The derivative at `A0` for a fixed `θ ∈ [0,1]`. -/
theorem hasFDerivAt_gint1 (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ} {q : ℕ} (hb : PB Ψ C q) (hb' : PB (fderiv ℝ Ψ) C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A0 : W) :
    HasFDerivAt (fun A' => ∫ x, Ψ (XX A' J T θ x) ∂μ)
      (∫ x, θ • fderiv ℝ Ψ (XX A0 J T θ x) ∂μ) A0 := by
  have hcΨ : Continuous Ψ := hΨ.continuous
  have hcd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    have : ‖A'‖ ≤ ‖A0‖ + 1 := by
      have := norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 (le_of_lt (mem_ball_iff_norm.1 hA')))
      rw [mem_ball_iff_norm] at hA'
      have := norm_sub_norm_le A' A0
      linarith
    linarith
  have hR0 : ‖A0‖ + ‖J‖ + ‖T‖ ≤ R := hRb A0 (mem_ball_self one_pos)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ) (H := W) (s := ball A0 1)
    (F := fun A' x => Ψ (XX A' J T θ x)) (F' := fun A' x => θ • fderiv ℝ Ψ (XX A' J T θ x)) (ball_mem_nhds A0 one_pos)
    (bound := fun x : EuclideanSpace ℝ ι => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun A' =>
      (hcΨ.comp (by unfold XX; fun_prop)).aestronglyMeasurable
  · exact integrable_of_poly μ ((hcΨ.comp (continuous_XX_x A0 J T θ)).aestronglyMeasurable) (C * (1 + R) ^ q) q
      fun x => by rw [mul_assoc]; exact PB_XX hb h0 h1 hR0 x
  · exact Continuous.aestronglyMeasurable
      (f := fun x => θ • fderiv ℝ Ψ (XX A0 J T θ x))
      ((hcd.comp (continuous_XX_x A0 J T θ)).const_smul θ)
  · refine ae_of_all _ fun x A' hA' => ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    refine le_trans ?_ (PB_XX hb' h0 h1 (hRb A' hA') x)
    have := norm_nonneg (fderiv ℝ Ψ (XX A' J T θ x))
    nlinarith
  · exact (integrable_poly μ q).const_mul ((1 + R) ^ q) |>.const_mul C |> fun h => by
      simpa [mul_assoc] using h
  · refine ae_of_all _ fun x A' _ => ?_
    have h := (hΨ.differentiable one_ne_zero (XX A' J T θ x)).hasFDerivAt.comp A' (hasFDerivAt_XX J T θ x A')
    have h2 : θ • fderiv ℝ Ψ (XX A' J T θ x) =
        (fderiv ℝ Ψ (XX A' J T θ x)).comp (θ • ContinuousLinearMap.id ℝ W) := by
      ext u; simp
    rw [h2]
    exact h

end YMFlow.Lib.Taylor
