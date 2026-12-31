module

public import YMFlow.Lib.Laplace.RQ2
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tools for the expansion in `s`: cutoffs, a uniform lower bound near `s = 0`, uniform Taylor bounds

Taken from `YMFlow.M3.Proofs.Reproduction.LapExp`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.Lib.Laplace

/-- A function smooth on an open set, multiplied by a smooth cutoff supported in it, is smooth. -/
theorem contDiff_cutoff_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {θ g : X → ℝ}
    {W : Set X} (hW : IsOpen W) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g W) (hsupp : tsupport θ ⊆ W) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => θ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hθ.contDiffAt.mul (hg.contDiffAt (hW.mem_nhds hx))
  · have h0 : θ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    have h1 : (fun x => θ x * g x) =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      h0.mono fun y hy => by simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- A continuous function positive on `K × {0}` (`K` compact) is uniformly positive on `K × [-s₀, s₀]`. -/
theorem exists_lower_near_zero {P : Type} [TopologicalSpace P] {M : P × ℝ → ℝ} {U : Set (P × ℝ)}
    (hU : IsOpen U) (hM : ContinuousOn M U) {K : Set P} (hK : IsCompact K)
    (hKU : ∀ B ∈ K, (B, (0 : ℝ)) ∈ U) (hpos : ∀ B ∈ K, 0 < M (B, 0)) :
    ∃ m₀ s₀ : ℝ, 0 < m₀ ∧ 0 < s₀ ∧ ∀ B ∈ K, ∀ s : ℝ, |s| ≤ s₀ → (B, s) ∈ U ∧ m₀ ≤ M (B, s) := by
  rcases K.eq_empty_or_nonempty with hKe | hne
  · exact ⟨1, 1, one_pos, one_pos, fun B hB => by simp [hKe] at hB⟩
  have hc0 : ContinuousOn (fun B => M (B, 0)) K :=
    hM.comp (continuous_id.prodMk continuous_const).continuousOn fun B hB => hKU B hB
  obtain ⟨B₀, hB₀, hmin⟩ := hK.exists_isMinOn hne hc0
  have hm : 0 < M (B₀, 0) := hpos B₀ hB₀
  have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ B ∈ K, (B, s) ∈ U ∧ M (B₀, 0) / 2 < M (B, s) := by
    refine hK.eventually_forall_of_forall_eventually fun B hB => ?_
    have hBU := hKU B hB
    have hle : M (B₀, 0) ≤ M (B, 0) := hmin hB
    have hcont : ContinuousAt M (B, 0) := hM.continuousAt (hU.mem_nhds hBU)
    have hU' : ∀ᶠ q in nhds (B, (0 : ℝ)), q ∈ U := hU.mem_nhds hBU
    have h1 : ∀ᶠ q in nhds (B, (0 : ℝ)), q ∈ U ∧ M (B₀, 0) / 2 < M q :=
      hU'.and (hcont.eventually (lt_mem_nhds (by linarith)))
    have hsw : Filter.Tendsto (fun z : ℝ × P => (z.2, z.1)) (nhds ((0 : ℝ), B)) (nhds (B, 0)) :=
      continuous_swap.tendsto ((0 : ℝ), B)
    exact hsw.eventually h1
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨M (B₀, 0) / 2, ε / 2, by linarith, by linarith, fun B hB s hs => ?_⟩
  have h := hεs (show dist s 0 < ε by rw [Real.dist_eq, sub_zero]; linarith) B hB
  exact ⟨h.1, h.2.le⟩

section Slice

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem norm_iteratedDeriv_slice_le {G : P × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (B : P) (s : ℝ) (k : ℕ) :
    ‖iteratedDeriv k (fun s => G (B, s)) s‖ ≤ ‖iteratedFDeriv ℝ k G (B, s)‖ := by
  have h : (fun s => G (B, s)) = (fun w => G ((B, 0) + w)) ∘ (ContinuousLinearMap.inr ℝ P ℝ) := by
    funext s; simp
  have hG' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : P × ℝ => G ((B, 0) + w)) :=
    hG.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG' s
    (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  set D := iteratedFDeriv ℝ k G (B, s)
  have hinr : ∏ _i : Fin k, ‖(ContinuousLinearMap.inr ℝ P ℝ : ℝ →L[ℝ] P × ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_inr_le_one ℝ P ℝ
  calc ‖(D.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P ℝ) fun _ => (1 : ℝ)‖
      ≤ ‖D.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P ℝ‖ * ∏ _i : Fin k, ‖(1 : ℝ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (‖D‖ * ∏ _i : Fin k, ‖(ContinuousLinearMap.inr ℝ P ℝ : ℝ →L[ℝ] P × ℝ)‖) * 1 := by
        rw [norm_one, Finset.prod_const_one]
        exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
          zero_le_one
    _ ≤ ‖D‖ := by
        rw [mul_one]; exact mul_le_of_le_one_right (norm_nonneg _) hinr

/-- **Uniform Taylor bound in `s`** for a smooth `G(B, s)`, `B` in a compact set, `0 ≤ s ≤ s₁`. -/
theorem taylor_slice_bound {G : P × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) {K : Set P}
    (hK : IsCompact K) (s₁ : ℝ) (n : ℕ) :
    ∃ C, ∀ B ∈ K, ∀ s ∈ Icc 0 s₁, |G (B, s) - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k (fun s => G (B, s)) 0 / k.factorial * s ^ k| ≤ C * s ^ (n + 1) := by
  obtain ⟨C, hC0, hC⟩ := bound_upto hG (hK.prod isCompact_Icc : IsCompact (K ×ˢ Icc 0 s₁)) (n + 1)
  refine ⟨C / (n + 1).factorial, fun B hB s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    simp [Finset.sum_range_succ']
  set f : ℝ → ℝ := fun s => G (B, s) with hf
  have hfc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) (ne_of_lt hpos)
    (hfc.contDiffOn.of_le (by exact_mod_cast le_top))
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) s) := by
    rw [uIcc_of_le hpos.le]; exact uniqueDiffOn_Icc hpos
  have htay : taylorWithinEval f n (uIcc 0 s) 0 s =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / k.factorial * s ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hfc.contDiffAt.of_le (by exact_mod_cast le_top))
      left_mem_uIcc, sub_zero, smul_eq_mul]
    ring
  rw [← htay, heq, sub_zero]
  have hx'm : x' ∈ Icc 0 s₁ := by
    rw [uIoo_of_le hpos.le] at hx'
    exact ⟨hx'.1.le, hx'.2.le.trans hs.2⟩
  have hD : |iteratedDeriv (n + 1) f x'| ≤ C :=
    (norm_iteratedDeriv_slice_le hG B x' (n + 1)).trans (hC (n + 1) le_rfl _ (mk_mem_prod hB hx'm))
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1).factorial),
    abs_of_pos (pow_pos hpos _), div_mul_eq_mul_div, mul_div_assoc]
  calc |iteratedDeriv (n + 1) f x'| * (s ^ (n + 1) / ((n + 1).factorial : ℝ))
      ≤ C * (s ^ (n + 1) / ((n + 1).factorial : ℝ)) := by gcongr
    _ = C * s ^ (n + 1) / (n + 1).factorial := by ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The odd `s`-derivatives at `0` of a function even in `s` vanish. -/
theorem iteratedDeriv_slice_odd {G : P × ℝ → ℝ} (hev : ∀ B s, G (B, -s) = G (B, s)) (B : P) {k : ℕ}
    (hk : Odd k) : iteratedDeriv k (fun s => G (B, s)) 0 = 0 := by
  have h := iteratedDeriv_comp_neg k (fun s => G (B, s)) (0 : ℝ)
  simp only [hev, neg_zero, hk.neg_one_pow, smul_eq_mul, neg_one_mul] at h
  linarith

end Slice

end YMFlow.Lib.Laplace
