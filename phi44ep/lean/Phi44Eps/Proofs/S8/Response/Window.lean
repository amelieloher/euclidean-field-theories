module

public import Phi44Eps.Proofs.S8.Response.Law
public import Phi44Eps.Statements.S8.Insertion
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S7.Flow.Proof
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Series.Proof
import Phi44Eps.Proofs.S7.Smooth.Proof
import Phi44Eps.Proofs.S7.Smooth.Series
import Phi44Eps.Proofs.S8.Response.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The flow of a weighted sum of the derivatives in `s`

Paper `paper/phi44eps.tex`, lines 2326–2337. The sum of `W(x) V_n(x)` over the configurations is a `C²` function of `(R,s)` on a rectangle `[R₀,R₂] × [0,s₁]` with `R₀ < R < R₂`, by `FlowEquation.partSmooth`.
Its derivative in `R` is that of the equation of Proposition 7.1, summed with the weight (`hasDerivAt_rSum`). So the derivative in `R` of `∑ W(x) V_n'(x)` is the derivative at `s = 0` of the right side
(`insertion_flow`). The part of the right side with `V_{n+1}` increases with `s`, so its derivative is nonnegative.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.InsertionResponse

/-- A nonnegative weight that grows more slowly than every exponential. -/
@[expose] def IsSlow {m : ℕ} (W : (Fin m → Site) → ℝ) : Prop := (∀ x, 0 ≤ W x) ∧ ∀ c > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, W x ≤ A * Real.exp (c * familyNorm x)

/-- `∑ W(x) V_n(x)` over the families with first point `0`. -/
@[expose] noncomputable def rSum (μ : Measure Field) (n : ℕ) (W : (Fin (2 * n) → Site) → ℝ) : ℝ := ∑' x : PinnedFamily Site (2 * n), W x.1 * signedCumulant μ x.1

/-- `∑ W(x) P(a-b) ∑_B V(B ∪ {a}) V(Bᶜ ∪ {b})`. -/
@[expose] noncomputable def rPairs (μ : Measure Field) (n : ℕ) (P : Site → ℝ) (W : (Fin (2 * n) → Site) → ℝ) : ℝ :=
  ∑' t : PinnedFamily Site (2 * n) × Site × Site, W t.1.1 * (P (t.2.1 - t.2.2) * insertionPairs μ t.1.1 t.2.1 t.2.2)

/-- `∑ W(x) P(a-b) V_{n+1}(x,a,b)`. -/
@[expose] noncomputable def rLoop (μ : Measure Field) (n : ℕ) (P : Site → ℝ) (W : (Fin (2 * n) → Site) → ℝ) : ℝ :=
  ∑' t : PinnedFamily Site (2 * n) × Site × Site, W t.1.1 * (P (t.2.1 - t.2.2) * signedCumulant μ (attachSite (attachSite t.1.1 t.2.1) t.2.2))

/-- `∑ W(x) V_n'(x)`. -/
@[expose] noncomputable def dSum (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (Q : Site → ℝ) (n : ℕ) (W : (Fin (2 * n) → Site) → ℝ) : ℝ :=
  ∑' x : PinnedFamily Site (2 * n), W x.1 * insertedCumulant ε g lam R Q x.1

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {Q : Site → ℝ}

/-! ### The window -/

/-- The lengths with a finite susceptibility form an open set (line 1056; copied from `Proofs/S7/Running/Derivative.lean`). -/
theorem finite_nhds (h : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ∀ᶠ r in 𝓝 R, 0 < r ∧ cutSusceptibility ε g lam r < ⊤ := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h.1, h.2.1.trans (by norm_num)⟩
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have hp : ParamsConverge (𝓝 R) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal R) := by
    refine ⟨hpos.mono fun r hr => ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hr⟩, ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hR⟩, tendsto_const_nhds, tendsto_const_nhds,
      ENNReal.continuous_ofReal.tendsto R, fun _ => tendsto_const_nhds, fun hg => ?_⟩
    simp only [hg, ite_true]
    exact tendsto_const_nhds
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ').1 ℝ (𝓝 R) _ _ _ _ hp).2.2.1.2.1
  filter_upwards [hlim.eventually (gt_mem_nhds hχ'), hpos] with r h1 h2
  exact ⟨h2, (chiTop_ofReal ε g lam h2).symm.trans_lt h1⟩

/-- A window of the flow around `R`. -/
theorem exists_window (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ R₂ > R, ∃ s₁ > 0, IsFlowWindow ε g lam Q R₂ s₁ := by
  obtain ⟨R₂, ⟨h1, h2⟩, h3⟩ := (((finite_nhds hp hR hχ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi R ∈ 𝓝[>] R)).exists
  set a := cutChi ε g lam R₂ * ∑' x, Q x with ha
  have ha0 : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg hQ.1)
  have h4 : 0 < 2 * (a + 1) := by positivity
  refine ⟨R₂, h3, 1 / (2 * (a + 1)), by positivity, hp, hQ, h1, h2, by positivity, ?_⟩
  rw [mul_assoc, ← ha, one_div, inv_mul_lt_iff₀ h4]
  linarith

section Smooth

variable {R₂ s₁ R₀ : ℝ} {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ}

private theorem uniqueDiff (hR₀ : R₀ < R₂) (hs₁ : 0 < s₁) : UniqueDiffOn ℝ (Icc R₀ R₂ ×ˢ Icc 0 s₁) := (uniqueDiffOn_Icc hR₀).prod (uniqueDiffOn_Icc hs₁)

/-- `V_n(x)` is of class `C²` on the rectangle, and one series bounds the derivatives up to the order two, with a weight. -/
private theorem smooth_terms (hw : IsFlowWindow ε g lam Q R₂ s₁) (hs₁ : 0 < s₁) (hd : DecaysExponentially Q) (hR₀ : R₀ ∈ Ioo 0 R₂) (hn : 1 ≤ n) :
    (∀ x : Fin (2 * n) → Site, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x) (Icc R₀ R₂ ×ˢ Icc 0 s₁)) ∧
    ∃ c > 0, ∃ M : PinnedFamily Site (2 * n) → ℝ, Summable M ∧ ∀ k ≤ 2, ∀ p ∈ Icc R₀ R₂ ×ˢ Icc 0 s₁, ∀ x : PinnedFamily Site (2 * n),
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p‖ * Real.exp (c * familyNorm x.1) ≤ M x := by
  obtain ⟨h1, h2⟩ := flowEquationSmooth ε g lam Q R₂ s₁ hw hs₁ n hn
  have hsub : Icc R₀ R₂ ×ˢ Icc 0 s₁ ⊆ Ioc 0 R₂ ×ˢ Icc 0 s₁ := prod_mono (fun _ ht => ⟨hR₀.1.trans_le ht.1, ht.2⟩) subset_rfl
  have hu := uniqueDiff hR₀.2 hs₁
  have hu' : UniqueDiffOn ℝ (Ioc 0 R₂ ×ˢ Icc 0 s₁) := (uniqueDiffOn_Ioc 0 R₂).prod (uniqueDiffOn_Icc hs₁)
  refine ⟨fun x => (by exact_mod_cast contDiffOn_infty.1 (h1 x) 2 : ContDiffOn ℝ 2 _ _).mono hsub, ?_⟩
  choose c hc hcQ M hM hb using fun k => h2 k R₀ (Ioo_subset_Ioc_self hR₀)
  have hc0 (k : ℕ) : 0 < c k := hcQ k hd
  refine ⟨min (c 0) (min (c 1) (c 2)), lt_min (hc0 0) (lt_min (hc0 1) (hc0 2)), fun x => M 0 x + (M 1 x + M 2 x), (hM 0).add ((hM 1).add (hM 2)), fun k hk p hp x => ?_⟩
  have hM0 (k : ℕ) : 0 ≤ M k x := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hb k p hp x)
  have h3 : min (c 0) (min (c 1) (c 2)) ≤ c k := by
    interval_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h4 : 0 ≤ familyNorm x.1 := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [iteratedFDerivWithin_subset hsub hu hu' ((h1 x.1).of_le (by exact_mod_cast le_top)) hp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 h4)) (norm_nonneg _)).trans ((hb k p hp x).trans ?_)
  have := hM0 0
  have := hM0 1
  have := hM0 2
  interval_cases k <;> linarith

/-- The weighted sum is of class `C²`, and it can be differentiated term by term. -/
private theorem smooth_sum (hw : IsFlowWindow ε g lam Q R₂ s₁) (hs₁ : 0 < s₁) (hd : DecaysExponentially Q) (hR₀ : R₀ ∈ Ioo 0 R₂) (hn : 1 ≤ n) (hW : IsSlow W) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => rSum (insertedLaw ε g lam p.1 p.2 Q) n W) (Icc R₀ R₂ ×ˢ Icc 0 s₁) ∧ ∀ p ∈ Icc R₀ R₂ ×ˢ Icc 0 s₁, ∀ v : ℝ × ℝ,
      HasSum (fun x : PinnedFamily Site (2 * n) =>
          W x.1 * fderivWithin ℝ (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p v)
        (fderivWithin ℝ (fun p : ℝ × ℝ => rSum (insertedLaw ε g lam p.1 p.2 Q) n W) (Icc R₀ R₂ ×ˢ Icc 0 s₁) p v) := by
  obtain ⟨h1, c, hc, M, hM, hb⟩ := smooth_terms hw hs₁ hd hR₀ hn
  obtain ⟨A, hA, hWA⟩ := hW.2 c hc
  set K := Icc R₀ R₂ ×ˢ Icc 0 s₁
  have hK : Convex ℝ K := (convex_Icc R₀ R₂).prod (convex_Icc 0 s₁)
  have hu : UniqueDiffOn ℝ K := uniqueDiff hR₀.2 hs₁
  let f (x : PinnedFamily Site (2 * n)) (p : ℝ × ℝ) : ℝ := W x.1 * signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1
  have hf (x : PinnedFamily Site (2 * n)) : ContDiffOn ℝ (2 : ℕ) (f x) K := contDiffOn_const.mul (h1 x.1)
  have hfb (x : PinnedFamily Site (2 * n)) (k : ℕ) (hk : k ≤ 2) (p : ℝ × ℝ) (hp : p ∈ K) : ‖iteratedFDerivWithin ℝ k (f x) K p‖ ≤ A * M x := by
    have h2 : iteratedFDerivWithin ℝ k (f x) K p =
        W x.1 • iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p :=
      iteratedFDerivWithin_const_smul_apply (a := W x.1) (((h1 x.1) p hp).of_le (by exact_mod_cast hk)) hu hp
    rw [h2, norm_smul, Real.norm_of_nonneg (hW.1 _)]
    calc _ ≤ A * Real.exp (c * familyNorm x.1) * ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p‖ :=
          mul_le_mul_of_nonneg_right (hWA x.1) (norm_nonneg _)
      _ = A * (‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p‖ * Real.exp (c * familyNorm x.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb k hk p hp x) hA
  have hu' := hM.mul_left A
  refine ⟨FlowSmooth.contDiffOn_tsum (k := 2) hK hu hf hu' hfb, fun p hp v => ?_⟩
  have h3 := FlowSmooth.iteratedFDerivWithin_tsum (k := 2) hK hu hf hu' hfb (j := 1) one_le_two p hp
  have h4 : HasSum (fun x => iteratedFDerivWithin ℝ 1 (f x) K p) (iteratedFDerivWithin ℝ 1 (fun p => ∑' x, f x p) K p) := by
    rw [h3]
    exact (hu'.of_norm_bounded fun x => hfb x 1 one_le_two p hp).hasSum
  have h5 := h4.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ fun _ => v)
  simp only [ContinuousMultilinearMap.apply_apply, iteratedFDerivWithin_one_apply (hu p hp)] at h5
  refine h5.congr_fun fun x => ?_
  have h6 := fderivWithin_const_mul (hu p hp) ((h1 x.1).differentiableOn (by norm_num) p hp) (W x.1)
  change _ = fderivWithin ℝ (fun p : ℝ × ℝ => W x.1 * signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x.1) K p v
  rw [h6]
  rfl

end Smooth

/-! ### The derivatives in `s` -/

variable {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ}

/-- The derivatives in `s` of the cumulants and of their weighted sums, for lengths near `R`. -/
theorem hasDerivWithinAt_cumulant (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) :
    (∀ x : Fin (2 * n) → Site, HasDerivWithinAt (fun s => signedCumulant (insertedLaw ε g lam R s Q) x) (insertedCumulant ε g lam R Q x) (Ici 0) 0) ∧
    ∃ c > 0, Summable fun x : PinnedFamily Site (2 * n) => insertedCumulant ε g lam R Q x.1 * Real.exp (c * familyNorm x.1) := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h1, c, hc, M, hM, hb⟩ := smooth_terms hw hs₁ hd hR₀ hn
  have hmem : R ∈ Icc (R / 2) R₂ := ⟨(half_lt_self hR).le, hR₂.le⟩
  have h2 (x : Fin (2 * n) → Site) := hasDerivWithinAt_slice hs₁ (h1 x) hmem
  have h3 (x : Fin (2 * n) → Site) : insertedCumulant ε g lam R Q x = _ := (h2 x).derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨fun x => (h2 x).congr_deriv (h3 x).symm, c, hc, hM.of_norm_bounded fun x => ?_⟩
  have hp0 : ((R, 0) : ℝ × ℝ) ∈ Icc (R / 2) R₂ ×ˢ Icc 0 s₁ := ⟨hmem, le_rfl, hs₁.le⟩
  have h4 := hb 1 one_le_two (R, 0) hp0 x
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiff hR₀.2 hs₁ _ hp0)] at h4
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, h3]
  refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans h4
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  simp [Prod.norm_def]

theorem hasDerivWithinAt_rSum (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) (hW : IsSlow W) :
    (Summable fun x : PinnedFamily Site (2 * n) => W x.1 * insertedCumulant ε g lam R Q x.1) ∧
    HasDerivWithinAt (fun s => rSum (insertedLaw ε g lam R s Q) n W) (dSum ε g lam R Q n W) (Ici 0) 0 := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h1, -⟩ := smooth_terms (n := n) hw hs₁ hd hR₀ hn
  obtain ⟨h2, h3⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  have hmem : R ∈ Icc (R / 2) R₂ := ⟨(half_lt_self hR).le, hR₂.le⟩
  have h4 := h3 (R, 0) ⟨hmem, le_rfl, hs₁.le⟩ (0, 1)
  have h5 (x : PinnedFamily Site (2 * n)) := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hasDerivWithinAt_slice hs₁ (h1 x.1) hmem)
    ((hasDerivWithinAt_cumulant hp hQ hd hR hχ hn).1 x.1)
  simp only [h5] at h4
  exact ⟨h4.summable, (hasDerivWithinAt_slice hs₁ h2 hmem).congr_deriv h4.tsum_eq.symm⟩

/-- The weighted sums converge for small `s ≥ 0`. -/
theorem eventually_summable (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) (hW : IsSlow W) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), Summable fun x : PinnedFamily Site (2 * n) => W x.1 * signedCumulant (insertedLaw ε g lam R s Q) x.1 := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨-, c, hc, M, hM, hb⟩ := smooth_terms hw hs₁ hd hR₀ hn
  obtain ⟨A, hA, hWA⟩ := hW.2 c hc
  filter_upwards [Icc_mem_nhdsGE hs₁] with s hs
  refine (hM.mul_left A).of_norm_bounded fun x => ?_
  have h1 := hb 0 zero_le_two (R, s) ⟨⟨(half_lt_self hR).le, hR₂.le⟩, hs⟩ x
  rw [norm_iteratedFDerivWithin_zero] at h1
  rw [norm_mul, Real.norm_of_nonneg (hW.1 _)]
  calc _ ≤ A * Real.exp (c * familyNorm x.1) * ‖signedCumulant (insertedLaw ε g lam R s Q) x.1‖ := mul_le_mul_of_nonneg_right (hWA _) (norm_nonneg _)
    _ = A * (‖signedCumulant (insertedLaw ε g lam R s Q) x.1‖ * Real.exp (c * familyNorm x.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hA

/-! ### The derivatives in `R` -/

/-- The sums of the right side of the flow equation, for a kernel `P` that is `Q` or `α d_R K_R`. -/
theorem hasSum_insertionDeriv {R₂ s₁ s : ℝ} (hw : IsFlowWindow ε g lam Q R₂ s₁) (hd : DecaysExponentially Q) (hR : 0 < R) (hR₂ : R ≤ R₂) (hs : s ∈ Icc 0 s₁)
    (hn : 1 ≤ n) (hW : IsSlow W) {P : Site → ℝ} (hP : P = Q ∨ P = flowKernel ε R) :
    (Summable fun t : PinnedFamily Site (2 * n) × Site × Site => W t.1.1 * (P (t.2.1 - t.2.2) * insertionPairs (insertedLaw ε g lam R s Q) t.1.1 t.2.1 t.2.2)) ∧
    (Summable fun t : PinnedFamily Site (2 * n) × Site × Site =>
      W t.1.1 * (P (t.2.1 - t.2.2) * signedCumulant (insertedLaw ε g lam R s Q) (attachSite (attachSite t.1.1 t.2.1) t.2.2))) ∧
    HasSum (fun x : PinnedFamily Site (2 * n) => W x.1 * insertionDeriv (fun a b => P (a - b)) (insertedLaw ε g lam R s Q) x.1)
      (1 / 2 * (rPairs (insertedLaw ε g lam R s Q) n P W - rLoop (insertedLaw ε g lam R s Q) n P W)) := by
  obtain ⟨c, -, hc, M, hM, hb⟩ := flowEquationSeries ε g lam Q R₂ s₁ hw R ⟨hR, hR₂⟩ n hn
  obtain ⟨A, hA, hWA⟩ := hW.2 c (hc hd)
  have h1 (x : PinnedFamily Site (2 * n)) (a b : Site) := hb R ⟨le_rfl, hR₂⟩ s hs P hP x a b
  have h2 (x : PinnedFamily Site (2 * n)) (a b : Site) {u v : ℝ} (hu : |u| ≤ |P (a - b)| * v) (h : |P (a - b)| * v * Real.exp (c * familyNorm x.1) ≤ M (x, a, b)) :
      ‖W x.1 * u‖ ≤ A * M (x, a, b) := by
    rw [norm_mul, Real.norm_of_nonneg (hW.1 _), Real.norm_eq_abs]
    calc W x.1 * |u| ≤ A * Real.exp (c * familyNorm x.1) * (|P (a - b)| * v) := mul_le_mul (hWA _) hu (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
      _ = A * (|P (a - b)| * v * Real.exp (c * familyNorm x.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hA
  have s1 : Summable fun t : PinnedFamily Site (2 * n) × Site × Site => W t.1.1 * (P (t.2.1 - t.2.2) * insertionPairs (insertedLaw ε g lam R s Q) t.1.1 t.2.1 t.2.2) :=
    (hM.mul_left A).of_norm_bounded fun ⟨x, a, b⟩ => h2 x a b (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)) (h1 x a b)
  have s2 : Summable fun t : PinnedFamily Site (2 * n) × Site × Site =>
      W t.1.1 * (P (t.2.1 - t.2.2) * signedCumulant (insertedLaw ε g lam R s Q) (attachSite (attachSite t.1.1 t.2.1) t.2.2)) :=
    (hM.mul_left A).of_norm_bounded fun ⟨x, a, b⟩ => h2 x a b (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)) (h1 x a b)
  refine ⟨s1, s2, ?_⟩
  have h3 := ((s1.sub s2).hasSum.prod_fiberwise fun x => ((s1.sub s2).prod_factor x).hasSum).mul_left (1 / 2)
  rw [s1.tsum_sub s2] at h3
  refine h3.congr_fun fun x => ?_
  rw [insertionDeriv, mul_left_comm, ← tsum_mul_left]
  refine congrArg (1 / 2 * ·) (tsum_congr fun p => ?_)
  ring

/-- **The equation in `R` of a weighted sum**, for small `s ≥ 0`. -/
private theorem hasDerivAt_rSum (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) (hW : IsSlow W) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), HasDerivAt (fun r => rSum (insertedLaw ε g lam r s Q) n W)
      (R⁻¹ * (1 / 2 * (rPairs (insertedLaw ε g lam R s Q) n (flowKernel ε R) W - rLoop (insertedLaw ε g lam R s Q) n (flowKernel ε R) W))) R := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h1, -⟩ := smooth_terms (n := n) hw hs₁ hd hR₀ hn
  obtain ⟨h2, h3⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  have hmem : R ∈ Ioo (R / 2) R₂ := ⟨half_lt_self hR, hR₂⟩
  filter_upwards [Icc_mem_nhdsGE hs₁] with s hs
  have hps : ((R, s) : ℝ × ℝ) ∈ Icc (R / 2) R₂ ×ˢ Icc 0 s₁ := ⟨Ioo_subset_Icc_self hmem, hs⟩
  have h4 := h3 (R, s) hps (1, 0)
  have h5 (x : PinnedFamily Site (2 * n)) := (hasDerivAt_slice hs hmem ((h1 x.1).differentiableOn (by norm_num) (R, s) hps)).unique
    (((flowEquationInsertion ε g lam Q R₂ s₁ hw R ⟨hR, hR₂.le⟩ s hs).2 n hn x.1).2.2.hasDerivAt (Ioc_mem_nhds hR hR₂))
  simp only [h5] at h4
  have h6 := (hasSum_insertionDeriv hw hd hR hR₂.le hs hn hW (Or.inr rfl)).2.2.mul_left R⁻¹
  refine (hasDerivAt_slice hs hmem (h2.differentiableOn (by norm_num) (R, s) hps)).congr_deriv (h4.unique (h6.congr_fun fun x => ?_))
  ring

/-- `∑ W(x) P(a-b) V_{n+1}(x,a,b)` increases with `s`. -/
private theorem rLoop_mono (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) (hW : IsSlow W) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), rLoop (insertedLaw ε g lam R 0 Q) n (flowKernel ε R) W ≤ rLoop (insertedLaw ε g lam R s Q) n (flowKernel ε R) W := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  filter_upwards [Icc_mem_nhdsGE hs₁] with s hs
  refine (hasSum_insertionDeriv hw hd hR hR₂.le ⟨le_rfl, hs₁.le⟩ hn hW (Or.inr rfl)).2.1.tsum_le_tsum (fun t => ?_)
    (hasSum_insertionDeriv hw hd hR hR₂.le hs hn hW (Or.inr rfl)).2.1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inserted_mono hp hQ hR le_rfl hs.1 (by simp [Nat.even_add_one]) (by simp) _)
    (flowKernel_nonneg' hp hR _)) (hW.1 _)

/-- **The flow of `∑ W(x) V_n'(x)`** (lines 2327 and 2331). If the sum of the products has the derivative `j` in `s`, then the sum with `V_{n+1}` has a derivative `l ≥ 0`, and
`R ∂_R ∑ W V_n' = ½ (j - l)`. -/
theorem insertion_flow (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hn : 1 ≤ n) (hW : IsSlow W) {j : ℝ} (hj : HasDerivWithinAt (fun s => rPairs (insertedLaw ε g lam R s Q) n (flowKernel ε R) W) j (Ici 0) 0) :
    ∃ l ≥ 0, HasDerivWithinAt (fun s => rLoop (insertedLaw ε g lam R s Q) n (flowKernel ε R) W) l (Ici 0) 0 ∧
      HasDerivAt (fun r => dSum ε g lam r Q n W) (R⁻¹ * (1 / 2 * (j - l))) R := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have hR₀ : R / 2 ∈ Ioo 0 R₂ := ⟨half_pos hR, (half_lt_self hR).trans hR₂⟩
  obtain ⟨h2, -⟩ := smooth_sum hw hs₁ hd hR₀ hn hW
  obtain ⟨h3, h4⟩ := exchange_derivatives hs₁ h2 ⟨half_lt_self hR, hR₂⟩ (hasDerivAt_rSum hp hQ hd hR hχ hn hW)
  set f := fun s => rPairs (insertedLaw ε g lam R s Q) n (flowKernel ε R) W with hf
  set l := fun s => rLoop (insertedLaw ε g lam R s Q) n (flowKernel ε R) W with hl
  have h5 : DifferentiableWithinAt ℝ l (Ici 0) 0 := by
    have h6 := hj.differentiableWithinAt.sub (h3.const_mul (2 * R))
    refine h6.congr (fun s _ => ?_) ?_
    all_goals
      simp only [Pi.sub_apply, hf, hl]
      field_simp
      ring
  have h7 := h5.hasDerivWithinAt
  refine ⟨derivWithin l (Ici 0) 0, ?_, h7, ?_⟩
  · have h8 := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).1 (h7.mono Ioi_subset_Ici_self)
    refine ge_of_tendsto h8 ?_
    filter_upwards [(rLoop_mono hp hQ hd hR hχ hn hW).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self), self_mem_nhdsWithin] with s h9 h10
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 (le_of_lt h10))
  · have h8 := (((hj.sub h7).const_mul (1 / 2)).const_mul R⁻¹).derivWithin (uniqueDiffWithinAt_Ici 0)
    have h9 : HasDerivAt (fun r => derivWithin (fun s => rSum (insertedLaw ε g lam r s Q) n W) (Ici 0) 0) (R⁻¹ * (1 / 2 * (j - derivWithin l (Ici 0) 0))) R := by
      rw [← h8]
      exact h4
    refine h9.congr_of_eventuallyEq ?_
    filter_upwards [finite_nhds hp hR hχ] with r hr
    exact ((hasDerivWithinAt_rSum hp hQ hd hr.1 hr.2 hn hW).2.derivWithin (uniqueDiffWithinAt_Ici 0)).symm

/-- **At `R = r`**, and for every insertion: `∑ W V_n' = ½ (∑ products - ∑ V_{n+1})` with the kernel `Q`. -/
theorem dSum_eq (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) :
    (∀ x : Fin (2 * n) → Site, insertedCumulant ε g lam R Q x = insertionDeriv (fun a b => Q (a - b)) (cutLaw ε g lam R 0) x) ∧
    (IsSlow W → dSum ε g lam R Q n W = 1 / 2 * (rPairs (cutLaw ε g lam R 0) n Q W - rLoop (cutLaw ε g lam R 0) n Q W)) := by
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have h0 : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, hs₁.le⟩
  have h1 (x : Fin (2 * n) → Site) : insertedCumulant ε g lam R Q x = insertionDeriv (fun a b => Q (a - b)) (cutLaw ε g lam R 0) x := by
    have h2 := ((flowEquationInsertion ε g lam Q R₂ s₁ hw R ⟨hR, hR₂.le⟩ 0 h0).2 n hn x).2.1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs₁)
    rw [insertedLaw_zero] at h2
    exact h2.derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨h1, fun hW => ?_⟩
  have h3 := (hasSum_insertionDeriv hw hd hR hR₂.le h0 hn hW (Or.inl rfl)).2.2.tsum_eq
  rw [insertedLaw_zero] at h3
  simp only [dSum, h1]
  exact h3

end Phi44Eps.Proofs.InsertionResponse
