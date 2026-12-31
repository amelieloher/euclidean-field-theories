module

public import Phi44Eps.Proofs.S9.LinearEquation.Forms
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# Truncated sources in units of a length

Paper `paper/phi44eps.tex`, lines 3130–3135 and Step 4 of the proof of Theorem 9.10 (line 3298). `cutSource χ s L f = s χ(·/L) f` for a cutoff profile `χ`, `0 ≤ s ≤ 1` and `L ≥ 1`. Its derivatives are at most a constant times the amplitude of `f`
(`cutSource_jet`), the values of `T_{ℓ,R}` at `cutSource χ 1 L f` tend to the values at `f` (`tendsto_cutSource`), and the derivative in `s` is the value of `T_{ℓ+1,R}` with the additional test function `χ(·/L) f` (`hasDerivAt_cutSource`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

open BackPath KernelNorm

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {χ : Space → ℝ}

/-- The source `s χ(·/L) f`. -/
@[expose] noncomputable def cutSource (χ : Space → ℝ) (s L : ℝ) (f : Space → ℝ) : Space → ℝ := fun z => s * χ (L⁻¹ • z) * f z

theorem cutSource_contDiff (hχ : IsCutoffProfile χ) (s L : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (cutSource χ s L f) := (contDiff_const.mul (hχ.contDiff.comp (contDiff_id.const_smul _))).mul hf

/-- The jets of the profile. -/
theorem exists_profile_bound (hχ : IsCutoffProfile χ) : ∃ P : ℝ, 1 ≤ P ∧ (∀ z, P < ‖z‖ → χ z = 0) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ L : ℝ, 1 ≤ L → ∀ z, HasJet P (fun z => s * χ (L⁻¹ • z)) z := by
  have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ B := (hχ.compact.iteratedFDeriv k).exists_bound_of_continuous (hχ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hk))
  obtain ⟨B0, h0⟩ := h 0 (by decide)
  obtain ⟨B1, h1⟩ := h 1 (by decide)
  obtain ⟨B2, h2⟩ := h 2 (by decide)
  obtain ⟨M, hM⟩ := hχ.compact.isCompact.isBounded.exists_norm_le
  refine ⟨|B0| + |B1| + |B2| + |M| + 1, by linarith [abs_nonneg B0, abs_nonneg B1, abs_nonneg B2, abs_nonneg M], fun z hz => ?_, fun s hs L hL z k hk => ?_⟩
  · by_contra h3
    have := hM z (subset_tsupport _ h3)
    linarith [abs_nonneg B0, abs_nonneg B1, abs_nonneg B2, le_abs_self M]
  · have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    have hc : ContDiff ℝ 2 fun z : Space => χ (L⁻¹ • z) := hχ.contDiff.comp (contDiff_id.const_smul _)
    have hL0 : 0 < L⁻¹ := inv_pos.2 (one_pos.trans_le hL)
    change ‖iteratedFDeriv ℝ k (s • fun z : Space => χ (L⁻¹ • z)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hc.of_le hk').contDiffAt, iteratedFDeriv_comp_const_smul _ (hχ.contDiff.of_le hk'), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hL0.le]
    have h4 : L⁻¹ ^ k ≤ 1 := pow_le_one₀ hL0.le (inv_le_one_of_one_le₀ hL)
    have h5 : ‖iteratedFDeriv ℝ k χ (L⁻¹ • z)‖ ≤ |B0| + |B1| + |B2| + |M| + 1 := by
      have b0 := le_abs_self B0
      have b1 := le_abs_self B1
      have b2 := le_abs_self B2
      have c0 := abs_nonneg B0
      have c1 := abs_nonneg B1
      have c2 := abs_nonneg B2
      have c3 := abs_nonneg M
      interval_cases k
      · linarith only [h0 (L⁻¹ • z), b0, c1, c2, c3]
      · linarith only [h1 (L⁻¹ • z), b1, c0, c2, c3]
      · linarith only [h2 (L⁻¹ • z), b2, c0, c1, c3]
    calc _ ≤ 1 * (1 * ‖iteratedFDeriv ℝ k χ (L⁻¹ • z)‖) := by
          refine mul_le_mul hs.2 (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul, one_mul]; exact h5

/-- The jets of the truncated source, seen from `y`. -/
theorem cutSource_jet (hχ : IsCutoffProfile χ) {P : ℝ} (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ L : ℝ, 1 ≤ L → ∀ z, HasJet P (fun z => s * χ (L⁻¹ • z)) z) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 1 ≤ L) {f : Space → ℝ} (hf : IsC2Source f)
    (y z : Space) : HasJet (36 * P * c2Amplitude f y * (1 + ‖z - y‖)) (cutSource χ s L f) z := by
  have h1 : HasJet (9 * (c2Amplitude f y * (1 + ‖z - y‖))) f z := fun k hk => jet_le_c2Amplitude hf y hk z
  exact ((hP s hs L hL z).mul (contDiff_const.mul (hχ.contDiff.comp (contDiff_id.const_smul _))) hf.1 h1).mono (le_of_eq (by ring))

theorem cutSource_source (hχ : IsCutoffProfile χ) {P : ℝ} (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ L : ℝ, 1 ≤ L → ∀ z, HasJet P (fun z => s * χ (L⁻¹ • z)) z) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 1 ≤ L) {f : Space → ℝ} (hf : IsC2Source f) :
    IsC2Source (cutSource χ s L f) ∧ ∀ y, c2Amplitude (cutSource χ s L f) y ≤ 36 * P * c2Amplitude f y := by
  have hP0 : 0 ≤ P := (hP s hs L hL 0).nonneg
  refine ⟨⟨cutSource_contDiff hχ s L hf.1, 36 * P * c2Amplitude f 0, fun k hk i z => ?_⟩, fun y => c2Amplitude_le_of (mul_nonneg (by positivity) (c2Amplitude_nonneg f y)) fun k hk i z => ?_⟩
  · simpa using (abs_coordDeriv_le i _ z).trans (cutSource_jet hχ hP hs hL hf 0 z k hk)
  · exact (abs_coordDeriv_le i _ z).trans (cutSource_jet hχ hP hs hL hf y z k hk)

theorem cutSource_eq_zero {P : ℝ} (h0 : ∀ z, P < ‖z‖ → χ z = 0) (s : ℝ) {L : ℝ} (hL : 0 < L) (f : Space → ℝ) {z : Space} (hz : L * P < ‖z‖) : cutSource χ s L f z = 0 := by
  have : χ (L⁻¹ • z) = 0 := h0 _ (by rwa [norm_smul, norm_inv, Real.norm_of_nonneg hL.le, lt_inv_mul_iff₀ hL])
  rw [cutSource, this, mul_zero, zero_mul]

theorem cutSource_compact {P : ℝ} (h0 : ∀ z, P < ‖z‖ → χ z = 0) (s : ℝ) {L : ℝ} (hL : 0 < L) (f : Space → ℝ) : HasCompactSupport (cutSource χ s L f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L * P)) fun z hz => by
    by_contra h
    exact hz (cutSource_eq_zero h0 s hL f (lt_of_not_ge fun hle => h (by simpa using hle)))

/-! ### The values -/

variable {R : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space)

/-- The values of `T_{ℓ,R}` are continuous along the truncations (e.src.truncate). -/
theorem tendsto_cutSource (H : IsGoodLength ε N g lam R) (hχ : IsCutoffProfile χ) (hl : 1 ≤ l) {f : Space → ℝ} (hf : IsC2Source f) {t : Fin l → Space → ℝ} (ht : ∀ i, HasCompactSupport (t i)) :
    Tendsto (fun L : ℝ => twoLawForm ε N g lam O l R (cutSource χ 1 L f) t) atTop (𝓝 (twoLawForm ε N g lam O l R f t)) := by
  have key (i : Fin 2) : Tendsto (fun L : ℝ => lawJet ε N g lam i R l (unitSource ε (N i * R) (cutSource χ 1 L f ∘ O i)) fun j => unitSource ε (N i * R) (t j ∘ O i)) atTop
      (𝓝 (lawJet ε N g lam i R l (unitSource ε (N i * R) (f ∘ O i)) fun j => unitSource ε (N i * R) (t j ∘ O i))) := by
    have hM : 0 < N i * R := one_pos.trans_le (H.one_le i)
    have hχ' : IsCutoffProfile (χ ∘ O i) := ⟨hχ.contDiff.comp (O i).contDiff, compact_rotate (O i) hχ.compact, fun z => hχ.mem_Icc _, fun z hz => hχ.eq_one _ (by rwa [(O i).norm_map])⟩
    have h1 := H.isLocal i _ hχ' l hl _ (Transfer.isSource_unitSource (ε := ε) (H.one_le i) (source_rotate (O i) hf)) (fun j => unitSource ε (N i * R) (t j ∘ O i)) fun j => Transfer.finite_unitSource hM (compact_rotate (O i) (ht j))
    refine (h1.comp (tendsto_id.const_mul_atTop hM)).congr' ?_
    filter_upwards with L
    simp only [Function.comp_apply, id_eq]
    congr 1
    funext x
    simp only [truncatedSource, unitSource, cutSource, Function.comp_apply, scaledSite, one_mul, map_smul, smul_smul, mul_inv]
    rw [mul_comm L⁻¹]
    ring
  exact (key 0).sub (key 1)

/-- The derivative along the source. -/
theorem hasDerivAt_cutSource (H : IsGoodLength ε N g lam R) (hl : 1 ≤ l) {L : ℝ} {f : Space → ℝ} (hc : HasCompactSupport (cutSource χ 1 L f)) (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsC2Source (cutSource χ s L f)) {t : Fin l → Space → ℝ}
    (ht : ∀ i, HasCompactSupport (t i)) {s : ℝ} (h01 : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => twoLawForm ε N g lam O l R (cutSource χ s L f) t) (twoLawForm ε N g lam O (l + 1) R (cutSource χ s L f) (Fin.snoc (α := fun _ => Space → ℝ) t (cutSource χ 1 L f))) s := by
  have key (i : Fin 2) : HasDerivAt (fun s => lawJet ε N g lam i R l (unitSource ε (N i * R) (cutSource χ s L f ∘ O i)) fun j => unitSource ε (N i * R) (t j ∘ O i))
      (lawJet ε N g lam i R (l + 1) (unitSource ε (N i * R) (cutSource χ s L f ∘ O i)) fun j => unitSource ε (N i * R) ((Fin.snoc (α := fun _ => Space → ℝ) t (cutSource χ 1 L f) : Fin (l + 1) → Space → ℝ) j ∘ O i)) s := by
    have hM : 0 < N i * R := one_pos.trans_le (H.one_le i)
    have h1 := (H.jet i).deriv l hl _ (Transfer.isSource_unitSource (ε := ε) (H.one_le i) (source_rotate (O i) (hs s h01))) (fun j => unitSource ε (N i * R) (t j ∘ O i)) (fun j => Transfer.finite_unitSource hM (compact_rotate (O i) (ht j)))
      (unitSource ε (N i * R) (cutSource χ 1 L f ∘ O i)) (Transfer.finite_unitSource hM (compact_rotate (O i) hc))
    have h2 : (Fin.snoc (α := fun _ => Field) (fun j => unitSource ε (N i * R) (t j ∘ O i)) (unitSource ε (N i * R) (cutSource χ 1 L f ∘ O i)) : Fin (l + 1) → Field) =
        fun j => unitSource ε (N i * R) ((Fin.snoc (α := fun _ => Space → ℝ) t (cutSource χ 1 L f) : Fin (l + 1) → Space → ℝ) j ∘ O i) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rw [h2] at h1
    rw [show (0 : ℝ) = s - s by ring] at h1
    have h3 := h1.comp_sub_const s s
    refine h3.congr_of_eventuallyEq (.of_forall fun σ => ?_)
    dsimp only
    congr 1
    funext x
    simp only [unitSource, cutSource, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (key 0).sub (key 1)

end Phi44Eps.Proofs.LinearEq
