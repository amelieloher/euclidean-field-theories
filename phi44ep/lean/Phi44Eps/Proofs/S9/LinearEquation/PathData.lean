module

public import Phi44Eps.Proofs.S9.LinearEquation.Mean
public import Phi44Eps.Proofs.S9.LinearEquation.Forms
import Phi44Eps.Proofs.S9.BackwardPath.Main
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.PathPosed.Main
import Phi44Eps.Proofs.S9.PathPosed.Noise
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The transfer formula with the bounds of the path

Paper `paper/phi44eps.tex`, e.src.transfer (line 3192) and Lemma 9.11 (line 3202). `HasTransfer`: every value of `T_{ℓ,R}` at unit tests is the mean of the values at `R'` along a backward path, plus the integral of the means of the forcing, and
at every length `r` the source and the directions of the path have the form of Lemma 9.11. It follows from `SourceTransfer.partTwoLaws.Stmt`, from the lemma, and from the existence of the noise and of the path (`exists_hasTransfer`), on every
interval `[R',R] ⊆ [R₀,R₁)`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

open BackPath

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ}

/-- The transfer formula on `[R',R]`, with the constants `c`, `B` and `D_p` of Lemma 9.11. -/
@[expose] def HasTransfer (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (c B : ℝ) (D : ℕ → ℝ) (R' R : ℝ) : Prop :=
  ∀ f, IsC2Source f → ∀ l, 1 ≤ l → l ≤ 8 → ∀ (p : Fin l → Space) (t : Fin l → Space → ℝ), (∀ i, IsUnitTest (p i) (t i)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → ℝ → Space → ℝ) (V : Ω → ℝ → Fin l → Space → ℝ),
      IsTransfer R' R (fun _ => 0) P (twoLawForm ε N g lam O l R f t) (fun ω => twoLawValue ε N g lam O R' (U ω R') (V ω R'))
        (fun r ω => twoLawForcing ε N g lam O r (U ω r) (V ω r) + twoLawErrorValue ε N g lam O r (U ω r) (V ω r)) ∧
      ∀ r ∈ Set.Icc R' R, ∃ F : Ω → Space → ℝ,
        (∀ᵐ ω ∂P, U ω r = scaled ε r (F ω) ∧ IsC2Source (F ω) ∧ ∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧ (∀ i, Measurable (Function.uncurry (q i))) ∧
          V ω r = direction ε r (pathWeight (B * (r / R) ^ pathExponent ε) c (r / R) p) q) ∧
        ∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l) (D (40 * l) * (1 + (r / R) ^ pathExponent ε * c2Amplitude f (p i) * (1 + ‖(r / R) • b - p i‖)) ^ (40 * l))

/-! ### Sources in fixed coordinates -/

private theorem isC2Source_scaled (ε : ℝ) {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : IsC2Source f) : IsC2Source (scaled ε R f) := by
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  set s : ℝ := R ^ (-((3 + alphaExp ε) / 2)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hR.le _
  have hg : ContDiff ℝ 2 fun x : Space => f (R⁻¹ • x) := hf.1.comp (contDiff_id.const_smul _)
  have he : scaled ε R f = s • fun x : Space => f (R⁻¹ • x) := rfl
  refine ⟨by rw [he]; exact contDiff_const.smul hg, s * ((1 + R⁻¹) ^ 2 * (9 * (c2Amplitude f 0 * (1 + R⁻¹)))), fun k hk i z => (abs_coordDeriv_le i _ z).trans ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  rw [he, iteratedFDeriv_const_smul_apply (hg.of_le hk').contDiffAt, iteratedFDeriv_comp_const_smul _ (hf.1.of_le hk'), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hR'.le, mul_assoc s]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  have h1 : R⁻¹ ^ k ≤ (1 + R⁻¹) ^ 2 := (pow_le_pow_left₀ hR'.le (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)
  have h2 := jet_le_c2Amplitude hf 0 hk (R⁻¹ • z)
  have h0 := c2Amplitude_nonneg f 0
  rw [mul_assoc]
  refine mul_le_mul h1 (h2.trans ?_) (norm_nonneg _) (by positivity)
  rw [mul_assoc 9, mul_assoc (c2Amplitude f 0)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h0) (by norm_num)
  rw [sub_zero, norm_smul, Real.norm_of_nonneg hR'.le]
  nlinarith [norm_nonneg z]

private theorem test_scaled (ε : ℝ) {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : ContDiff ℝ 2 (scaled ε R f) ∧ HasCompactSupport (scaled ε R f) := by
  refine ⟨contDiff_const.mul (hf.comp (contDiff_id.const_smul _)), ?_⟩
  exact (hc.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_pos.2 hR).ne')).mul_left

private theorem isC2Source_unitTest {b : Space} {t : Space → ℝ} (ht : IsUnitTest b t) : IsC2Source t :=
  ⟨ht.contDiff, 1, fun k hk i z => (ht.bound k hk i z).trans (by linarith [norm_nonneg z])⟩

private theorem isLinear_of_source (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ} (hf : IsC2Source f) : (twoLawBackwardSystem ε N g lam O).IsLinear f := by
  obtain ⟨-, a, ha⟩ := hf
  refine ⟨a, fun x => ?_⟩
  have := ha 0 (by norm_num) Fin.elim0 x
  rwa [coordDeriv, iteratedFDeriv_zero_apply] at this

/-- The value of `T_R` at sources and tests in units of `R`. -/
theorem twoLawValue_scaled {R : ℝ} (H : IsGoodLength ε N g lam R) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (hl : 1 ≤ l) {f : Space → ℝ} (hf : IsC2Source f) {t : Fin l → Space → ℝ} (ht : ∀ i, HasCompactSupport (t i)) :
    twoLawValue ε N g lam O R (scaled ε R f) (fun i => scaled ε R (t i)) = twoLawForm ε N g lam O l R f t := by
  rw [twoLawValue_eq H.jet hl fun i => by rw [lawSource_scaled O i (H.pos_law i) H.pos]; exact Transfer.isSource_unitSource (H.one_le i) (source_rotate (O i) hf)]
  · simp only [lawSource_scaled O _ (H.pos_law _) H.pos]
    rfl
  · intro i j
    rw [lawSource_scaled O i (H.pos_law i) H.pos]
    exact Transfer.finite_unitSource (one_pos.trans_le (H.one_le i)) (compact_rotate (O i) (ht j))

/-- **The transfer formula on every interval.** -/
theorem exists_hasTransfer (h1 : Phi44Eps.SourceTransfer.partTwoLaws.Stmt) : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ (B : ℝ) (D : ℕ → ℝ), ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (R₀ : ℝ) (R₁ : ℝ≥0∞), IsTwoLawSituation K ε N g lam R₀ R₁ → 0 < R₀ →
      ∀ R' R : ℝ, R₀ ≤ R' → R' ≤ R → ENNReal.ofReal R < R₁ → IsGoodLength ε N g lam R → HasTransfer ε N g lam O c B D R' R := by
  filter_upwards [h1, backwardPath] with Cw k1 ⟨c, hc, B, D, k2⟩
  refine ⟨c, hc, B, D, (k1.and k2).mono ?_⟩
  rintro K - ⟨⟨ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩
  refine ⟨min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hε N g lam O R₀ R₁ S₀ hR₀ R' R hR' hR hRR HR f hf l hl hl8 p t ht => ?_⟩
  have hε1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0, (hε.trans_le (min_le_right _ _)).le⟩
  have hR'0 : 0 < R' := hR₀.trans_le hR'
  have hR0 : 0 < R := hR'0.trans_le hR
  have hN (i : Fin 2) : 0 < N i := one_pos.trans_le (S₀.one_le i)
  have S : IsTwoLawSituation K ε N g lam R' R₁ := ⟨S₀.param, S₀.one_le, fun i => (S₀.start i).trans (mul_le_mul_of_nonneg_left hR' (hN i).le), S₀.weak⟩
  have hchi (i : Fin 2) (u : ℝ) (hu : u ∈ Set.Icc R' R) : cutSusceptibility ε (g i) (lam i) (N i * u) < ⊤ := by
    refine (S.weak i _ ⟨(S.start i).trans (mul_le_mul_of_nonneg_left hu.1 (hN i).le), ?_⟩).chi_lt_top
    rw [ENNReal.ofReal_mul (hN i).le]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (hN i)).ne' ENNReal.ofReal_ne_top).2 ((ENNReal.ofReal_le_ofReal hu.2).trans_lt hRR)
  obtain ⟨Ω, mΩ, P, M, hM⟩ := (backwardNoiseExists ε hε5 R' R hR'0 hR).1 N g lam O
  have hwell := (backwardPathWellPosed ε hε5 R' R hR'0 hR).1 N g lam O hN S.param hchi
  have hbd := (k2 ε h0 hε2).1 N g lam O R' R₁ S R hR hRR
  have hfs := isC2Source_scaled ε hR0 hf
  have hts (i : Fin l) := isC2Source_scaled ε hR0 (isC2Source_unitTest (ht i))
  choose! Φ hΦ using hwell
  let U : Ω → ℝ → Space → ℝ := fun ω => Φ (M ω) (scaled ε R f)
  have hU : ∀ᵐ ω ∂P, (twoLawBackwardSystem ε N g lam O).IsPath R' R (M ω) (scaled ε R f) (U ω) := hM.tame.mono fun ω hω => (hΦ _ hω _ (isLinear_of_source O hfs)).1
  have hex (i : Fin l) (ω : Ω) : ∃ W : ℝ → Space → ℝ, (twoLawBackwardSystem ε N g lam O).IsTame R' R (M ω) → (twoLawBackwardSystem ε N g lam O).IsTangent R' R (U ω) (scaled ε R (t i)) W := by
    by_cases hω : (twoLawBackwardSystem ε N g lam O).IsTame R' R (M ω)
    · obtain ⟨W, hW, -⟩ := (hΦ _ hω _ (isLinear_of_source O hfs)).2.2 _ (isLinear_of_source O (hts i))
      exact ⟨W, fun _ => hW⟩
    · exact ⟨0, fun h => absurd h hω⟩
  choose W hW using hex
  have hT := (k1 ε h0 hε1 N g lam O R' R₁ S R hR hRR Ω P M hM _ hfs U hU l hl hl8 (fun i => scaled ε R (t i)) (fun i => test_scaled ε hR0 (ht i).contDiff (KernelNorm.unitTest_compact (ht i))) W
    fun i => hM.tame.mono fun ω hω => hW i ω hω).2
  rw [twoLawValue_scaled HR O hl hf fun i => KernelNorm.unitTest_compact (ht i)] at hT
  refine ⟨Ω, mΩ, P, U, fun ω r i => W i ω r, hT, fun r hr => ?_⟩
  obtain ⟨F, hF1, hF2⟩ := hbd.size Ω P M hM f hf U hU r hr
  refine ⟨F, ?_, fun i b => hF2 (40 * l) (p i) b (by omega)⟩
  filter_upwards [hF1, hM.tame, hU] with ω h2 h3 h4
  have h5 (i : Fin l) := hbd.tangent _ h3 _ (isLinear_of_source O hfs) _ h4 (p i) (t i) (ht i) _ (hW i ω h3) r hr
  choose q hq1 hq2 hq3 using h5
  refine ⟨h2.2, h2.1, q, hq1, hq2, ?_⟩
  funext i x
  rw [hq3 i x, direction, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.LinearEq
