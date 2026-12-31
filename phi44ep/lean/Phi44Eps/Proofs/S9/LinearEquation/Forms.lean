module

public import Phi44Eps.Proofs.S9.LinearEquation.Represent
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The forms of situation (a)

Paper `paper/phi44eps.tex`, lines 3117–3120 and 3160. `IsGoodLength` lists what the proof of Theorem 9.10 uses of the two laws at the length `r`: the derivatives of the two functions `log Z` are local functions of the source, and their norms are
finite. Then the values of `T_r` are bounded by the integrand of the norm of `T_{ℓ,r}` (`twoLawValue_bounded`), this integrand is measurable (`measurable_formSup`), and the norm is finite (`formNorm_lt_top`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ}

/-- The two laws at the length `r`. -/
structure IsGoodLength (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  pos_law : ∀ i, 0 < N i
  one_le : ∀ i, 1 ≤ N i * r
  jet : ∀ i, IsSourceJet (lawJet ε N g lam i r)
  isLocal : ∀ i, IsLocalJet (lawJet ε N g lam i r)
  norm : ∀ i l, 1 ≤ l → l ≤ 9 → jetNorm ε (N i * r) (lawJet ε N g lam i r) l < ⊤

variable {r : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space)

theorem IsGoodLength.linear (H : IsGoodLength ε N g lam r) (i : Fin 2) (hl : 1 ≤ l) (h : Field) (hh : IsSource h) : Transfer.IsLinearAt (lawJet ε N g lam i r) l h := fun q hq => (H.jet i).linear l hl h hh q hq

/-- **The values of `T_r` at integrals of unit tests.** -/
theorem twoLawValue_bounded (HJ : JetSeriesIntegral.Stmt) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsGoodLength ε N g lam r) (hl : 1 ≤ l) (hl9 : l ≤ 9) :
    IsBoundedBy ε r (twoLawValue ε N g lam O r) (formSup (twoLawForm ε N g lam O l r)) := by
  intro f hf a q haq
  have k (i : Fin 2) := jetSeries_rotate HJ hε (H.one_le i) (O i) hl (H.linear i hl) (H.norm i l hl hl9) hf haq
  have h1 : twoLawValue ε N g lam O r (scaled ε r f) (direction ε r a q) = ∫ b : Fin l → Space, (∏ i, a i (b i)) * twoLawForm ε N g lam O l r f fun i => q i (b i) := by
    simp only [twoLawValue, lawSource_scaled O _ (H.pos_law _) H.pos, lawSource_direction O _ (H.pos_law _) H.pos]
    rw [(k 0).2.2, (k 1).2.2, ← integral_sub (k 0).2.1 (k 1).2.1]
    refine integral_congr_ae (.of_forall fun b => ?_)
    exact (mul_sub _ _ _).symm
  rw [h1, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun b => ?_)
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
  exact mul_le_mul_right (value_le _ hf fun i => haq.test i (b i)) _

/-! ### Measurability -/

private theorem continuous_translate {T : SourceJet} {h : Field} (hT : Transfer.IsLinearAt T l h) {M : ℝ} (hM : 0 < M) (O : Space ≃ₗᵢ[ℝ] Space) {q : Fin l → Space → ℝ} (hq : ∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) :
    Continuous fun v : Fin l → Space => T l h fun i => unitSource ε M ((fun z => q i (z - v i)) ∘ O) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  have hb (i : Fin l) : ∃ B, ∀ z ∈ tsupport (q i), ‖z‖ ≤ B := (hq i).2.isCompact.isBounded.exists_norm_le
  choose B hB using hb
  have hfin := Transfer.finite_sites (M * ((∑ i, |B i|) + (‖v₀‖ + 1)))
  let S : Finset Site := hfin.toFinset
  have hS (v : Fin l → Space) (hv : ‖v‖ ≤ ‖v₀‖ + 1) (i : Fin l) (x : Site) (hx : x ∉ S) : unitSource ε M ((fun z => q i (z - v i)) ∘ O) x = 0 := by
    by_contra h
    refine hx (hfin.mem_toFinset.2 ?_)
    have h1 := hB i _ (subset_tsupport _ (right_ne_zero_of_mul h))
    have h2 : B i ≤ ∑ i, |B i| := (le_abs_self _).trans (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (mem_univ i))
    have h3 := (norm_le_pi_norm v i).trans hv
    have h4 : ‖O (scaledSite M x)‖ ≤ ‖O (scaledSite M x) - v i‖ + ‖v i‖ := by simpa using norm_add_le (O (scaledSite M x) - v i) (v i)
    have h5 : ‖scaledSite M x‖ ≤ (∑ i, |B i|) + (‖v₀‖ + 1) := by rw [← O.norm_map]; exact h4.trans (add_le_add (h1.trans h2) h3)
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM] at h5
    exact h5
  let F : (Fin l → Space) → ℝ := fun v => ∑ x ∈ Fintype.piFinset fun _ => S, (∏ i, unitSource ε M ((fun z => q i (z - v i)) ∘ O) (x i)) * T l h fun i => Pi.single (x i) 1
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun x _ => (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
    exact continuous_const.mul ((hq i).1.continuous.comp (continuous_const.sub (continuous_apply i)))
  refine hF.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
  have h1 : ‖v - v₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
  have h3 : ‖v‖ ≤ ‖v₀‖ + 1 := by linarith
  have hs (i : Fin l) : (unitSource ε M ((fun z => q i (z - v i)) ∘ O)).support.Finite := S.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (hS v h3 i x h)
  rw [← (Transfer.jetSeries_eq_of_linear hT hs).2, jetSeries, tsum_eq_sum (s := Fintype.piFinset fun _ => S)]
  · rfl
  · intro x hx
    simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [jetTerm, prod_eq_zero (mem_univ i) (hS v h3 i _ hi), zero_mul]

theorem measurable_formSup (H : IsGoodLength ε N g lam r) (hl : 1 ≤ l) : Measurable (formSup (twoLawForm ε N g lam O l r)) := by
  refine LowerSemicontinuous.measurable (formSupMeasurable l _ fun h hh q hq => ?_)
  have k (i : Fin 2) := continuous_translate (ε := ε) (H.linear i hl _ (Transfer.isSource_unitSource (ε := ε) (H.one_le i) (source_rotate (O i) hh))) (one_pos.trans_le (H.one_le i)) (O i) hq
  exact (k 0).sub (k 1)

/-! ### The norm is finite -/

/-- The norm of `T_r` is at most the sum of the norms of the two functions `log Z`, up to the constant of the orthogonal transformations. -/
theorem formNorm_le_jetNorms (H : IsGoodLength ε N g lam r) (hl : 1 ≤ l) :
    formNorm (twoLawForm ε N g lam O l r) ≤ ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) * (jetNorm ε (N 0 * r) (lawJet ε N g lam 0 r) l + jetNorm ε (N 1 * r) (lawJet ε N g lam 1 r) l) := by
  have k (i : Fin 2) : formNorm (rotateForm (O i) (jetForm ε (N i * r) (lawJet ε N g lam i r) l)) ≤ ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) * jetNorm ε (N i * r) (lawJet ε N g lam i r) l :=
    LateFixed.formNorm_rotate (O i) (LateFixed.jetForm_homogeneous (H.jet i) hl (H.one_le i))
  have hm : Measurable (formSup (rotateForm (O 0) (jetForm ε (N 0 * r) (lawJet ε N g lam 0 r) l))) := by
    refine LowerSemicontinuous.measurable (formSupMeasurable l _ fun h hh q hq => ?_)
    exact continuous_translate (ε := ε) (H.linear 0 hl _ (Transfer.isSource_unitSource (ε := ε) (H.one_le 0) (source_rotate (O 0) hh))) (one_pos.trans_le (H.one_le 0)) (O 0) hq
  rw [mul_add]
  exact (LateFixed.formNorm_sub_le (T := rotateForm (O 0) (jetForm ε (N 0 * r) (lawJet ε N g lam 0 r) l)) (rotateForm (O 1) (jetForm ε (N 1 * r) (lawJet ε N g lam 1 r) l)) hm).trans (add_le_add (k 0) (k 1))

end Phi44Eps.Proofs.LinearEq
