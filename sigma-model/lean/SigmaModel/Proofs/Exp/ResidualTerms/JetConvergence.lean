module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetMatrix
public import SigmaModel.Proofs.Exp.ResidualTerms.JetSeries
public import SigmaModel.Proofs.Exp.ResidualTerms.Series

/-!
# Summing the differentiated matrix walks (L1625–L1628)

The row budget controls every coefficient and every evaluation. Locally uniform
summability therefore gives both smoothness and the full jet budget of the sum.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Topology

variable {I J E A : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jetNorm_sum_le {K : Type*} (S : Finset K) (r : ℕ) (z : E)
    (f : K → E → ℝ) (hf : ∀ k ∈ S, ContDiffAt ℝ r (f k) z) :
    Bg.jetNorm r (fun v => ∑ k ∈ S, f k v) z ≤ ∑ k ∈ S, Bg.jetNorm r (f k) z := by
  induction S using Finset.induction_on with
  | empty => simp [Bg.jetNorm, Bg.jetNormOver]
  | insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hs : ∀ l ∈ S, ContDiffAt ℝ r (f l) z := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    exact (Bg.JetNormAdd.proof r (f k) _ z (hf k (Finset.mem_insert_self _ _))
      (ContDiffAt.sum hs)).trans (add_le_add_right (ih hs) _)

theorem jetNorm_evaluate_le (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (z : E)
    (f : E → Finset I → ℝ) (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z) (R : Finset I) :
    Bg.jetNorm r (fun v => f v R) z ≤ jetMass q r z f := by
  have he : (fun v => f v R) = fun v => ∑ P ∈ R.powerset, coefficient (f v) P := by
    funext v
    exact (evaluate_coefficient (f v) R).symm
  rw [he]
  refine (jetNorm_sum_le _ r z _ (fun P _ => coeff_smooth r z f hf P)).trans ?_
  unfold jetMass
  refine (Finset.sum_le_sum (g := fun P => q ^ P.card *
    Bg.jetNorm r (fun v => coefficient (f v) P) z) ?_).trans ?_
  · intro P _
    exact le_mul_of_one_le_left (Bg.JetNormNonneg.proof r _ z) (one_le_pow₀ hq)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro P _ _
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hq) _) (Bg.JetNormNonneg.proof r _ z)

private theorem jetNorm_coefficient_le (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (z : E)
    (f : E → Finset I → ℝ) (P : Finset I) :
    Bg.jetNorm r (fun v => coefficient (f v) P) z ≤ jetMass q r z f := by
  refine (le_mul_of_one_le_left (Bg.JetNormNonneg.proof r _ z)
    (one_le_pow₀ (n := P.card) hq)).trans ?_
  exact Finset.single_le_sum
    (f := fun P => q ^ P.card * Bg.jetNorm r (fun v => coefficient (f v) P) z)
    (fun _ _ => mul_nonneg (pow_nonneg (zero_le_one.trans hq) _) (Bg.JetNormNonneg.proof r _ z))
    (Finset.mem_univ P)

theorem JetRowBound.summable_entries {q : ℝ} (hq : 1 ≤ q) (r : ℕ) (z : E)
    (F : A → E → Finset I → Matrix J J ℝ) (B : A → ℝ) (hB : Summable B)
    (hF : ∀ a, JetRowBound q r z (F a) (B a)) (R : Finset I) (i j : J) :
    Summable fun a => F a z R i j := by
  apply Summable.of_norm_bounded hB
  intro a
  have hb : jetMass q r z (fun v R => F a v R i j) ≤ B a :=
    (Finset.single_le_sum (f := fun j => jetMass q r z (fun v R => F a v R i j))
      (fun _ _ => jetMass_nonneg _ (zero_le_one.trans hq) _ _ _) (Finset.mem_univ j)).trans
      ((hF a).2 i)
  have h := norm_iteratedFDeriv_le_jetNorm r 0 (Nat.zero_le _) (fun v => F a v R i j) z
  simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h
  exact h.trans ((jetNorm_evaluate_le q hq r z _ (fun R => (hF a).1 R i j) R).trans hb)

variable [FiniteDimensional ℝ E] [HasContDiffBump E]

theorem JetRowBound.tsum_local {q : ℝ} (hq : 1 ≤ q) (r : ℕ) (z : E) (δ : ℝ)
    (hδ : 0 < δ) (F : A → E → Finset I → Matrix J J ℝ) (B : A → ℝ)
    (hB : Summable B)
    (hF : ∀ a v, v ∈ Metric.ball z δ → JetRowBound q r v (F a) (B a)) :
    JetRowBound q r z (fun v R i j => ∑' a, F a v R i j) (∑' a, B a) := by
  have hb (a : A) (v : E) (hv : v ∈ Metric.ball z δ) (i j : J) :
      jetMass q r v (fun v R => F a v R i j) ≤ B a := by
    refine (Finset.single_le_sum
      (f := fun j => jetMass q r v (fun v R => F a v R i j)) ?_ (Finset.mem_univ j)).trans
      ((hF a v hv).2 i)
    intro j _
    exact jetMass_nonneg _ (zero_le_one.trans hq) _ _ _
  have he (v : E) (hv : v ∈ Metric.ball z δ) (a : A) (R : Finset I) (i j : J) :
      Bg.jetNorm r (fun v => F a v R i j) v ≤ B a :=
    (jetNorm_evaluate_le q hq r v _ (fun R => (hF a v hv).1 R i j) R).trans
      (hb a v hv i j)
  have hs (v : E) (hv : v ∈ Metric.ball z δ) (R : Finset I) (i j : J) :
      Summable fun a => F a v R i j :=
    Summable.of_norm_bounded hB fun a => by
      have h := norm_iteratedFDeriv_le_jetNorm r 0 (Nat.zero_le _) (fun v => F a v R i j) v
      simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h
      exact h.trans (he v hv a R i j)
  refine ⟨fun R i j => (jetNorm_tsum_local r (fun a v => F a v R i j) B z δ hδ
      (fun a v hv => (hF a v hv).1 R i j) hB (fun a v hv => he v hv a R i j)).1, fun i => ?_⟩
  have hz := Metric.mem_ball_self hδ (x := z)
  have hCoeff (j : J) (P : Finset I) :
      Bg.jetNorm r (fun v => coefficient (fun R => ∑' a, F a v R i j) P) z ≤
        ∑' a, Bg.jetNorm r (fun v => coefficient (fun R => F a v R i j) P) z := by
    have heq : (fun v => coefficient (fun R => ∑' a, F a v R i j) P) =ᶠ[𝓝 z]
        (fun v => ∑' a, coefficient (fun R => F a v R i j) P) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds z hδ : ∀ᶠ v in 𝓝 z, v ∈ Metric.ball z δ)
        (fun v hv => coefficient_tsum _ P (fun R => hs v hv R i j))
    have h := jetNorm_tsum_local r (fun a v => coefficient (fun R => F a v R i j) P)
      B z δ hδ (fun a v hv =>
        coeff_smooth r v _ (fun R => (hF a v hv).1 R i j) P) hB
      (fun a v hv => (jetNorm_coefficient_le q hq r v _ P).trans (hb a v hv i j))
    unfold Bg.jetNorm Bg.jetNormOver at ⊢
    simp_rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
    exact h.2
  have hSummable (j : J) (P : Finset I) : Summable fun a =>
      (q ^ P.card) * Bg.jetNorm r (fun v => coefficient (fun R => F a v R i j) P) z := by
    apply Summable.of_nonneg_of_le (fun a => mul_nonneg (by positivity)
      (Bg.JetNormNonneg.proof r _ z)) _ hB
    intro a
    refine (Finset.single_le_sum (f := fun P => q ^ P.card *
      Bg.jetNorm r (fun v => coefficient (fun R => F a v R i j) P) z) ?_
      (Finset.mem_univ P)).trans (hb a z hz i j)
    intro P _
    exact mul_nonneg (by positivity) (Bg.JetNormNonneg.proof r _ z)
  unfold jetMass
  calc
    _ ≤ ∑ j, ∑ P : Finset I, ∑' a,
        q ^ P.card * Bg.jetNorm r (fun v => coefficient (fun R => F a v R i j) P) z := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro P _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hCoeff j P) (by positivity)
    _ = ∑' a, ∑ j, ∑ P : Finset I,
        q ^ P.card * Bg.jetNorm r (fun v => coefficient (fun R => F a v R i j) P) z := by
      simp_rw [← Summable.tsum_finsetSum (fun P _ => hSummable _ P)]
      rw [← Summable.tsum_finsetSum (fun j _ => summable_sum (s := Finset.univ)
        (fun P _ => hSummable j P))]
    _ ≤ _ := Summable.tsum_le_tsum (fun a => (hF a z hz).2 i)
      (summable_sum (s := Finset.univ) (fun j _ =>
        summable_sum (s := Finset.univ) (fun P _ => hSummable j P))) hB

end SigmaModel.ResidualWalks
