module

public import KPZ.Proofs.Sec05.Gauss.PeriodicContact

/-!
Assembly of the two-contact vector fields in Step 2 of Lemma 5.5.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace KPZ

/-- Pairs of distinct positions, represented by increasing indices. -/
public abbrev GaussPair (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Weight of one contact at a configuration. -/
@[expose] public noncomputable def gaussPairWeight {n : ℕ} (l : ℝ≥0∞) (ε : ℝ)
    (c : GaussPair n → Plane) (e : GaussPair n) (x : GaussianConfigSpace n) : ℝ :=
  gaussPeriodicContactWeight l ε (gaussPairDisplacement e.1.1 e.1.2 x - c e)

/-- The sum over ordered distinct pairs of contact weights. -/
@[expose] public noncomputable def gaussMixedWeight {n : ℕ} (l : ℝ≥0∞) (ε : ℝ)
    (c : GaussPair n → Plane) (x : GaussianConfigSpace n) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (GaussPair n)).offDiag,
    gaussPairWeight l ε c p.1 x * gaussPairWeight l ε c p.2 x

public theorem gauss_mixedWeight_eq_sum {n : ℕ} (l : ℝ≥0∞) (ε : ℝ) (c : GaussPair n → Plane)
    (x : GaussianConfigSpace n) :
    gaussMixedWeight l ε c x =
      ∑ e : GaussPair n, ∑ f ∈ Finset.univ.erase e,
        gaussPairWeight l ε c e x * gaussPairWeight l ε c f x := by
  classical
  unfold gaussMixedWeight
  have hoff : (Finset.univ : Finset (GaussPair n)).offDiag =
      ((Finset.univ : Finset (GaussPair n)) ×ˢ Finset.univ).filter
        (fun p : GaussPair n × GaussPair n => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_product]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ f : GaussPair n, if e ≠ f then
    gaussPairWeight l ε c e x * gaussPairWeight l ε c f x else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ne_comm

private theorem gauss_contact_displacement_inverse {n : ℕ} {e f : GaussPair n} (h : e ≠ f) :
    ∃ L : (Plane × Plane) →L[ℝ] GaussianConfigSpace n,
      Function.RightInverse L ((gaussPairDisplacement e.1.1 e.1.2).prod
        (gaussPairDisplacement f.1.1 f.1.2)) :=
  gauss_pair_displacement_rightInverse e.2 f.2 (fun h' => h (Subtype.ext h'))

private theorem gauss_contact_norm_mul_sum {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] (S : Finset I) (T : I → ℝ) (hT : ∀ i, 0 ≤ T i)
    {A : ℝ} (hA : 0 ≤ A) (B : I × I → E)
    (hB : ∀ p ∈ S.offDiag, ‖B p‖ ≤ A * min (T p.1) (T p.2)) :
    ‖∑ p ∈ S.offDiag, B p‖ ≤ ((S.offDiag.card : ℝ) * A) * (∑ i ∈ S, T i) ∧
    ‖∑ p ∈ S.offDiag, B p‖ * (∑ i ∈ S, T i) ≤
      ((S.offDiag.card : ℝ) * A * (S.card : ℝ)) * ∑ p ∈ S.offDiag, T p.1 * T p.2 := by
  let W := ∑ p ∈ S.offDiag, T p.1 * T p.2
  have hS : 0 ≤ ∑ i ∈ S, T i := Finset.sum_nonneg fun i _ => hT i
  have hpair (p : I × I) (hp : p ∈ S.offDiag) (k : I) (hk : k ∈ S) :
      ‖B p‖ * T k ≤ A * W := by
    obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.mp hp
    have hh : min (T p.1) (T p.2) * T k ≤ W := by
      by_cases h : k = p.1
      · subst k
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hT _)).trans
          (Finset.single_le_sum (f := fun q : I × I => T q.1 * T q.2)
            (fun q _ => mul_nonneg (hT _) (hT _))
            (show (p.2, p.1) ∈ S.offDiag from Finset.mem_offDiag.mpr ⟨hj, hi, hij.symm⟩))
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hT _)).trans
          (Finset.single_le_sum (f := fun q : I × I => T q.1 * T q.2)
            (fun q _ => mul_nonneg (hT _) (hT _))
            (show (p.1, k) ∈ S.offDiag from Finset.mem_offDiag.mpr ⟨hi, hk, Ne.symm h⟩))
    exact (mul_le_mul_of_nonneg_right (hB p hp) (hT k)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hA)
  constructor
  · calc
      _ ≤ ∑ p ∈ S.offDiag, ‖B p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S.offDiag, A * (∑ i ∈ S, T i) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (hB p hp).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
          (Finset.single_le_sum (fun i _ => hT i) (Finset.mem_offDiag.mp hp).1)) hA)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · calc
      _ ≤ (∑ p ∈ S.offDiag, ‖B p‖) * ∑ i ∈ S, T i :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hS
      _ = ∑ p ∈ S.offDiag, ∑ k ∈ S, ‖B p‖ * T k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ p ∈ S.offDiag, ∑ k ∈ S, A * W :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => hpair p hp k hk
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

private theorem gauss_sum_contact_bounds {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset I) (T : I → E → ℝ) (hT : ∀ i x, 0 ≤ T i x)
    {A C : ℝ} (hA : 0 ≤ A) (B : I × I → E → E)
    (hB : ∀ p ∈ S.offDiag, ContDiff ℝ ∞ (B p))
    (hN : ∀ p ∈ S.offDiag, ∀ x, ‖B p x‖ ≤ A * min (T p.1 x) (T p.2 x))
    (hdiv : ∀ p ∈ S.offDiag, ∀ x, T p.1 x * T p.2 x / 2 - C ≤ gaussDivergence (B p) x) :
    let A₁ := (S.offDiag.card : ℝ) * A
    let A₂ := A₁ * (S.card : ℝ)
    let K := 1 + A₂ + A₁ * A₂
    ∃ V : E → E, ContDiff ℝ ∞ V ∧ ∀ x,
      let W := ∑ p ∈ S.offDiag, T p.1 x * T p.2 x
      W / 2 - (S.offDiag.card : ℝ) * C ≤ gaussDivergence V x ∧ ‖V x‖ ^ 2 ≤ K * W ∧
        ‖V x‖ * (∑ e ∈ S, T e x) ≤ K * W := by
  let A₁ := (S.offDiag.card : ℝ) * A
  let A₂ := A₁ * (S.card : ℝ)
  let K := 1 + A₂ + A₁ * A₂
  let V (x : E) := ∑ p ∈ S.offDiag, B p x
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  refine ⟨V, ?_, ?_⟩
  · have H (U : Finset (I × I)) (hU : U ⊆ S.offDiag) :
        ContDiff ℝ ∞ (fun x => ∑ p ∈ U, B p x) := by
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : E)))
      | insert p U hp ih =>
        simp only [Finset.sum_insert hp]
        exact (hB p (hU (Finset.mem_insert_self _ _))).add
          (ih (fun q hq => hU (Finset.mem_insert_of_mem hq)))
    exact H _ (fun _ x => x)
  intro x
  dsimp only
  let W := ∑ p ∈ S.offDiag, T p.1 x * T p.2 x
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ => mul_nonneg (hT p.1 x) (hT p.2 x)
  obtain ⟨h₁, h₂⟩ := gauss_contact_norm_mul_sum S (fun p => T p x)
    (fun p => hT p x) hA (fun p => B p x) (fun p hp => hN p hp x)
  change ‖V x‖ ≤ A₁ * ∑ i ∈ S, T i x at h₁
  change ‖V x‖ * (∑ i ∈ S, T i x) ≤ A₂ * W at h₂
  change W / 2 - (S.offDiag.card : ℝ) * C ≤ gaussDivergence V x ∧
    ‖V x‖ ^ 2 ≤ K * W ∧ ‖V x‖ * (∑ e ∈ S, T e x) ≤ K * W
  refine ⟨?_, ?_, ?_⟩
  · have hd : gaussDivergence V x = ∑ p ∈ S.offDiag, gaussDivergence (B p) x := by
      unfold V gaussDivergence
      have H (p : I × I) (hp : p ∈ S.offDiag) :
          DifferentiableAt ℝ (B p) x := (hB p hp).differentiable (by simp) x
      rw [fderiv_fun_sum H, ContinuousLinearMap.toLinearMap_sum, map_sum]
    rw [hd]
    have H := Finset.sum_le_sum (fun p hp => hdiv p hp x)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at H
    rw [← Finset.sum_div] at H
    exact H
  · calc
      ‖V x‖ ^ 2 ≤ A₁ * (‖V x‖ * ∑ i ∈ S, T i x) := by
        rw [sq, ← mul_left_comm]
        exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ ≤ A₁ * (A₂ * W) := mul_le_mul_of_nonneg_left h₂ hA₁
      _ ≤ K * W := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hA₂]) hW
  · exact h₂.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [K]; linarith only [mul_nonneg hA₁ hA₂]) hW)

/-- Uniform in the shifts and the regularization scale, Step 2 provides one
smooth field whose divergence dominates the sum of mixed-contact weights. -/
public theorem gauss_mixed_contact_field (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ c : GaussPair n → Plane, ∃ B : GaussianConfigSpace n → GaussianConfigSpace n,
        ContDiff ℝ ∞ B ∧ ∀ x : GaussianConfigSpace n,
          let W := gaussMixedWeight l ε c x
          W / 2 - C ≤ gaussDivergence B x ∧ ‖B x‖ ^ 2 ≤ K * W ∧
            ‖B x‖ * (∑ e : GaussPair n, gaussPairWeight l ε c e x) ≤ K * W := by
  classical
  let S : Finset (GaussPair n) := Finset.univ
  let J := {p // p ∈ S.offDiag}
  let D (p : J) : GaussianConfigSpace n →L[ℝ] Plane × Plane :=
    (gaussPairDisplacement p.1.1.1.1 p.1.1.1.2).prod
      (gaussPairDisplacement p.1.2.1.1 p.1.2.1.2)
  have hR (p : J) : ∃ L : Plane × Plane →L[ℝ] GaussianConfigSpace n, Function.RightInverse L (D p) :=
    gauss_contact_displacement_inverse (Finset.mem_offDiag.mp p.2).2.2
  choose L hL using hR
  let A := ∑ p : J, ‖L p‖
  let A₁ := (S.offDiag.card : ℝ) * A
  let A₂ := A₁ * (S.card : ℝ)
  let K := 1 + A₂ + A₁ * A₂
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hK : 1 ≤ K := by dsimp only [K]; nlinarith only [hA₂, mul_nonneg hA₁ hA₂]
  obtain ⟨C, hC, hfield⟩ := gauss_lifted_contact_field (E := GaussianConfigSpace n)
  refine ⟨(S.offDiag.card : ℝ) * C, K, by positivity, hK, ?_⟩
  intro l hl ε hε c
  let T (p : GaussPair n) := gaussPairWeight l ε c p
  have hF (p : J) :
      ∃ B : GaussianConfigSpace n → GaussianConfigSpace n,
        ContDiff ℝ ∞ B ∧ ∀ x : GaussianConfigSpace n,
          ‖B x‖ ≤ ‖L p‖ * min (T p.1.1 x) (T p.1.2 x) ∧
          T p.1.1 x * T p.1.2 x / 2 - C ≤ gaussDivergence B x :=
    hfield hl hε (D p) (L p) (hL p) (c p.1.1, c p.1.2)
  choose B hB using hF
  let F (p : GaussPair n × GaussPair n) : GaussianConfigSpace n → GaussianConfigSpace n :=
    if hp : p ∈ S.offDiag then B ⟨p, hp⟩ else 0
  have he (p : GaussPair n × GaussPair n) (hp : p ∈ S.offDiag) : F p = B ⟨p, hp⟩ :=
    dite_eq_left hp
  have hs (p : GaussPair n × GaussPair n) (hp : p ∈ S.offDiag) : ContDiff ℝ ∞ (F p) := by
    rw [he p hp]
    exact (hB ⟨p, hp⟩).1
  have hT (p : GaussPair n) (x : GaussianConfigSpace n) : 0 ≤ T p x :=
    gauss_periodicContactWeight_nonneg l hε _
  have hn (p : GaussPair n × GaussPair n) (hp : p ∈ S.offDiag) (x : GaussianConfigSpace n) : ‖F p x‖ ≤ A * min (T p.1 x) (T p.2 x) := by
    rw [he p hp]
    have hL₁ : ‖L ⟨p, hp⟩‖ ≤ A :=
      Finset.single_le_sum (f := fun q : J => ‖L q‖) (fun q _ => norm_nonneg _)
        (Finset.mem_univ (⟨p, hp⟩ : J))
    exact ((hB ⟨p, hp⟩).2 x).1.trans (mul_le_mul_of_nonneg_right hL₁
      (le_min (hT _ _) (hT _ _)))
  have hdiv (p : GaussPair n × GaussPair n) (hp : p ∈ S.offDiag) (x : GaussianConfigSpace n) : T p.1 x * T p.2 x / 2 - C ≤ gaussDivergence (F p) x := by
    rw [he p hp]
    exact ((hB ⟨p, hp⟩).2 x).2
  exact gauss_sum_contact_bounds S T hT hA F hs hn hdiv

end KPZ
