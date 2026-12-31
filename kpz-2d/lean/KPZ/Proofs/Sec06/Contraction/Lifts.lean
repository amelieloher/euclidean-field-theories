module

public import KPZ.Defs.Plane
public import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-! Probability and first moment of the Gaussian lift weights at time two (Section 6.3). -/

noncomputable section

open scoped ENNReal

namespace KPZ.Contraction

private def negLattice (l : ℝ≥0∞) : lattice l ≃ lattice l :=
  { toFun := fun β => ⟨-β.1, by
      obtain ⟨m, hm⟩ := β.property
      refine ⟨-m, ?_⟩
      rw [← hm, ← smul_neg]
      ext i
      simp⟩
    invFun := fun β => ⟨-β.1, by
      obtain ⟨m, hm⟩ := β.property
      refine ⟨-m, ?_⟩
      rw [← hm, ← smul_neg]
      ext i
      simp⟩
    left_inv := fun _ => Subtype.ext (neg_neg _)
    right_inv := fun _ => Subtype.ext (neg_neg _) }

private theorem product_tsum {α : Type*} {n : ℕ} (p : Fin n → α → ℝ≥0∞) :
    (∑' u : Fin n → α, ∏ i, p i (u i)) = ∏ i, ∑' x, p i x := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun a (b : Fin n → α) => p 0 a * ∏ i, p i.succ (b i))]
    simp_rw [ENNReal.tsum_mul_left, ih (fun i => p i.succ), ENNReal.tsum_mul_right]

private theorem real_sum_of_ennreal {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {s : ℝ} (hs : 0 ≤ s) (h : (∑' a, ENNReal.ofReal (f a)) ≤ ENNReal.ofReal s) :
    Summable f ∧ ∑' a, f a ≤ s := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hS := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top ht)
  have he (a : α) : ((ENNReal.ofReal (f a)).toNNReal : ℝ) = f a := by
    exact ENNReal.toReal_ofReal (hf a)
  simp_rw [Function.comp_apply, he] at hS
  refine ⟨hS, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hS] at h
  exact (ENNReal.ofReal_le_ofReal_iff hs).mp h

private theorem product_sum_real {α : Type*} {n : ℕ} (f : Fin n → α → ℝ)
    (hf : ∀ i a, 0 ≤ f i a) (hs : ∀ i, Summable (f i)) :
    Summable (fun β : Fin n → α => ∏ i, f i (β i)) ∧
      (∑' β : Fin n → α, ∏ i, f i (β i)) = ∏ i, ∑' a, f i a := by
  have hnn : ∀ β : Fin n → α, 0 ≤ ∏ i, f i (β i) :=
    fun β => Finset.prod_nonneg fun i _ => hf i (β i)
  have hp := product_tsum (fun i a => ENNReal.ofReal (f i a))
  have he : (∑' β : Fin n → α, ENNReal.ofReal (∏ i, f i (β i))) =
      ENNReal.ofReal (∏ i, ∑' a, f i a) := by
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hf i _)]
    rw [hp, ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (hf i))]
    apply Finset.prod_congr rfl
    intro i _
    exact (ENNReal.ofReal_tsum_of_nonneg (hf i) (hs i)).symm
  have ht : 0 ≤ ∏ i, ∑' a, f i a := Finset.prod_nonneg fun i _ => tsum_nonneg (hf i)
  obtain ⟨hS, _⟩ := real_sum_of_ennreal hnn ht he.le
  exact ⟨hS, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) ht).mp
    ((ENNReal.ofReal_tsum_of_nonneg hnn hS).trans he)⟩

private abbrev w (l : ℝ≥0∞) (z : Plane) (β : lattice l) :=
  heatKernel 2 (z + β) / periodize l (heatKernel 2) z

private theorem weight_moment {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) (z : Plane) :
    Summable (w l z) ∧ (∑' β, w l z β) = 1 ∧
      Summable (fun β : lattice l => w l z β * ‖z+β‖) ∧
      (∑' β : lattice l, w l z β * ‖z+β‖) ≤ 2*freeHeatBound*(1+torusNorm l z) := by
  have hp := freeHeat_periodized_pos (zero_lt_one.trans_le hl).ne' (by norm_num : (0 : ℝ) < 2) z
  have hs := freeHeat_summable (zero_lt_one.trans_le hl).ne' (by norm_num : (0 : ℝ) < 2) z
  have hm := freeHeat_firstMoment hl (by norm_num : (1 : ℝ) ≤ 2) z
  let e := negLattice l
  let P := periodize l (heatKernel 2) z
  have he (β : lattice l) : (e β : Plane) = -(β : Plane) := rfl
  have he₁ (β : lattice l) : w l z (e β) = heatKernel 2 (z-β)/P := by
    change heatKernel 2 (z + (e β : Plane)) / P = _
    rw [he, ← sub_eq_add_neg]
  have he₂ (β : lattice l) : w l z (e β) * ‖z+(e β : Plane)‖ =
      (heatKernel 2 (z-β) * (‖z-β‖/2)) * (2/P) := by
    rw [he₁, he, ← sub_eq_add_neg]
    ring
  refine ⟨e.summable_iff.mp ?_, ?_, e.summable_iff.mp ?_, ?_⟩
  · simp_rw [Function.comp_def, he₁]
    exact hs.div_const _
  · rw [← e.tsum_eq (w l z)]
    simp_rw [he₁, tsum_div_const]
    change P/P = 1
    exact div_self hp.ne'
  · simp_rw [Function.comp_def, he₂]
    exact hm.1.mul_right _
  · rw [← e.tsum_eq (fun β : lattice l => w l z β * ‖z+β‖)]
    simp_rw [he₂, tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right hm.2 (by positivity)).trans_eq ?_
    change freeHeatBound*(1+torusNorm l z)*P*(2/P) = _
    have hp' : P ≠ 0 := hp.ne'
    calc
      _ = 2*freeHeatBound*(1+torusNorm l z)*(P*P⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hp', mul_one]

/-- The product lift law is a probability law, with a bound on the sum of its
coordinate norms. -/
public theorem lift_product_moment {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {n : ℕ}
    (Z : Fin n → Plane) :
    let p := fun β : Fin n → lattice l => ∏ i, heatKernel 2 (Z i + β i) /
      periodize l (heatKernel 2) (Z i)
    Summable p ∧ (∑' β, p β) = 1 ∧
      Summable (fun β => p β * ∑ i, ‖Z i + β i‖) ∧
      (∑' β, p β * ∑ i, ‖Z i + β i‖) ≤
        2*freeHeatBound*((n : ℝ) + ∑ i, torusNorm l (Z i)) := by
  classical
  intro p
  have hp (i : Fin n) (β : lattice l) : 0 ≤ w l (Z i) β :=
    div_nonneg (resolvent_heatKernel_nonneg (by norm_num) _)
      (freeHeat_periodized_pos (zero_lt_one.trans_le hl).ne' (by norm_num) _).le
  have hS := product_sum_real (fun i => w l (Z i)) hp (fun i => (weight_moment hl _).1)
  have hmass : (∑' β, p β) = 1 := by
    rw [hS.2]
    simp only [(weight_moment hl _).2.1, Finset.prod_const_one]
  let f (i j : Fin n) (a : lattice l) := if j = i then w l (Z j) a * ‖Z j+a‖ else w l (Z j) a
  have hf (i j : Fin n) (a : lattice l) : 0 ≤ f i j a := by
    dsimp only [f]
    split
    · exact mul_nonneg (hp j a) (norm_nonneg _)
    · exact hp j a
  have hfS (i j : Fin n) : Summable (f i j) := by
    by_cases h : j = i
    · simpa only [f, ite_eq_left h] using (weight_moment hl (Z j)).2.2.1
    · simpa only [f, ite_eq_right h] using (weight_moment hl (Z j)).1
  have he (i : Fin n) (β : Fin n → lattice l) : p β * ‖Z i + β i‖ = ∏ j, f i j (β j) := by
    change (∏ j, w l (Z j) (β j)) * ‖Z i + β i‖ = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => w l (Z j) (β j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => f i j (β j)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, f i j (β j)) =
        ∏ j ∈ Finset.univ.erase i, w l (Z j) (β j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [he]
    simp only [f, ite_eq_left rfl]
    ring
  have hS' (i : Fin n) : Summable (fun β => p β * ‖Z i + β i‖) := by
    simp_rw [he i]
    exact (product_sum_real (f i) (hf i) (hfS i)).1
  have hE (i : Fin n) :
      (∑' β, p β * ‖Z i + β i‖) ≤ 2*freeHeatBound*(1+torusNorm l (Z i)) := by
    simp_rw [he i]
    rw [(product_sum_real (f i) (hf i) (hfS i)).2, ← Finset.mul_prod_erase Finset.univ
      (fun j => ∑' a, f i j a) (Finset.mem_univ i)]
    have he' : (∏ j ∈ Finset.univ.erase i, ∑' a, f i j a) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj), (weight_moment hl _).2.1]
    rw [he', mul_one]
    simpa only [f, ite_eq_left rfl] using (weight_moment hl (Z i)).2.2.2
  refine ⟨hS.1,hmass,?_,?_⟩
  · simp_rw [Finset.mul_sum]
    exact summable_sum (s := Finset.univ) (fun i _ => hS' i)
  · simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun i _ => hS' i)]
    apply (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hE i)).trans_eq
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]

end KPZ.Contraction
