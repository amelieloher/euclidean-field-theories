module

public import SigmaModel.Proofs.Geom.ImplicitDerivatives.Derivatives

/-! WeightedImplicitDerivatives, P2:L1053. Uniform decay through order three. -/

public section

namespace SigmaModel.ImplicitDerivatives

open Filter
open scoped ENat Matrix Topology

noncomputable section

private def partitionBudget : ℝ :=
  (Fintype.card (OrderedFinpartition 1) : ℝ) +
    (Fintype.card (OrderedFinpartition 2) : ℝ) +
    (Fintype.card (OrderedFinpartition 3) : ℝ)

private theorem card_le_budget (m : ℕ) (hm : 0 < m) (hm3 : m ≤ 3) :
    (Fintype.card (OrderedFinpartition m) : ℝ) ≤ partitionBudget := by
  unfold partitionBudget
  interval_cases m <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (OrderedFinpartition 1)),
    Nat.cast_nonneg (α := ℝ) (Fintype.card (OrderedFinpartition 2)),
    Nat.cast_nonneg (α := ℝ) (Fintype.card (OrderedFinpartition 3))]

private theorem exp_rate {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    Real.exp (-b * d) ≤ Real.exp (-a * d) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hd)

private theorem widen_bound {a b d C D v : ℝ} (h : v ≤ C * Real.exp (-b * d))
    (hCD : C ≤ D) (hD : 0 ≤ D) (hab : a ≤ b) (hd : 0 ≤ d) :
    v ≤ D * Real.exp (-a * d) :=
  h.trans (mul_le_mul hCD (exp_rate hab hd) (Real.exp_nonneg _) hD)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace (X ⊕ Y)]

private theorem anchor_three
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ) (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (z p, p))
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    (he : ∀ᶠ q in 𝓝 p, F (z q, q) = 0)
    {t C M N K : ℝ} (ht : 0 < t) (hC : 0 < C) (hM : 0 < M)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hK' : M * partitionBudget * C * N ^ 4 ≤ K)
    (hrow : ∀ x : X ⊕ Y, ∑ u : X ⊕ Y, Real.exp (-(t / 1728) * dist x u) ≤ N)
    (hF : ∀ k, 0 < k → k ≤ 3 → ∀ x (s : Fin k → X ⊕ Y) l,
      |implicitPartial F (z p, p) x k s| ≤
        C * Real.exp (-t * dist (Sum.inl x : X ⊕ Y) (s l)))
    (hA : IsUnit (implicitHessian F (z p, p)))
    (hInv : ∀ x u, |(implicitHessian F (z p, p))⁻¹ x u| ≤
      M * Real.exp (-t * dist (Sum.inl x : X ⊕ Y) (Sum.inl u))) :
    ∀ m, 0 < m → m ≤ 3 → ∀ x (j : Fin m → Y) i,
      |iteratedFDeriv ℝ m z p (fun l => Pi.single (j l) 1) x| ≤
        K * (K * K ^ 3) ^ 3 * Real.exp (-(t / 1728) *
          dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i))) := by
  have hstep (m : ℕ) (hm : 0 < m) (hm3 : m ≤ 3) (a B : ℝ)
      (ha : t / 144 ≤ a) (hat : a ≤ t) (hB : 1 ≤ B)
      (hprev : ∀ k, 0 < k → k < m → ∀ x (j : Fin k → Y) i,
        |iteratedFDeriv ℝ k z p (fun l => Pi.single (j l) 1) x| ≤
          B * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i)))) :
      ∀ x (j : Fin m → Y) i,
        |iteratedFDeriv ℝ m z p (fun l => Pi.single (j l) 1) x| ≤
          K * B ^ 3 * Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i))) := by
    have hr (x : X ⊕ Y) : ∑ u : X ⊕ Y, Real.exp (-(a / 12) * dist x u) ≤ N :=
      (Finset.sum_le_sum fun u _ => exp_rate (by linarith : t / 1728 ≤ a / 12)
        dist_nonneg).trans (hrow x)
    have hF' k hk hk3 x s l := widen_bound (hF k hk hk3 x s l)
      le_rfl hC.le hat dist_nonneg
    have hInv' x u := widen_bound (hInv x u) le_rfl hM.le hat dist_nonneg
    intro x j i
    have hh := implicit_step F z p hf hz he hm hm3 (by linarith : 0 < a)
      hB hC.le hM.le hN hr hF' hA hInv' hprev x j i
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ = (M * (Fintype.card (OrderedFinpartition m) : ℝ) * C * N ^ 4) * B ^ 3 := by ring
      _ ≤ K * B ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans _ hK'
        gcongr
        exact card_le_budget m hm hm3
  have h1 := hstep 1 (by omega) (by omega) t 1 (by linarith) le_rfl le_rfl
    (fun k hk hlt => False.elim (by omega))
  simp only [one_pow, mul_one] at h1
  have h2 := hstep 2 (by omega) (by omega) (t / 12) K (by linarith) (by linarith) hK
    (fun k hk hlt => by
      have hk1 : k = 1 := by omega
      subst k
      exact h1)
  have hK2 : 1 ≤ K * K ^ 3 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hK)
  have hKK2 : K ≤ K * K ^ 3 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hK)
  have h3 := hstep 3 (by omega) (by omega) (t / 144) (K * K ^ 3)
    (by linarith) (by linarith) hK2 (fun k hk hlt x j i => by
      interval_cases k
      · exact widen_bound (h1 x j i) hKK2 (by positivity) (by linarith) dist_nonneg
      · exact widen_bound (h2 x j i) le_rfl (by positivity) (by linarith) dist_nonneg)
  have hK3 : K * K ^ 3 ≤ K * (K * K ^ 3) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hKK2 3) (by linarith)
  intro m hm hm3 x j i
  interval_cases m
  · exact widen_bound (h1 x j i) (hKK2.trans hK3) (by positivity) (by linarith) dist_nonneg
  · exact widen_bound (h2 x j i) hK3 (by positivity) (by linarith) dist_nonneg
  · exact widen_bound (h3 x j i) le_rfl (by positivity) (by linarith) dist_nonneg

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem pair_bound {k : ℕ} (hk : 0 < k) (x : X ⊕ Y) (lab : Fin k → X ⊕ Y)
    {c D v : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (h : ∀ i, v ≤ D * Real.exp (-c * dist x (lab i))) :
    let labels : Fin (k + 1) → X ⊕ Y := Fin.cons x lab
    ∀ s t : Fin (k + 1), v ≤ D * Real.exp (-(c / 2) * dist (labels s) (labels t)) := by
  let labels : Fin (k + 1) → X ⊕ Y := Fin.cons x lab
  change ∀ s t, v ≤ D * Real.exp (-(c / 2) * dist (labels s) (labels t))
  have hanchor (i : Fin (k + 1)) : v ≤ D * Real.exp (-c * dist x (labels i)) := by
    refine Fin.cases ?_ h i
    simp only [labels, Fin.cons_zero, dist_self, mul_zero, Real.exp_zero, mul_one]
    exact (h ⟨0, hk⟩).trans (mul_le_of_le_one_right hD
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg)))
  intro s t
  have htri := dist_triangle (labels s) x (labels t)
  rw [dist_comm (labels s) x] at htri
  by_cases hdist : dist x (labels s) ≤ dist x (labels t)
  · apply (hanchor t).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD
    linarith [mul_le_mul_of_nonneg_left htri hc.le, mul_le_mul_of_nonneg_left hdist hc.le]
  · apply (hanchor s).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD
    linarith [mul_le_mul_of_nonneg_left htri hc.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge hdist) hc.le]

end

end SigmaModel.ImplicitDerivatives

namespace SigmaModel

open Filter ImplicitDerivatives
open scoped ENat Matrix Topology

theorem WeightedImplicitDerivatives.proof : WeightedImplicitDerivatives.Stmt := by
  classical
  intro C a M b hC ha hM hb κ hκ
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  let N := max 1 (κ (t / 1728))
  have hN : 1 ≤ N := le_max_left _ _
  let K := max 1 (M * partitionBudget * C * N ^ 4)
  have hK : 1 ≤ K := le_max_left _ _
  let D := K * (K * K ^ 3) ^ 3
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, (t / 1728) / 2, hD, by positivity, ?_⟩
  intro X Y _ _ _ _ _ hsum r hr U hU F hF z hz hInv hpart
  have hs := smooth_root hr hU F hF z hz (fun p hp => (hInv p hp).1)
  refine ⟨hs, ?_⟩
  intro p hp k hk hk3 x j
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (z p, p) :=
    hF.contDiffAt ((Metric.isOpen_ball.prod hU).mem_nhds
      ⟨Metric.ball_subset_ball (by linarith) (hz p hp).1, hp⟩)
  have hzs := hs.contDiffAt (hU.mem_nhds hp)
  have he : ∀ᶠ q in 𝓝 p, F (z q, q) = 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (hz q hq).2.1
  have hrow (x : X ⊕ Y) :
      ∑ u : X ⊕ Y, Real.exp (-(t / 1728) * dist x u) ≤ N :=
    (hsum _ (by positivity) x).trans (le_max_right _ _)
  have hF' (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) (x : X) (s : Fin k → X ⊕ Y) l :
      |implicitPartial F (z p, p) x k s| ≤
        C * Real.exp (-t * dist (Sum.inl x : X ⊕ Y) (s l)) := by
    have h := hpart p hp k (by omega) hk3 x s 0 l.succ
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    exact widen_bound h le_rfl hC.le (min_le_left _ _) dist_nonneg
  have hInv' x u := widen_bound ((hInv p hp).2 x u) le_rfl hM.le
    (min_le_right a b) dist_nonneg
  have hbound := anchor_three F z p hf hzs he ht hC hM hN hK (le_max_right _ _)
    hrow hF' (hInv p hp).1 hInv' k (by omega) hk3 x j
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hzs.of_le (by simp)) hp]
  exact pair_bound (by omega : 0 < k) (Sum.inl x : X ⊕ Y) (fun i => Sum.inr (j i))
    (by positivity : 0 < t / 1728) hD.le hbound

end SigmaModel

