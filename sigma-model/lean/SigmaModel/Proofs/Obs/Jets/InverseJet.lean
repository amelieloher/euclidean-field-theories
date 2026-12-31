module

public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import Mathlib.Order.Preorder.Finite

/-!
# Recovering a jet through a coordinate change with derivative the identity

In the comparison used at L1818, the singleton partition of the chain rule carries the
derivative of the original function. Every other partition uses lower outer orders.
-/

public section

namespace SigmaModel.ObsJets

open ContinuousLinearMap ContinuousMultilinearMap

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem multilinear_norm_le {j : ℕ} {L : V [×j]→L[ℝ] W} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ v : Fin j → V, (∀ i, ‖v i‖ ≤ 1) → ‖L v‖ ≤ D) : ‖L‖ ≤ D := by
  apply ContinuousMultilinearMap.opNorm_le_bound hD
  intro v
  let u := fun i => ‖v i‖⁻¹ • v i
  have hu (i : Fin j) : ‖u i‖ ≤ 1 := by
    by_cases hi : ‖v i‖ = 0
    · simp [u, hi]
    · simp [u, norm_smul, hi]
  have hv : v = fun i => ‖v i‖ • u i := by
    funext i
    by_cases hi : ‖v i‖ = 0
    · simp [norm_eq_zero.mp hi]
    · simp [u, smul_smul, hi]
  calc
    _ = ‖(∏ i, ‖v i‖) • L u‖ := by
      congr 1
      conv_lhs => rw [hv]
      rw [map_smul_univ]
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm D]
      exact mul_le_mul_of_nonneg_left (h u hu) (by positivity)

private theorem partition_eq_atomic {j : ℕ} (c : OrderedFinpartition j) (h : c.length = j) :
    c = OrderedFinpartition.atomic j := by
  obtain ⟨len, sizes, pos, emb, mono, order, disjoint, cover⟩ := c
  change len = j at h
  subst len
  have hsum : ∑ i, sizes i = j := by
    have hc := Fintype.card_congr
      (OrderedFinpartition.equivSigma ⟨j, sizes, pos, emb, mono, order, disjoint, cover⟩)
    simpa [Fintype.card_sigma] using hc
  have hsize (i : Fin j) : sizes i = 1 := by
    have hh : ∑ k ∈ Finset.univ.erase i, 1 ≤ ∑ k ∈ Finset.univ.erase i, sizes k :=
      Finset.sum_le_sum fun k _ => pos k
    have he := Finset.sum_erase_add Finset.univ sizes (Finset.mem_univ i)
    have he' := Finset.sum_erase_add Finset.univ (fun _ : Fin j => 1) (Finset.mem_univ i)
    rw [hsum] at he
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he'
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hh
    have := pos i
    omega
  obtain rfl : sizes = fun _ => 1 := funext hsize
  have he : (fun i => emb i 0) = id := by
    apply StrictMono.eq_id
    simpa using order
  have he' : emb = fun i _ => i := by
    funext i j
    have : j = 0 := Subsingleton.elim _ _
    rw [this]
    exact congrFun he i
  subst emb
  rfl

variable {f : V → W} {g : V → V}

private theorem iterated_comp_atomic {j : ℕ} (h : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ V)
    (v : Fin j → V) :
    ((ftaylorSeries ℝ f 0).compAlongOrderedFinpartition (ftaylorSeries ℝ g 0)
      (OrderedFinpartition.atomic j)) v = iteratedFDeriv ℝ j f 0 v := by
  change (iteratedFDeriv ℝ j f 0)
    (fun i => iteratedFDeriv ℝ 1 g 0 (fun _ => v i)) = _
  simp [h]
 
private theorem partition_term_bound {j : ℕ} {D M : ℝ} (hD : 1 ≤ D) (hM : 0 ≤ M)
    (c : OrderedFinpartition j) (hf : ‖iteratedFDeriv ℝ c.length f 0‖ ≤ M)
    (hg : ∀ k ≤ j, ‖iteratedFDeriv ℝ k g 0‖ ≤ D)
    (v : Fin j → V) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖((ftaylorSeries ℝ f 0).compAlongOrderedFinpartition (ftaylorSeries ℝ g 0) c) v‖ ≤
      M * D ^ j := by
  let u := fun i : Fin c.length =>
    iteratedFDeriv ℝ (c.partSize i) g 0 (fun k => v (c.emb i k))
  change ‖iteratedFDeriv ℝ c.length f 0 u‖ ≤ _
  have hu (i : Fin c.length) : ‖u i‖ ≤ D := by
    have hp : ‖fun k => v (c.emb i k)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun k => hv (c.emb i k))
    exact ((iteratedFDeriv ℝ (c.partSize i) g 0).unit_le_opNorm hp).trans
      (hg (c.partSize i) (c.partSize_le i))
  refine ((iteratedFDeriv ℝ c.length f 0).le_opNorm u).trans
    (mul_le_mul hf ?_ (by positivity) hM)
  calc
    _ ≤ ∏ _ : Fin c.length, D := by
      gcongr with i _
      exact hu i
    _ ≤ _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hD c.length_le

private theorem norm_iterated_of_comp {j : ℕ} {D M N : ℝ} (hD : 1 ≤ D) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0)
    (hg0 : g 0 = 0) (hg1 : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ V)
    (hgb : ∀ k ≤ j, ‖iteratedFDeriv ℝ k g 0‖ ≤ D)
    (hfb : ∀ k < j, ‖iteratedFDeriv ℝ k f 0‖ ≤ M)
    (hfg : ‖iteratedFDeriv ℝ j (f ∘ g) 0‖ ≤ N) :
    ‖iteratedFDeriv ℝ j f 0‖ ≤ N + Fintype.card (OrderedFinpartition j) * (M * D ^ j) := by
  classical
  apply multilinear_norm_le (by positivity)
  intro v hv
  let a := OrderedFinpartition.atomic j
  let P := fun c => ((ftaylorSeries ℝ f 0).compAlongOrderedFinpartition (ftaylorSeries ℝ g 0) c) v
  let S := Finset.univ.erase a
  have he := congrArg (fun L : V [×j]→L[ℝ] W => L v)
    (iteratedFDeriv_comp (show ContDiffAt ℝ j f (g 0) by rwa [hg0]) hg le_rfl)
  have he' : iteratedFDeriv ℝ j (f ∘ g) 0 v =
      (∑ c ∈ S, P c) + iteratedFDeriv ℝ j f 0 v := by
    have ha : P a = iteratedFDeriv ℝ j f 0 v := iterated_comp_atomic hg1 v
    rw [← ha]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simpa only [hg0, FormalMultilinearSeries.taylorComp, sum_apply] using he
  have hdiff : iteratedFDeriv ℝ j f 0 v =
      iteratedFDeriv ℝ j (f ∘ g) 0 v - ∑ c ∈ S, P c := by rw [he']; abel
  have hv' : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hv
  have hP : ∀ c ∈ S, ‖P c‖ ≤ M * D ^ j := by
    intro c hc
    have hne := (Finset.mem_erase.mp hc).1
    have hl : c.length < j := c.length_le.lt_of_ne (fun h => hne (partition_eq_atomic c h))
    exact partition_term_bound hD hM c (hfb _ hl) hgb v hv
  rw [hdiff]
  refine (norm_sub_le _ _).trans (add_le_add
    (((iteratedFDeriv ℝ j (f ∘ g) 0).unit_le_opNorm hv').trans hfg) ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hP).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) (by positivity)

/-- The inverse estimate only uses local smoothness and the derivative bounds at the center. -/
theorem inverse_chart_jet_bound (r : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V W : Type*}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (f : V → W) (g : V → V) (N : ℝ), 0 ≤ N →
      ContDiffAt ℝ r f 0 → ContDiffAt ℝ r g 0 → g 0 = 0 →
      fderiv ℝ g 0 = ContinuousLinearMap.id ℝ V →
      (∀ k ≤ r, ‖iteratedFDeriv ℝ k g 0‖ ≤ D) →
      (∀ k ≤ r, ‖iteratedFDeriv ℝ k (f ∘ g) 0‖ ≤ N) →
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤ C * N := by
  induction r with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro V W _ _ _ _ f g N _ _ _ hg0 _ _ hfg k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa [norm_iteratedFDeriv_zero, hg0] using hfg 0 le_rfl
  | succ r ih =>
    obtain ⟨C, hC, hc⟩ := ih
    let P : ℝ := Fintype.card (OrderedFinpartition (r + 1)) * D ^ (r + 1)
    have hP : 0 ≤ P := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hD) _)
    refine ⟨C + (1 + P * C), by positivity, ?_⟩
    intro V W _ _ _ _ f g N hN hf hg hg0 hg1 hgb hfg k hk
    have hl : (r : WithTop ℕ∞) ≤ ↑(r + 1 : ℕ) := by exact_mod_cast Nat.le_succ r
    have h := hc f g N hN (hf.of_le hl) (hg.of_le hl) hg0 hg1
      (fun k hk => hgb k (hk.trans (Nat.le_succ r))) fun k hk => hfg k (hk.trans (Nat.le_succ r))
    rcases hk.eq_or_lt with rfl | hk
    · have hd := norm_iterated_of_comp hD (mul_nonneg hC.le hN) hN hf hg hg0 hg1 hgb
        (fun k hk => h k (Nat.le_of_lt_succ hk)) (hfg _ le_rfl)
      refine hd.trans ?_
      have he : N + Fintype.card (OrderedFinpartition (r + 1)) * (C * N * D ^ (r + 1)) =
          (1 + P * C) * N := by dsimp [P]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hN
    · exact (h k (Nat.le_of_lt_succ hk)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN)

end

end SigmaModel.ObsJets
