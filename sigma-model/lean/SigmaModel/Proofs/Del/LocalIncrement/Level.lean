module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Pred.Incoming.Regular
public import SigmaModel.Proofs.Pred.Incoming.ScalarHessian
public import SigmaModel.Proofs.Stiff.Prediction.Free
public import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
public import SigmaModel.Proofs.Stiff.RatioEstimate.Tensors

/-!
# The energy of every level of a valid chain, for `DelLocalIncrement` (P2:L4476)

Uniformly in the chain and the level, including the terminal one: the level energy is regular,
its scalar Hessian `K` is symmetric with vanishing row sums and decays exponentially, and the
increments of the energy are local. The decay comes from the strip bound against the folded
reference kernel.
-/

public section

namespace SigmaModel.DelLocalIncrement

open Compact Stiff Del SigmaModel.Pred DriftHighPrediction

/-- A matrix close to a folded reference form decays, uniformly in the torus. -/
private theorem kernel_decay (F : FormClass) {h CL A E α cK : ℝ} (hh : 0 < h) (hCL : 0 < CL)
    (hA : 0 < A) (hE : 0 < E) (hα : 0 < α) (hcK : 0 < cK) (L : ℕ) (hL : 1 ≤ L) :
    ∃ B κ : ℝ, 0 < B ∧ 0 < κ ∧ ∀ (R : ℕ) [NeZero R] (b : ℝ) (κ₁ κ₀ : Lattice → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 1 ≤ b → ReferenceBound F h CL b κ₁ κ₀ →
      StripBound L α A E cK K (planeFold R (convKer κ₁)) →
      ∀ x y, |K x y| ≤ B * Real.exp (-(2*κ)*siteDist x y) := by
  set r := min (F.rate/2) (h/2) with hr
  have hr0 : 0 < r := lt_min (half_pos F.rate_pos) (half_pos hh)
  set M := max F.upper 0 + CL with hM
  have hM0 : 0 < M := by
    have := le_max_right F.upper 0
    rw [hM]; linarith
  set s := min (r/4) cK with hs
  have hs0 : 0 < s := lt_min (by positivity) hcK
  have hZ : 0 ≤ latticeExpSum (r/2) := (latticeExpSum_pos (half_pos hr0)).le
  refine ⟨M * latticeExpSum (r/2) + A*(1+E), s/2, by positivity, half_pos hs0, ?_⟩
  intro R _ b κ₁ κ₀ K hb href hstrip x y
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hP := UniformPrediction.pair_of_reference hh (div_nonneg hCL.le hb0.le) href
  have hκ (z : Lattice) : |κ₁ z| ≤ M * Real.exp (-r * stepNorm z) := by
    have h0 : |κ₀ z| ≤ max F.upper 0 * Real.exp (-r * stepNorm z) := by
      have hd := href.1.decay {z}
      rw [Finset.sum_singleton] at hd
      have h1 : |κ₀ z| ≤ F.upper * Real.exp (-(F.rate * euclNorm z)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hd
      refine h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (le_max_right _ _))
      have h2 := stepNorm_le_two_eucl z
      have h3 : r * stepNorm z ≤ F.rate/2 * stepNorm z :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h2 F.rate_pos.le]
    have h1 : |(κ₁ - κ₀) z| ≤ CL * Real.exp (-r * stepNorm z) := by
      refine (hP.entry z).trans (mul_le_mul ((div_le_self hCL.le hb))
        (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hCL.le)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
    have h2 : κ₁ z = κ₀ z + (κ₁ - κ₀) z := by simp
    rw [h2, hM, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h0 h1)
  have hfold := ReferenceRatioEstimate.planeFold_entry_le (R := R) hr0 hM0.le
    (fun z => (hκ z).trans_eq (by rw [ReferenceRatioEstimate.latticeSize_eq_stepNorm])) x y
  have hfold' : |planeFold R (convKer κ₁) x y| ≤
      M * latticeExpSum (r/2) * Real.exp (-s*siteDist x y) := by
    refine hfold.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h1 := ReferenceRatioEstimate.siteDist_le_two_square_dist x y
    have h2 : s * siteDist x y ≤ r/4 * siteDist x y :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ r/4 by positivity)]
  have hw : stripWeight L α E x ≤ 1+E := by
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
    have hc : (0:ℝ) ≤ cutDistance x := Nat.cast_nonneg _
    have h1 : Real.exp (-α * cutDistance x / L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc) hL0)
    have h2 : Real.exp (-α * cutDistance x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)
    exact add_le_add h1 (mul_le_of_le_one_right hE.le h2)
  have hw0 : 0 ≤ stripWeight L α E x := by unfold stripWeight; positivity
  have hdiff : |K x y - planeFold R (convKer κ₁) x y| ≤
      A*(1+E) * Real.exp (-s*siteDist x y) := by
    refine (hstrip x y).trans (mul_le_mul (mul_le_mul (div_le_self hA.le (by exact_mod_cast hL))
      hw hw0 hA.le) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  have he : -(2*(s/2))*(siteDist x y : ℝ) = -s*siteDist x y := by ring
  rw [he, add_mul]
  have h := abs_add_le (planeFold R (convKer κ₁) x y)
    (K x y - planeFold R (convKer κ₁) x y)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add hfold' hdiff)

/-- The jet bounds of a step stay true at a smaller decay rate. -/
private theorem stepRegular_mono {R n : ℕ} [NeZero R] {τ rate rate' b M' p : ℝ} {M : ℕ → ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) (hr : rate' ≤ rate) (hM : ∀ m, 0 ≤ M m)
    (hM' : 0 ≤ M') (hb : 0 ≤ b) : StepRegular τ rate' b M M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m h1 h8 I v hv q hq => ?_⟩
  obtain ⟨ha, hd⟩ := h.2.2.2 m h1 h8 I v hv q hq
  refine ⟨ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM _)),
    fun q' hq' j l hl => (hd q' hq' j l hl).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)
  · split_ifs
    · exact hM'
    · exact Real.rpow_nonneg hb _

/-- Uniform facts on the energy of every level of a valid chain. -/
theorem level_data {L : ℕ} (r : Rules 3 L) (hr : r.Valid) :
    ∃ C a B κ : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < B ∧ 0 < κ ∧
    ∀ (H β : ℝ) (R : ℕ), ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ (U : Config (Site ((r.schedule H β R).sideAt false i)
          ((r.schedule H β R).sideAt false i)) 3 → ℝ), U = (D.laws false).U i →
      ∃ K : Matrix (Site ((r.schedule H β R).sideAt false i)
          ((r.schedule H β R).sideAt false i))
          (Site ((r.schedule H β R).sideAt false i)
          ((r.schedule H β R).sideAt false i)) ℝ,
        IsRegularEnergy r.t.τ C a U ∧ IsScalarHessian U K ∧ K.transpose = K ∧
        (∀ x, ∑ y, K x y = 0) ∧
        (∀ x y, |K x y| ≤ B * Real.exp (-(2*κ)*siteDist x y)) ∧
        IncrementMatch true r.t.τ C r.η r.s₀ U U := by
  obtain ⟨-, hL, -, -, ht, hh, hCL, hcsp, -, hα, hA, hE, hcK, hM, hM', -⟩ := hr
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  obtain ⟨B, κ₀, hB, hκ₀, hdec⟩ :=
    kernel_decay r.F hh hCL hA hE hα hcK L (by omega)
  set κ := min r.csp κ₀ with hκ
  have hκ0 : 0 < κ := lt_min hcsp hκ₀
  obtain ⟨C, a, hC, ha, hreg⟩ :=
    CutIncomingRegular.proof 3 le_rfl κ B hκ0 hB (r.M 4) r.M' (hM 4) hM'
  refine ⟨max C 1, a, B, κ, le_max_right _ _, ha, hB, hκ0, ?_⟩
  intro H β R hs D hD i U hU
  have hne := (r.schedule H β R).levelNeZero hs false i
  have hb : 1 ≤ D.b i.val :=
    hs.2.2.2.2.1.trans (hD.2.2.2.1.2.2.1 i.val (Nat.lt_succ_iff.mp i.isLt))
  have h3 : 3 ≤ (r.schedule H β R).sideAt false i :=
    hs.2.2.2.2.2.2.2.2.1 false i (Nat.lt_succ_iff.mp i.isLt)
  obtain ⟨h1, -, href, -, hstrip, -⟩ := hD.2.1 i
  obtain ⟨hstep, hinc⟩ := h1 false
  subst hU
  refine ⟨D.K false i, ?_⟩
  have hK (x y) : |D.K false i x y| ≤ B * Real.exp (-(2*κ)*siteDist x y) := by
    refine (hdec _ _ _ _ _ hb href hstrip x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _)
    have := min_le_right r.csp κ₀
    linarith
  have hsym := CutScalarHessian.proof 3 _ le_rfl h3 r.t.τ hτ _ (D.K false i) hstep.1
    hstep.2.1 hstep.2.2.1
  have hR := hreg _ h3 (D.b i.val) r.t.τ r.power r.M (zero_lt_one.trans_le hb) hτ rfl _ _
    (stepRegular_mono hstep (min_le_left r.csp κ₀) (fun m => (hM m).le) hM'.le
      (zero_le_one.trans hb))
    (fun x y => (hK x y).trans_eq (by ring_nf))
  refine ⟨?_, hstep.2.2.1, hsym.1, hsym.2, hK, ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hR
    exact ⟨c1, c2,
      fun q hq m hm hm' I v hv => (c3 q hq m hm hm' I v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)),
      fun q hq q' hq' m hm hm' I v hv j s hs => (c4 q hq q' hq' m hm hm' I v hv j s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  · intro A A' s hs' m hm q₀ q₁ v₀ v₁ c0 c1 c2 c3 c4 c5 c6 c7
    refine (hinc A A' s hs' m hm q₀ q₁ v₀ v₁ c0 c1 c2 c3 c4 c5 c6 c7).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _)) (Real.exp_nonneg _)

end SigmaModel.DelLocalIncrement
