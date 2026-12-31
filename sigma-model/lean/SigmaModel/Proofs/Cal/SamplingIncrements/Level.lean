module

public import SigmaModel.Defs.Cal.Setup
import SigmaModel.Proofs.Pred.Incoming.Regular
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Stiff.Prediction.Free
import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
import SigmaModel.Proofs.Stiff.RatioEstimate.Tensors
import SigmaModel.Proofs.Point.Susceptibility.Scales

/-!
# The level energies of a chain and the side of a level, for CalSamplingIncrements

P2:L4606: every level energy `U` of a chain is regular and its increments are local, with
constants depending on the rules only, and the sides of all levels are large for large `H`.
The kernel decay is the argument of `Proofs/Del/LocalIncrement/Level.lean`, stated there for the
rules of the deletion sections.
-/

public section

namespace SigmaModel.CalSamplingIncrements

open Compact Stiff Cal SigmaModel.Pred DriftHighPrediction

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

/-- Uniformly in the chain, the grid and the level, the level energy is regular and its
increments are local. P2:L4606. -/
theorem level_energy (r : Rules) (hr : r.Valid) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
    ∀ (ref : Bool) (i : Fin (s.J+1)), 1 ≤ D.b i.val →
      letI := s.levelNeZero hs ref i
      IsRegularEnergy r.t.τ C a ((D.laws ref).U i) ∧
        IncrementMatch true r.t.τ C r.η r.s₀ ((D.laws ref).U i) ((D.laws ref).U i) := by
  obtain ⟨hn, hL, -, -, ht, -, -, hM, hM', -, -, -, -, hh, hCL, hcsp, -, hα, hA, hE, hcK,
    -⟩ := hr
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  obtain ⟨B, κ₀, hB, hκ₀, hdec⟩ :=
    kernel_decay r.F hh hCL hA hE hα hcK r.L (by omega)
  set κ := min r.csp κ₀ with hκ
  have hκ0 : 0 < κ := lt_min hcsp hκ₀
  obtain ⟨C, a, hC, ha, hreg⟩ :=
    CutIncomingRegular.proof r.n hn κ B hκ0 hB (r.M 4) r.M' (hM 4) hM'
  refine ⟨max C 1, a, lt_max_of_lt_right one_pos, ha, ?_⟩
  intro s hs D hD ref i hb
  obtain ⟨hsn, hsL, -, -, -, -, -, hLev, -⟩ := hD
  rw [← hsn] at hreg
  have hne := s.levelNeZero hs ref i
  have h3 : 3 ≤ s.sideAt ref i := hs.2.2.2.2.2.2.2.2.1 ref i (Nat.lt_succ_iff.mp i.isLt)
  obtain ⟨h1, -, href, htrue, hstrip, -⟩ := hLev i
  obtain ⟨hstep, hinc⟩ := h1 ref
  have hK : ∀ x y, |D.K ref i x y| ≤ B * Real.exp (-(2*κ)*siteDist x y) := by
    have hfold : StripBound r.L r.α r.A r.E r.cK (D.K ref i)
        (planeFold (s.sideAt ref i) (convKer (D.κ i))) := by
      cases ref
      · rw [← hsL]
        exact hstrip
      · intro x y
        rw [htrue, sub_self, abs_zero]
        have : 0 ≤ stripWeight r.L r.α r.E x := by unfold stripWeight; positivity
        positivity
    intro x y
    refine (hdec _ _ _ _ _ hb href hfold x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _)
    have := min_le_right r.csp κ₀
    linarith
  have hR := hreg _ h3 (D.b i.val) r.t.τ r.p r.M (zero_lt_one.trans_le hb) hτ rfl _ _
    (stepRegular_mono hstep (min_le_left r.csp κ₀) (fun m => (hM m).le) hM'.le
      (zero_le_one.trans hb))
    (fun x y => (hK x y).trans_eq (by ring_nf))
  constructor
  · obtain ⟨c1, c2, c3, c4⟩ := hR
    exact ⟨c1, c2,
      fun q hq m hm hm' I v hv => (c3 q hq m hm hm' I v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)),
      fun q hq q' hq' m hm hm' I v hv j s hs => (c4 q hq q' hq' m hm hm' I v hv j s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  · intro A A' s' hs' m hm q₀ q₁ v₀ v₁ c0 c1 c2 c3 c4 c5 c6 c7
    refine (hinc A A' s' hs' m hm q₀ q₁ v₀ v₁ c0 c1 c2 c3 c4 c5 c6 c7).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _)) (Real.exp_nonneg _)

/-- The sides of all levels are large once the strengths are, since the last weak scale is at
least proportional to the strength. P2:L4606, "for large H". -/
theorem side_large (r : Rules) (hr : r.Valid) (N : ℕ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      r.ChainInput D → H₀ ≤ s.H → ∀ (ref : Bool) (i : Fin (s.J+1)), N ≤ s.sideAt ref i := by
  have hn : (3 : ℝ) ≤ r.n := by exact_mod_cast hr.1
  have ha : 0 < r.a := hr.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨max 1 (((N : ℝ) + 1) * ((r.n : ℝ) - 2) * Real.exp r.C₁ / r.a), le_max_left _ _, ?_⟩
  intro s hs D hD hH ref i
  obtain ⟨hsn, -, -, -, hR, -, -, -, -, hClock, -⟩ := hD
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hL0 : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  obtain ⟨-, -, hbH, -, hcomp, -⟩ := hClock
  have hb : s.H ≤ D.b i.val := hbH _ hi
  have hb1 : 1 ≤ D.b i.val := hs.2.2.2.2.1.trans hb
  have hLr : (0 : ℝ) < (s.L : ℝ)^i.val := pow_pos (by exact_mod_cast hL0) _
  -- the weak scale at this level
  have hlog := (abs_le.mp (hcomp _ hi).1).2
  have hexp : rBeta s.n (D.b i.val) * Real.exp (-r.C₁) * (s.L : ℝ)^i.val ≤ rBeta s.n s.β := by
    have e : (s.L : ℝ)^i.val = Real.exp (i.val * Real.log s.L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hL0)]
    rw [e, rBeta, rBeta, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hlow := PointSusceptibilityTools.rBeta_lower hs.1 hb1
  have hn2 : (0 : ℝ) < (r.n : ℝ) - 2 := by linarith
  rw [hsn] at hlow hexp hR
  -- the side of the compact grid
  have hmain : r.a * Real.exp (-r.C₁) * (D.b i.val / ((r.n : ℝ) - 2)) * (s.L : ℝ)^i.val ≤
      (s.R : ℝ) := calc
    _ ≤ r.a * Real.exp (-r.C₁) * rBeta r.n (D.b i.val) * (s.L : ℝ)^i.val := by gcongr
    _ = r.a * (rBeta r.n (D.b i.val) * Real.exp (-r.C₁) * (s.L : ℝ)^i.val) := by ring
    _ ≤ r.a * rBeta r.n s.β := mul_le_mul_of_nonneg_left hexp ha.le
    _ ≤ _ := hR
  have hdiv : s.R < (side s.L s.R i + 1) * s.L ^ i.val :=
    (Nat.div_lt_iff_lt_mul (pow_pos hL0 _)).1 (Nat.lt_succ_self (side s.L s.R i))
  have hdiv' : (s.R : ℝ) < ((side s.L s.R i : ℝ) + 1) * (s.L : ℝ)^i.val := by
    exact_mod_cast hdiv
  have hlt := lt_of_mul_lt_mul_right (hmain.trans_lt hdiv') hLr.le
  have hN : (N : ℝ) + 1 ≤ r.a * Real.exp (-r.C₁) * (D.b i.val / ((r.n : ℝ) - 2)) := by
    have h1 := (le_max_right _ _).trans (hH.trans hb)
    rw [div_le_iff₀ ha] at h1
    have h2 : r.a * Real.exp (-r.C₁) * (D.b i.val / ((r.n : ℝ) - 2)) =
        D.b i.val * r.a / (((r.n : ℝ) - 2) * Real.exp r.C₁) := by
      rw [Real.exp_neg]
      field_simp
    rw [h2, le_div_iff₀ (mul_pos hn2 (Real.exp_pos _))]
    linarith
  have hfalse : N ≤ s.sideAt false i := by
    have h : (N : ℝ) + 1 < (side s.L s.R i : ℝ) + 1 := hN.trans_lt hlt
    have h' : N < side s.L s.R i := by exact_mod_cast (by linarith : (N : ℝ) < side s.L s.R i)
    exact h'.le
  cases ref
  · exact hfalse
  · refine hfalse.trans ?_
    -- the reference grid is larger
    have hdivJ : s.R < (side s.L s.R s.J + 1) * s.L ^ s.J :=
      (Nat.div_lt_iff_lt_mul (pow_pos hL0 _)).1 (Nat.lt_succ_self (side s.L s.R s.J))
    rw [show s.L ^ s.J = s.L ^ (s.J - i.val) * s.L ^ i.val by
      rw [← pow_add, Nat.sub_add_cancel hi], ← mul_assoc] at hdivJ
    have hjdiv := (Nat.div_lt_iff_lt_mul (pow_pos hL0 i.val)).2 hdivJ
    have hm : 0 < s.mesh := hs.2.2.2.1
    have hmod := Nat.mod_lt (4 * (side s.L s.R s.J + 1) + s.mesh - 1) hm
    have hsplit := Nat.div_add_mod (4 * (side s.L s.R s.J + 1) + s.mesh - 1) s.mesh
    have hround : side s.L s.R s.J + 1 ≤ referenceTerminal s.mesh s.R s.J s.L := by
      change _ ≤ s.mesh * ((4 * (side s.L s.R s.J + 1) + s.mesh - 1) / s.mesh)
      omega
    change side s.L s.R i ≤ referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - i.val)
    exact hjdiv.le.trans (Nat.mul_le_mul_right _ hround)

end SigmaModel.CalSamplingIncrements
