module

public import SigmaModel.Statements.Moves.Rules
public import SigmaModel.Proofs.Moves.Flow.BondDistance
public import SigmaModel.Proofs.Moves.Potential.Geometry

/-!
# `CompactRunningSpin.Stmt` (P2:L1686–1706)

No first exit from the running domain. All chords stay below `3τ/32`, so one move changes a
weighted sum by at most a constant times `exp (-rate * dist)` of its centre. A nearby ordinary
move leaves the weighted sum below `4.06 T`; the moves centred beyond the fixed distance `D`
add at most `T/4` altogether, uniformly in the torus side.
-/

public section

open SigmaModel.Compact SigmaModel.Bg.PathGeometry
namespace SigmaModel
namespace CompactRunningSpin

variable {n R : ℕ} [NeZero R]

/-- One weighted sum is at most the supremum. -/
private theorem weighted_le_Ecut (rate : ℝ) (q : Config (Site R R) n) (x : Site R R) :
    weightedEnergy rate q x ≤ Ecut rate q :=
  le_ciSup (f := fun x => weightedEnergy rate q x) (Finite.bddAbove_range _) x

/-- A bond has weight one at its own base point. -/
private theorem chord_pow_le (rate : ℝ) (q : Config (Site R R) n) (e : Bond R) :
    chord q e ^ p ≤ weightedEnergy rate q e.1 := by
  have h0 : bondDistance e.1 e = 0 := by
    have : siteDist e.1 e.1 = 0 := by simp [siteDist]
    simp [bondDistance, this]
  have h := Finset.single_le_sum
    (f := fun e' : Bond R => Real.exp (-rate * bondDistance e.1 e') * chord q e' ^ p)
    (fun e' _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.mem_univ e)
  simpa [h0, weightedEnergy] using h

/-- Initial chords are short, P2:L1686. -/
private theorem initial_chord {d : Tests} (hd : d.Valid)
    (hsmall : (8 * d.T) ^ (1 / p) < d.τ / 32) {q : Config (Site R R) n}
    (hq : Ecut d.rate q ≤ 3 * d.T) (e : Bond R) : chord q e ≤ 3 * d.τ / 32 := by
  obtain ⟨-, -, -, -, hτ, -, -, hT, -⟩ := hd
  have hp : (0 : ℝ) < p := by norm_num [p]
  have hc : 0 ≤ chord q e := norm_nonneg _
  have h8 : chord q e ^ p ≤ 8 * d.T :=
    ((chord_pow_le d.rate q e).trans (weighted_le_Ecut _ _ _)).trans (by linarith)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hc _) h8 (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  linarith

omit [NeZero R] in
/-- The chord bound survives every certified move. -/
private theorem step_chord {d : Tests} {q q' : Config (Site R R) n} {y : Site R R} {r : ℕ}
    (hout : ∀ z ∉ ball y r, q z = q' z)
    (hin : ∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
      chord q e ≤ 3 * d.τ / 32 ∧ chord q' e ≤ 3 * d.τ / 32)
    (h : ∀ e : Bond R, chord q e ≤ 3 * d.τ / 32) (e : Bond R) :
    chord q' e ≤ 3 * d.τ / 32 := by
  by_cases he : e.1 ∈ ball y r ∨ e.tip ∈ ball y r
  · exact (hin e he).2
  · rw [not_or] at he
    have : chord q' e = chord q e := by
      unfold chord
      rw [hout _ he.1, hout _ he.2]
    exact this ▸ h e

/-- Bound on the effect of one move of radius at most `k`, per unit of the exponential. -/
private noncomputable def moveConstant (rate : ℝ) (k : ℕ) : ℝ :=
  2 * (4 * k + 3) ^ 2 * Real.exp (rate * (2 * k + 1))

/-- A move with short chords changes a weighted sum by an exponentially small amount,
P2:L1688–1691. -/
private theorem move_rise {rate : ℝ} (hrate : 0 ≤ rate) {q q' : Config (Site R R) n}
    {y : Site R R} {r k : ℕ} (hr : r ≤ k) (hout : ∀ z ∉ ball y r, q z = q' z)
    (hc : ∀ e : Bond R, chord q' e ≤ 1) (x : Site R R) :
    weightedEnergy rate q' x ≤ weightedEnergy rate q x +
      moveConstant rate k * Real.exp (-rate * siteDist x y) := by
  set S : Finset (Bond R) :=
    Finset.univ.filter fun e => e.1 ∈ ball y r ∨ e.tip ∈ ball y r with hS
  set b : ℝ := Real.exp (rate * (2 * k + 1)) * Real.exp (-rate * siteDist x y) with hb
  have hends (e : Bond R) (he : e ∈ S) :
      siteDist y e.1 ≤ 2 * k + 1 ∧ siteDist y e.tip ≤ 2 * k + 1 := by
    have hstep : siteDist e.1 e.tip ≤ 1 := dist_step_le e
    rcases (Finset.mem_filter.mp he).2 with h | h
    · have h₁ := MovePotential.ball_dist h
      rw [dist_comm] at h₁
      have h₂ := dist_triangle y e.1 e.tip
      omega
    · have h₁ := MovePotential.ball_dist h
      rw [dist_comm] at h₁
      have h₂ := dist_triangle y e.tip e.1
      rw [dist_comm e.tip e.1] at h₂
      omega
  have hterm (e : Bond R) :
      Real.exp (-rate * bondDistance x e) * chord q' e ^ p ≤
        Real.exp (-rate * bondDistance x e) * chord q e ^ p + if e ∈ S then b else 0 := by
    split_ifs with he
    · have hdist := (abs_le.mp (CompactFlow.bondDistance_sub_le x y e (2 * k + 1)
        (hends e he).1 (hends e he).2)).2
      have hw : Real.exp (-rate * bondDistance x e) ≤ b := by
        rw [hb, ← Real.exp_add, Real.exp_le_exp]
        push_cast at hdist
        nlinarith [mul_le_mul_of_nonneg_left hdist hrate]
      have h1 : chord q' e ^ p ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (hc e) (by norm_num [p])
      have h0 : 0 ≤ Real.exp (-rate * bondDistance x e) * chord q e ^ p :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have := (mul_le_of_le_one_right (Real.exp_nonneg _) h1).trans hw
      linarith
    · have he' : e.1 ∉ ball y r ∧ e.tip ∉ ball y r := by
        simpa [hS, not_or] using he
      have : chord q' e = chord q e := by
        unfold chord
        rw [hout _ he'.1, hout _ he'.2]
      rw [this, add_zero]
  have hcard : S.card ≤ 2 * (4 * k + 3) ^ 2 := by
    have hsub : S ⊆ ball y (2 * k + 1) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro e he
      refine Finset.mem_product.mpr ⟨MovePotential.mem_ball_of_dist ?_, Finset.mem_univ _⟩
      rw [dist_comm]
      exact (hends e he).1
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 2
      ((MovePotential.ball_card_bound y (2 * k + 1)).trans_eq (by ring))
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hterm e
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have hcard' : (S.card : ℝ) ≤ 2 * (4 * k + 3) ^ 2 := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ b)).trans_eq ?_
  rw [hb, moveConstant]
  ring

/-- The moves centred beyond `D` have a uniformly small total weight, P2:L1689–1691. -/
private theorem far_sum {h N D : ℕ} {rate : ℝ} (hrate : 0 < rate) (y : Fin h → Site R R)
    (hN : ∀ z, (Finset.univ.filter fun i => y i = z).card ≤ N) (x : Site R R)
    (J : Finset (Fin h)) (hJ : ∀ j ∈ J, D < siteDist x (y j)) :
    ∑ j ∈ J, Real.exp (-rate * siteDist x (y j)) ≤
      N * (Real.exp (-(rate / 2) * D) * CompactMargins.expMass (rate / 2)) := by
  set f : Site R R → ℝ := fun z =>
    Real.exp (-(rate / 2) * D) * Real.exp (-(rate / 2) * siteDist x z) with hf
  have hle (j : Fin h) (hj : j ∈ J) : Real.exp (-rate * siteDist x (y j)) ≤ f (y j) := by
    have hd : (D : ℝ) ≤ siteDist x (y j) := by exact_mod_cast (hJ j hj).le
    simp only [hf]
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hd hrate.le]
  have hf0 (z : Site R R) : 0 ≤ f z := by positivity
  calc
    _ ≤ ∑ j ∈ J, f (y j) := Finset.sum_le_sum hle
    _ ≤ ∑ j, f (y j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf0 _
    _ = ∑ z, ∑ j with y j = z, f (y j) := (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ z, (N : ℝ) * f z := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => f z)
        (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN z) (hf0 z)
    _ = N * (Real.exp (-(rate / 2) * D) *
        ∑ z, Real.exp (-(rate / 2) * siteDist x z)) := by
      rw [← Finset.mul_sum, Finset.mul_sum Finset.univ _ (Real.exp (-(rate / 2) * D))]
    _ ≤ _ := by
      gcongr
      exact CompactMargins.site_exp_sum (half_pos hrate) x

/-- A fixed distance after which an exponential tail is below a given positive level. -/
private theorem exists_radius {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (M : ℝ) :
    ∃ D : ℕ, M * Real.exp (-a * D) ≤ ε := by
  obtain ⟨D, hD⟩ := exists_nat_ge (M / (ε * a))
  refine ⟨D, ?_⟩
  have h1 : M ≤ D * (ε * a) := (div_le_iff₀ (mul_pos hε ha)).mp hD
  have h2 : M ≤ ε * Real.exp (a * D) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * D)) hε.le
    nlinarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2

end CompactRunningSpin

open CompactRunningSpin in
/-- No first exit from the running domain, P2:L1686–1706. -/
theorem CompactRunningSpin.proof : CompactRunningSpin.Stmt := by
  intro n _ d hd hsmall k N c₀ _
  have hd' := hd
  obtain ⟨-, -, -, -, -, hτ1, -, hT, hrate, -⟩ := hd'
  obtain ⟨D, hD⟩ := exists_radius (half_pos hrate) (show 0 < d.T / 4 by linarith)
    (N * moveConstant d.rate k * CompactMargins.expMass (d.rate / 2))
  refine ⟨D, fun R _ _ htr U h q y h0 hcert hN i => ?_⟩
  -- every chord of every state is short
  have hchord : ∀ (i : Fin (h + 1)) (e : Bond R), chord (q i) e ≤ 3 * d.τ / 32 := by
    intro i
    induction i using Fin.induction with
    | zero => exact initial_chord hd hsmall h0
    | succ j ih =>
      obtain ⟨r, -, hout, hin, -⟩ := hcert j
      exact step_chord hout hin ih
  have hA : 0 ≤ moveConstant d.rate k := by unfold moveConstant; positivity
  refine ciSup_le fun x => ?_
  set w : Fin h → ℝ := fun j =>
    moveConstant d.rate k * Real.exp (-d.rate * siteDist x (y j)) with hw
  have hw0 (j : Fin h) : 0 ≤ w j := mul_nonneg hA (Real.exp_nonneg _)
  have hinv : ∀ i : Fin (h + 1), weightedEnergy d.rate (q i) x ≤ (4.06 : ℝ) * d.T +
      ∑ j : Fin h, if j.val < i.val ∧ D < siteDist x (y j) then w j else 0 := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have := (weighted_le_Ecut d.rate (q 0) x).trans h0
      simp only [Fin.val_zero, not_lt_zero, false_and, ite_false, Finset.sum_const_zero]
      linarith
    | succ j ih =>
      have hsum : (∑ l : Fin h,
            if l.val < j.succ.val ∧ D < siteDist x (y l) then w l else 0) =
          (∑ l : Fin h, if l.val < j.castSucc.val ∧ D < siteDist x (y l) then w l else 0) +
            if D < siteDist x (y j) then w j else 0 := by
        rw [← Finset.sum_ite_eq_of_mem' Finset.univ j
          (fun l => if D < siteDist x (y l) then w l else 0) (Finset.mem_univ j),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases hl : l = j
        · subst hl
          simp
        · have : l.val ≠ j.val := fun hv => hl (Fin.ext hv)
          have hiff : l.val < j.val + 1 ↔ l.val < j.val := by omega
          simp [hl, hiff]
      have hpos : 0 ≤ ∑ l : Fin h,
          if l.val < j.castSucc.val ∧ D < siteDist x (y l) then w l else 0 :=
        Finset.sum_nonneg fun l _ => by split_ifs <;> simp [hw0]
      obtain ⟨r, hr, hout, -, -, halt⟩ := hcert j
      rw [hsum]
      by_cases hfar : D < siteDist x (y j)
      · have hrise := move_rise hrate.le hr hout
          (fun e => (hchord j.succ e).trans (by linarith)) x
        rw [ite_eq_left hfar]
        change _ ≤ _ + w j at hrise
        linarith
      · rw [ite_eq_right hfar, add_zero]
        rcases halt with ⟨hE, hrise⟩ | hdec
        · have h₁ := hE x (not_lt.mp hfar)
          have h₂ := htr (q j.castSucc) x
          have h₃ := hrise x
          linarith
        · exact (hdec x).trans ih
  have htail : (∑ j : Fin h, if j.val < i.val ∧ D < siteDist x (y j) then w j else 0) ≤
      d.T / 4 := by
    rw [← Finset.sum_filter, hw, ← Finset.mul_sum]
    have hfar := far_sum (D := D) hrate y hN x
      (Finset.univ.filter fun j : Fin h => j.val < i.val ∧ D < siteDist x (y j))
      (fun j hj => (Finset.mem_filter.mp hj).2.2)
    exact (mul_le_mul_of_nonneg_left hfar hA).trans (le_of_eq_of_le (by ring) hD)
  have := hinv i
  linarith

end SigmaModel
