module

public import SigmaModel.Proofs.Del.CompactProfile.Profile
public import SigmaModel.Proofs.Pred.Poincare.StripSums
public import SigmaModel.Proofs.Stiff.Prediction.Basics

/-!
# Strip discrepancy for DelCompactProfileEnergy, P2:L3983–3989
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact SigmaModel.Pred Del
open scoped Matrix

noncomputable section

/-- For a symmetric zero-row-sum matrix the spin form reads squared chords. -/
theorem spinQuadratic_chords {X : Type*} [Fintype X] {n : ℕ}
    {K : Matrix X X ℝ} (hK : K.transpose = K) (hr : ∀ x, ∑ y, K x y = 0)
    (q : Config X n) :
    spinQuadratic K q = -(∑ x, ∑ y, K x y * ‖(q x : Amb n) - q y‖ ^ 2) / 4 := by
  have ht (x y : X) : K y x = K x y := congrFun (congrFun hK x) y
  have hf (x y : X) : K x y * ‖(q x : Amb n) - q y‖ ^ 2 =
      K x y - 2 * (K x y * inner ℝ (q x : Amb n) (q y : Amb n)) + K x y := by
    rw [norm_sub_sq_real]
    simp
    ring
  have hrow : (∑ x, ∑ y, K x y) = 0 := by simp [hr]
  unfold spinQuadratic
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrow]
  ring

private theorem axis_count {R : ℕ} [NeZero R] (p : ZMod R) (l : ℕ) :
    (Finset.univ.filter fun x : ZMod R => (x - p).valMinAbs.natAbs ≤ l).card ≤ 2*l+1 := by
  have h : (Finset.univ.filter fun x : ZMod R => (x-p).valMinAbs.natAbs ≤ l).card ≤
      (Finset.Icc (-(l : ℤ)) l).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod R => (x - p).valMinAbs)
    · intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      change (x - p).valMinAbs ∈ Finset.Icc (-(l : ℤ)) l
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x _ y _ hxy
      have hh := congrArg (fun z : ℤ => (z : ZMod R)) hxy
      rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at hh
      exact sub_left_injective hh
  exact h.trans (by rw [Int.card_Icc]; omega)

private theorem cut_sum_rectangle {R : ℕ} [NeZero R] (p : Site R R) (l : ℕ)
    {a : ℝ} (ha : 0 < a) (S : Finset (Site R R))
    (hS : ∀ x ∈ S, siteDist x p ≤ l) :
    ∑ x ∈ S, Real.exp (-a * cutDistance x) ≤ 2 * (2 * (1+1/a)) * (2*l+1) := by
  let C (z : ZMod R) := Finset.univ.filter fun x : ZMod R => (x-z).valMinAbs.natAbs ≤ l
  have hsub : S ⊆ (C p.1) ×ˢ (C p.2) := by
    intro x hx
    have hh := hS x hx
    change (x.1-p.1).valMinAbs.natAbs + (x.2-p.2).valMinAbs.natAbs ≤ l at hh
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have haxis (p : ZMod R) : ∑ x ∈ C p, Real.exp (-a * x.valMinAbs.natAbs) ≤ 2*(1+1/a) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Real.exp_nonneg _).trans (Pred.Poincare.axis_exp_sum ha)
  have hc (p : ZMod R) : ((C p).card : ℝ) ≤ 2*l+1 := by exact_mod_cast axis_count p l
  calc
    _ ≤ ∑ x ∈ (C p.1) ×ˢ (C p.2), Real.exp (-a * cutDistance x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
    _ ≤ ∑ x ∈ (C p.1) ×ˢ (C p.2),
        (Real.exp (-a * x.1.valMinAbs.natAbs) + Real.exp (-a * x.2.valMinAbs.natAbs)) := by
      apply Finset.sum_le_sum
      intro x _
      have hcut : cutDistance x = min x.1.valMinAbs.natAbs x.2.valMinAbs.natAbs := by
        simp [cutDistance, siteDist]
      rw [hcut]
      rcases le_total x.1.valMinAbs.natAbs x.2.valMinAbs.natAbs with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_product]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have h₁ := mul_le_mul (haxis p.1) (hc p.2)
        (Nat.cast_nonneg _) (show 0 ≤ 2*(1+1/a) by positivity)
      have h₂ := mul_le_mul (hc p.1) (haxis p.2)
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity : 0 ≤ 2*(l:ℝ)+1)
      linarith

theorem strip_disk_sum {L : ℕ} (hL : 0 < L) {α E : ℝ}
    (hα : 0 < α) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R]
      (p : Site R R) (offset : E2) (_hoff : ‖offset‖ ≤ 1)
      (u : ℝ), 1 ≤ u → ∑ x ∈ changedDisk p offset u, stripWeight L α E x ≤ C * u := by
  let a := α / L
  have ha : 0 < a := by dsimp [a]; positivity
  let C := 40 * (2 * (1 + 1/a) + E * (2 * (1 + 1/α)))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R _ p offset hoff u hu
  let l := ⌈4*u+4⌉₊
  have hl : (l : ℝ) ≤ 4*u+5 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*u+4 by linarith)
    linarith
  have hs (x) (hx : x ∈ changedDisk p offset u) : siteDist x p ≤ l := by
    have hh := faceLift_stepNorm_le (p := p) (x := x) hoff
    rw [faceLift_stepNorm] at hh
    have hx' := mem_changedDisk.mp hx
    exact_mod_cast (show (siteDist x p : ℝ) ≤ l by
      linarith [Nat.le_ceil (4*u+4)])
  simp only [stripWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := cut_sum_rectangle p l ha _ hs
  have h₂ := cut_sum_rectangle p l hα _ hs
  have h_eq (x : Site R R) : -α * (cutDistance x : ℝ) / L = -a * cutDistance x := by
    dsimp [a]; ring
  simp_rw [h_eq]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hE)).trans ?_
  dsimp [C]
  have hle : 2*(2*(l:ℝ)+1) ≤ 40*u := by linarith
  have h₁' := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2*(1+1/a) by positivity)
  have h₂' := mul_le_mul_of_nonneg_right hle (show 0 ≤ E*(2*(1+1/α)) by positivity)
  linarith

private theorem sum_from_support {X : Type*} [Fintype X] (S : Finset X)
    (f : X → X → ℝ) (hn : ∀ x y, 0 ≤ f x y) (hsym : ∀ x y, f y x = f x y)
    (hz : ∀ x ∉ S, ∀ y ∉ S, f x y = 0) :
    ∑ x, ∑ y, f x y ≤ 2 * ∑ x ∈ S, ∑ y, f x y := by
  classical
  have hb (x y : X) :
      f x y ≤ (if x ∈ S then f x y else 0) + (if y ∈ S then f y x else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hsym, hn, hz]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y).trans_eq ?_
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
    Finset.sum_comm (f := fun x y => if y ∈ S then f y x else 0)]
  have hf (x : X) :
      (∑ y, if x ∈ S then f x y else 0) = if x ∈ S then ∑ y, f x y else 0 := by
    split <;> simp_all
  simp_rw [hf, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, two_mul]

theorem strip_chord_error {R L : ℕ} [NeZero R] {α A E rate Z : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hrate : 0 < rate)
    {K Kbar : Matrix (Site R R) (Site R R) ℝ}
    (hK : K.transpose = K) (hbar : Kbar.transpose = Kbar)
    (hstrip : StripBound L α A E rate K Kbar)
    (S : Finset (Site R R)) {n : ℕ} (q : Spins R n) (b : Sph n)
    (hout : ∀ x ∉ S, q x = b)
    (hLip : ∀ x y, ‖(q x : Amb n) - q y‖ ≤ Z * siteDist x y) :
    |(∑ x, ∑ y, K x y * ‖(q x : Amb n) - q y‖ ^ 2) -
      ∑ x, ∑ y, Kbar x y * ‖(q x : Amb n) - q y‖ ^ 2| ≤
    2 * (A / L) * Z ^ 2 * UniformPrediction.momentConst rate *
      ∑ x ∈ S, stripWeight L α E x := by
  let f x y := |K x y - Kbar x y| * ‖(q x : Amb n) - q y‖ ^ 2
  have hsym (x y) : f y x = f x y := by
    unfold f
    have hk : K y x = K x y := congrFun (congrFun hK x) y
    have hb : Kbar y x = Kbar x y := congrFun (congrFun hbar x) y
    rw [norm_sub_rev, hk, hb]
  have hr (x : Site R R) : ∑ y, f x y ≤
      (A / L * Z ^ 2 * UniformPrediction.momentConst rate) * stripWeight L α E x := by
    calc
      _ ≤ ∑ y : Site R R, (A / L * Z ^ 2 * stripWeight L α E x) *
          (Real.exp (-rate * siteDist x y) * (siteDist x y : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro y _
        unfold f
        refine (mul_le_mul (hstrip x y) (pow_le_pow_left₀ (norm_nonneg _) (hLip x y) 2)
          (sq_nonneg _) ((abs_nonneg _).trans (hstrip x y))).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hh := UniformPrediction.site_moment_sum (R := R) hrate
          (b := 0) (by linarith) x
        simp only [zero_mul, Real.exp_zero, mul_one] at hh
        have hw : 0 ≤ stripWeight L α E x := by
          unfold stripWeight
          positivity
        apply le_of_le_of_eq (mul_le_mul_of_nonneg_left hh (by positivity)) (by ring)
  calc
    _ ≤ ∑ x, ∑ y, f x y := by
      simp only [← Finset.sum_sub_distrib, ← sub_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => by simp [f, abs_mul])
    _ ≤ 2 * ∑ x ∈ S, ∑ y, f x y :=
      sum_from_support S f (fun _ _ => by dsimp [f]; positivity) hsym (by
        intro x hx y hy; simp [f, hout x hx, hout y hy])
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hr x)
        (by norm_num)).trans_eq ?_
      rw [← Finset.mul_sum]
      ring

end
end SigmaModel.DelCompactProfileEnergy
