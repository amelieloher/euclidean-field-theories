module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Del.LocalIncrement.Window

/-!
# Quadratic forms with exponentially decaying kernels, for `DelLocalIncrement` (P2:L4476–4480)

Sums of squared differences weighted by an exponential kernel are bounded by the bond energy
near the first point, and the increment of `spinQuadratic` under a local change is bounded by
Cauchy–Schwarz against the bond energy of the change.
-/

public section

namespace SigmaModel.DelLocalIncrement

open Compact DriftHighPrediction Bg Bg.PathGeometry

/-- A squared difference of a field is bounded by the bond energy near its first point. -/
theorem norm_sub_sq_le_bonds {R n : ℕ} [NeZero R] (f : Site R R → Amb n) (x y : Site R R) :
    ‖f y - f x‖^2 ≤ (siteDist x y : ℝ)^2 *
      ∑ e : Bond R, if siteDist x e.1 ≤ siteDist x y then ‖f e.tip - f e.1‖^2 else 0 := by
  set l := (coordinatePath (centeredSite (y - x))).length with hl
  have hld : l = siteDist x y := path_length x y
  set D := ∑ e : Bond R,
    if siteDist x e.1 ≤ siteDist x y then ‖f e.tip - f e.1‖^2 else 0 with hD
  have hn := (((TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 (Amb n) f).2.2)
  change ‖f y - f x‖^2 ≤ (l : ℝ) * ∑ j : Fin l, ‖pathIncrement f x y j‖^2 at hn
  have hterm (j : Fin l) : ‖pathIncrement f x y j‖^2 ≤ D := by
    let e : Bond R := pathBond x y j
    have h := bond_vertices x y j
    dsimp only at h
    change (if ((coordinatePath (centeredSite (y - x))).get j).2 then
      e.1 = pathVertex x y j ∧ e.1 + step R R e.2 = pathVertex x y (j + 1)
      else e.1 = pathVertex x y (j + 1) ∧ e.1 + step R R e.2 = pathVertex x y j) at h
    have hb : siteDist x e.1 ≤ siteDist x y := by
      split at h
      · rw [h.1, dist_vertex x y (show (j : ℕ) ≤ l by omega)]
        omega
      · rw [h.1, dist_vertex x y (show (j : ℕ) + 1 ≤ l by omega)]
        omega
    have he : ‖pathIncrement f x y j‖ = ‖f e.tip - f e.1‖ := by
      unfold pathIncrement
      dsimp only
      split
      · rfl
      · simp only [e, Bond.tip, norm_neg]
    rw [he, hD]
    have ht := Finset.single_le_sum
      (f := fun e : Bond R =>
        if siteDist x e.1 ≤ siteDist x y then ‖f e.tip - f e.1‖^2 else 0)
      (fun e _ => by split <;> positivity) (Finset.mem_univ e)
    simpa only [ite_eq_left hb] using ht
  refine hn.trans ?_
  rw [← hld, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_)
    (Nat.cast_nonneg _)
  simp

private theorem weight_le {κ d a : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d) (had : a ≤ d) :
    Real.exp (-(2*κ)*d) * d^2 ≤
      8/κ^2 * Real.exp (-(κ/2)*d) * Real.exp (-κ*a) := by
  have h2 : d^2 ≤ 8/κ^2 * Real.exp (κ/2*d) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ/2*d by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hκ.le hd]
  calc
    _ = Real.exp (-κ*d) * (Real.exp (-κ*d) * d^2) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-κ*a) * (Real.exp (-κ*d) * (8/κ^2 * Real.exp (κ/2*d))) := by
      refine mul_le_mul (Real.exp_le_exp.mpr ?_)
        (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
      exact mul_le_mul_of_nonpos_left had (by linarith)
    _ = _ := by
      have he : Real.exp (-κ*d) * Real.exp (κ/2*d) = Real.exp (-(κ/2)*d) := by
        rw [← Real.exp_add]; ring_nf
      rw [← he]; ring

/-- The near part of a weighted sum of squared differences reads only the bonds near `S`. -/
theorem sum_near_le {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ (R n : ℕ) [NeZero R] (f : Site R R → Amb n) (S : Finset (Site R R))
      (E : Finset (Bond R)) (M : ℕ),
      (∀ x ∈ S, ∀ e : Bond R, siteDist x e.1 ≤ M → e ∈ E) →
      ∑ x ∈ S, ∑ y ∈ Finset.univ.filter (fun y => siteDist x y ≤ M),
          Real.exp (-(2*κ)*siteDist x y) * ‖f x - f y‖^2 ≤
        C * ∑ e ∈ E, ‖f e.tip - f e.1‖^2 := by
  have hZ : 0 ≤ latticeExpSum (κ/2) := tsum_nonneg fun _ => Real.exp_nonneg _
  have hZ' : 0 ≤ latticeExpSum κ := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨8/κ^2 * latticeExpSum (κ/2) * latticeExpSum κ + 1, by positivity, ?_⟩
  intro R n _ f S E M hE
  set c : Bond R → ℝ := fun e => ‖f e.tip - f e.1‖^2 with hc
  have hc0 (e : Bond R) : 0 ≤ c e := sq_nonneg _
  have hterm (x : Site R R) (hx : x ∈ S) (y : Site R R) (hy : siteDist x y ≤ M) :
      Real.exp (-(2*κ)*siteDist x y) * ‖f x - f y‖^2 ≤
        ∑ e ∈ E, 8/κ^2 * Real.exp (-(κ/2)*siteDist x y) *
          Real.exp (-κ*siteDist e.1 x) * c e := by
    rw [norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left (norm_sub_sq_le_bonds f x y)
      (Real.exp_nonneg _)).trans ?_
    rw [← mul_assoc, ← Finset.sum_filter, Finset.mul_sum]
    refine (Finset.sum_le_sum fun e he => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.filter
        (fun e : Bond R => siteDist x e.1 ≤ siteDist x y)) (t := E) ?_
        fun e _ _ => by have := hc0 e; positivity)
    · refine mul_le_mul_of_nonneg_right ?_ (hc0 e)
      have h := (Finset.mem_filter.mp he).2
      rw [siteDist_symm e.1 x]
      exact weight_le hκ (Nat.cast_nonneg _) (by exact_mod_cast h)
    · intro e he
      exact hE x hx e ((Finset.mem_filter.mp he).2.trans hy)
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    hterm x hx y (Finset.mem_filter.mp hy).2).trans ?_
  have hrow (x : Site R R) : ∑ y ∈ Finset.univ.filter (fun y => siteDist x y ≤ M),
      ∑ e ∈ E, 8/κ^2 * Real.exp (-(κ/2)*siteDist x y) * Real.exp (-κ*siteDist e.1 x) * c e ≤
      ∑ e ∈ E, 8/κ^2 * latticeExpSum (κ/2) * Real.exp (-κ*siteDist e.1 x) * c e := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_nonneg _)) (hc0 e)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Real.exp_nonneg _).trans
      (CompactMinimumTools.site_exp_mass (by positivity) R x)
  refine (Finset.sum_le_sum fun x _ => hrow x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (hc0 e)
  have h : ∑ x ∈ S, Real.exp (-κ*siteDist e.1 x) ≤ latticeExpSum κ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Real.exp_nonneg _).trans (CompactMinimumTools.site_exp_mass hκ R e.1)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

/-- The full weighted sum of squared differences is bounded by the bond energy. -/
theorem sum_all_le {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ (R n : ℕ) [NeZero R] (f : Site R R → Amb n),
      ∑ x, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖f x - f y‖^2 ≤
        C * ∑ e : Bond R, ‖f e.tip - f e.1‖^2 := by
  obtain ⟨C, hC, h⟩ := sum_near_le hκ
  refine ⟨C, hC, fun R n _ f => ?_⟩
  set M := (Finset.univ : Finset (Site R R × Site R R)).sup fun p => siteDist p.1 p.2
  have hM (x y : Site R R) : siteDist x y ≤ M :=
    Finset.le_sup (f := fun p : Site R R × Site R R => siteDist p.1 p.2) (Finset.mem_univ (x, y))
  have hh := h R n f Finset.univ Finset.univ M fun _ _ _ _ => Finset.mem_univ _
  simpa only [Finset.filter_true_of_mem fun y _ => hM _ y] using hh

/-- For unit vectors the far part is exponentially small in the range `M`. -/
theorem sum_from_le {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ (R n : ℕ) [NeZero R] (q : Config (Site R R) n) (S : Finset (Site R R))
      (E : Finset (Bond R)) (M : ℕ),
      (∀ x ∈ S, ∀ e : Bond R, siteDist x e.1 ≤ M → e ∈ E) →
      ∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 ≤
        C * (∑ e ∈ E, chord q e ^ 2 + S.card * Real.exp (-κ*M)) := by
  obtain ⟨C, hC, h⟩ := sum_near_le hκ
  have hZ : 0 ≤ latticeExpSum κ := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨C + 4*latticeExpSum κ, by positivity, fun R n _ q S E M hE => ?_⟩
  have hn := h R n (fun x => (q x : Amb n)) S E M hE
  have he : ∑ e ∈ E, ‖(q e.tip : Amb n) - q e.1‖^2 = ∑ e ∈ E, chord q e ^ 2 :=
    Finset.sum_congr rfl fun e _ => by rw [chord, norm_sub_rev]
  rw [he] at hn
  have hfar (x : Site R R) :
      ∑ y ∈ Finset.univ.filter (fun y => ¬siteDist x y ≤ M),
        Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 ≤
      4*latticeExpSum κ * Real.exp (-κ*M) := by
    have hy (y : Site R R) (hy : y ∈ Finset.univ.filter (fun y => ¬siteDist x y ≤ M)) :
        Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 ≤
          4 * Real.exp (-κ*M) * Real.exp (-κ*siteDist x y) := by
      have hd : (M : ℝ) ≤ siteDist x y := by
        exact_mod_cast (not_le.mp (Finset.mem_filter.mp hy).2).le
      have h2 : ‖(q x : Amb n) - q y‖^2 ≤ 4 := by
        have h := norm_sub_le (q x : Amb n) (q y)
        rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h
        nlinarith [norm_nonneg ((q x : Amb n) - q y)]
      refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
      rw [mul_comm, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hd hκ.le]
    refine (Finset.sum_le_sum hy).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ y ∈ Finset.univ.filter (fun y => ¬siteDist x y ≤ M),
        Real.exp (-κ*siteDist x y) ≤ latticeExpSum κ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Real.exp_nonneg _).trans (CompactMinimumTools.site_exp_mass hκ R x)
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hsplit (x : Site R R) :
      ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 =
      (∑ y ∈ Finset.univ.filter (fun y => siteDist x y ≤ M),
        Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2) +
      ∑ y ∈ Finset.univ.filter (fun y => ¬siteDist x y ≤ M),
        Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hf := Finset.sum_le_sum fun x (_ : x ∈ S) => hfar x
  rw [Finset.sum_const, nsmul_eq_mul] at hf
  refine (add_le_add hn hf).trans ?_
  have h1 : 0 ≤ ∑ e ∈ E, chord q e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ (S.card : ℝ) * Real.exp (-κ*M) := by positivity
  nlinarith [mul_nonneg hZ h1, mul_nonneg hC.le h2]

private theorem spinQuadratic_eq_chords {X : Type*} [Fintype X] {n : ℕ}
    {K : Matrix X X ℝ} (hK : K.transpose = K) (hr : ∀ x, ∑ y, K x y = 0)
    (q : Config X n) :
    spinQuadratic K q = -(∑ x, ∑ y, K x y * ‖(q x : Amb n) - q y‖^2) / 4 := by
  have ht (x y : X) : K y x = K x y := congrFun (congrFun hK x) y
  have hf (x y : X) : K x y * ‖(q x : Amb n) - q y‖^2 =
      K x y - 2 * (K x y * inner ℝ (q x : Amb n) (q y : Amb n)) + K x y := by
    rw [norm_sub_sq_real]
    simp
    ring
  have hrow : (∑ x, ∑ y, K x y) = 0 := by simp [hr]
  unfold spinQuadratic
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrow]
  ring

private theorem sum_sq_le {P : Type*} [Fintype P] (w u z : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p, w p * u p * z p)^2 ≤ (∑ p, w p * u p^2) * ∑ p, w p * z p^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p => Real.sqrt (w p) * u p) (fun p => Real.sqrt (w p) * z p)
  have h1 (p : P) : Real.sqrt (w p) * u p * (Real.sqrt (w p) * z p) = w p * u p * z p := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw p), mul_assoc]
  simp only [h1, mul_pow, Real.sq_sqrt (hw _)] at h
  exact h

/-- The increment of the quadratic form of a kernel under a change on `S`. -/
theorem spinQuadratic_increment_sq {R n : ℕ} [NeZero R] {K : Matrix (Site R R) (Site R R) ℝ}
    {B κ : ℝ} (hsym : K.transpose = K) (hrow : ∀ x, ∑ y, K x y = 0)
    (hK : ∀ x y, |K x y| ≤ B * Real.exp (-(2*κ)*siteDist x y))
    (q q' : Config (Site R R) n) (S : Finset (Site R R)) (hS : ∀ x ∉ S, q x = q' x) :
    (spinQuadratic K q' - spinQuadratic K q)^2 ≤ B^2/4 *
      (∑ x, ∑ y, Real.exp (-(2*κ)*siteDist x y) *
        ‖((q' x : Amb n) - q x) - ((q' y : Amb n) - q y)‖^2) *
      ((∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2) +
        ∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q' x : Amb n) - q' y‖^2) := by
  have hB : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hK 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set w : Site R R × Site R R → ℝ := fun p => Real.exp (-(2*κ)*siteDist p.1 p.2) with hw
  set a : Site R R × Site R R → ℝ := fun p => ‖(q p.1 : Amb n) - q p.2‖ with ha
  set a' : Site R R × Site R R → ℝ := fun p => ‖(q' p.1 : Amb n) - q' p.2‖ with ha'
  set u : Site R R × Site R R → ℝ :=
    fun p => ‖((q' p.1 : Amb n) - q p.1) - ((q' p.2 : Amb n) - q p.2)‖ with hu
  set z : Site R R × Site R R → ℝ :=
    fun p => if p.1 ∈ S ∨ p.2 ∈ S then a p + a' p else 0 with hz
  have hw0 (p) : 0 ≤ w p := Real.exp_nonneg _
  have hΔ : spinQuadratic K q' - spinQuadratic K q =
      -(∑ p : Site R R × Site R R, K p.1 p.2 * (a' p^2 - a p^2)) / 4 := by
    rw [spinQuadratic_eq_chords hsym hrow, spinQuadratic_eq_chords hsym hrow]
    simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, ha, ha']
    ring
  have hterm (p : Site R R × Site R R) :
      |K p.1 p.2 * (a' p^2 - a p^2)| ≤ B * (w p * u p * z p) := by
    by_cases h : p.1 ∈ S ∨ p.2 ∈ S
    · have hzp : z p = a p + a' p := ite_eq_left h
      have h1 : |a' p - a p| ≤ u p := by
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        simp only [hu]
        congr 1
        abel
      have h2 : |a' p^2 - a p^2| ≤ u p * z p := by
        have h0 : 0 ≤ a p + a' p := add_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [sq_sub_sq, abs_mul, add_comm, abs_of_nonneg h0, hzp, mul_comm (u p)]
        exact mul_le_mul_of_nonneg_left h1 h0
      rw [abs_mul]
      refine (mul_le_mul (hK _ _) h2 (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [hw]; ring
    · obtain ⟨h1, h2⟩ := not_or.mp h
      have he : a' p = a p := by simp only [ha, ha', hS _ h1, hS _ h2]
      have hzp : z p = 0 := ite_eq_right h
      rw [he, sub_self, mul_zero, abs_zero, hzp, mul_zero, mul_zero]
  have habs : |spinQuadratic K q' - spinQuadratic K q| ≤ B/4 * ∑ p, w p * u p * z p := by
    rw [hΔ, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h := (Finset.abs_sum_le_sum_abs (fun p : Site R R × Site R R =>
      K p.1 p.2 * (a' p^2 - a p^2)) Finset.univ).trans (Finset.sum_le_sum fun p _ => hterm p)
    rw [← Finset.mul_sum] at h
    linarith
  set Q : Site R R × Site R R → ℝ := fun p => w p * (a p^2 + a' p^2) with hQ
  have hQ0 (p) : 0 ≤ Q p := mul_nonneg (hw0 p) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hQs (x y : Site R R) : Q (y, x) = Q (x, y) := by
    simp only [hQ, hw, ha, ha', siteDist_symm y x, norm_sub_rev (q y : Amb n),
      norm_sub_rev (q' y : Amb n)]
  have hz2 (p : Site R R × Site R R) : w p * z p^2 ≤
      2 * (if p.1 ∈ S then Q p else 0) + 2 * (if p.2 ∈ S then Q p else 0) := by
    have h0 : w p * (a p + a' p)^2 ≤ 2 * Q p := by
      have h : (a p + a' p)^2 ≤ 2 * (a p^2 + a' p^2) := by
        nlinarith [sq_nonneg (a p - a' p)]
      exact (mul_le_mul_of_nonneg_left h (hw0 p)).trans_eq (by simp only [hQ]; ring)
    have hQp := hQ0 p
    by_cases h : p.1 ∈ S ∨ p.2 ∈ S
    · have hzp : z p = a p + a' p := ite_eq_left h
      rw [hzp]
      rcases h with h | h
      · rw [ite_eq_left h]; split_ifs <;> linarith
      · rw [ite_eq_left h]; split_ifs <;> linarith
    · have hzp : z p = 0 := ite_eq_right h
      rw [hzp]
      split_ifs <;> simp <;> linarith
  have hsum : ∑ p, w p * z p^2 ≤ 4 * ∑ x ∈ S, ∑ y, Q (x, y) := by
    refine (Finset.sum_le_sum fun p _ => hz2 p).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ p : Site R R × Site R R, (if p.1 ∈ S then Q p else 0) =
        ∑ x ∈ S, ∑ y, Q (x, y) := by
      rw [Fintype.sum_prod_type]
      have h (x : Site R R) : (∑ y, if x ∈ S then Q (x, y) else 0) =
          if x ∈ S then ∑ y, Q (x, y) else 0 := by split_ifs <;> simp
      simp only [h, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ p : Site R R × Site R R, (if p.2 ∈ S then Q p else 0) =
        ∑ x ∈ S, ∑ y, Q (x, y) := by
      rw [← h1]
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
      simp only [Equiv.prodComm_apply, Prod.swap, hQs]
    rw [h1, h2]
    ring
  have hG : ∑ p, w p * u p^2 = ∑ x, ∑ y, Real.exp (-(2*κ)*siteDist x y) *
      ‖((q' x : Amb n) - q x) - ((q' y : Amb n) - q y)‖^2 := by
    rw [Fintype.sum_prod_type]
  have hQsum : ∑ x ∈ S, ∑ y, Q (x, y) =
      (∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2) +
        ∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q' x : Amb n) - q' y‖^2 := by
    simp only [hQ, hw, ha, ha', mul_add, Finset.sum_add_distrib]
  have hcs := sum_sq_le w u z hw0
  have hU : 0 ≤ ∑ p, w p * u p^2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg _)
  rw [← hG, ← hQsum]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at h1
  refine h1.trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsum hU))
    (sq_nonneg _)).trans_eq ?_
  ring

end SigmaModel.DelLocalIncrement
