module

public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.RoutingSums
public import SigmaModel.Statements.Moves.Trace

/-! Uniform exponential path estimates for CompactRemainderTrace, P2:L1555.
The path-weight argument generalizes Replace/Boundary/Routing.lean to every
normed abelian group, with no square restriction. -/

public section

namespace SigmaModel.MovesRemainderTrace

open Compact CompactQuartic Bg Bg.PathGeometry Bg.PathRouting

noncomputable section

variable {R : ℕ} [NeZero R] {E : Type} [NormedAddCommGroup E]

omit [NeZero R] in
private theorem path_sq (f : Site R R → E) (x y : Site R R) :
    ‖f x - f y‖ ^ 2 ≤ (siteDist x y : ℝ) *
      ∑ j, ‖f (pathBond x y j).1 - f (Bond.tip (pathBond x y j))‖ ^ 2 := by
  have h := ((TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 E f).2.2
  rw (occs := .pos [1]) [path_length] at h
  rw [norm_sub_rev]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  unfold pathIncrement Bond.tip
  split
  · rw [norm_sub_rev]
  · rw [norm_neg, norm_sub_rev]

omit [NeZero R] in
private theorem leg_weight {a : ℝ} (ha : 0 < a) (x y : Site R R)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    let e := pathBond x y j
    (siteDist x y : ℝ)^2 * Real.exp (-4*a*siteDist x y) ≤
      (2/a^2) * (Real.exp (-a*siteDist x e.1) * Real.exp (-a*siteDist y e.1)) := by
  let e := pathBond x y j
  let d := siteDist x y
  have hx : siteDist x e.1 ≤ d := by
    apply base_dist_le_of_multiplicity
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, by simp [e]⟩)
  have hy : siteDist y e.1 ≤ 2*d := by
    have ht := dist_triangle y x e.1
    rw [dist_comm y x] at ht
    omega
  have hsum : (siteDist x e.1 : ℝ) + siteDist y e.1 ≤ 3*d := by
    exact_mod_cast (show siteDist x e.1 + siteDist y e.1 ≤ 3*d by omega)
  have hpow : (d : ℝ)^2 ≤ (2/a^2) * Real.exp (a*d) := by
    have hp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * (d : ℝ) by positivity)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < a^2 by positivity)).mpr
    nlinarith only [hp, show 0 ≤ a * (d : ℝ) by positivity]
  dsimp only
  change (d : ℝ)^2 * Real.exp (-4*a*d) ≤ _
  calc
    _ ≤ ((2/a^2) * Real.exp (a*d)) * Real.exp (-4*a*d) := by gcongr
    _ = (2/a^2) * Real.exp (-3*a*d) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsum ha.le]

private theorem pair_bound {a : ℝ} (ha : 0 < a) (f : Site R R → E)
    (x y : Site R R) :
    Real.exp (-4*a*siteDist x y) * ‖f x - f y‖^2 ≤
      (2/a^2) * ∑ e : Bond R, (Real.exp (-a*siteDist x e.1) *
        Real.exp (-a*siteDist y e.1)) * ‖f e.1 - f e.tip‖^2 := by
  let d := siteDist x y
  let g (e : Bond R) := (Real.exp (-a*siteDist x e.1) *
    Real.exp (-a*siteDist y e.1)) * ‖f e.1 - f e.tip‖^2
  have hg (e : Bond R) : 0 ≤ g e := by dsimp [g]; positivity
  by_cases hz : d = 0
  · have hxy := (dist_zero_iff x y).mp hz
    subst y
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hg e)
  · have hp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ ∑ j, (d : ℝ)^2 * Real.exp (-4*a*d) *
          ‖f (pathBond x y j).1 - f (Bond.tip (pathBond x y j))‖^2 := by
        rw [← Finset.mul_sum]
        have hh := mul_le_mul_of_nonneg_left (path_sq f x y) (Real.exp_nonneg (-4*a*d))
        have hh' := mul_le_mul_of_nonneg_right hh hp.le
        dsimp [d] at hh' ⊢
        convert hh' using 1
        ring
      _ ≤ ∑ _j : Fin (coordinatePath (centeredSite (y-x))).length,
          (2/a^2) * ∑ e : Bond R, g e := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ (2/a^2)*g (pathBond x y j) := by
            have hh := mul_le_mul_of_nonneg_right (leg_weight ha x y j)
              (sq_nonneg ‖f (pathBond x y j).1 - f (Bond.tip (pathBond x y j))‖)
            dsimp [g, d] at hh ⊢
            convert hh using 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun e _ => hg e) (Finset.mem_univ _)) (by positivity)
      _ = _ := by
        simp [path_length, nsmul_eq_mul, d, g]
        ring

/-- Exponentially weighted differences on a square torus have a uniform
bound by the sum of squared positive nearest-neighbour differences. -/
theorem exponential_path_sum {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (E : Type) [NormedAddCommGroup E]
      (f : Site R R → E),
      (∑ x, ∑ y, Real.exp (-a * siteDist x y) * ‖f x - f y‖^2) ≤
        M * ∑ e : Bond R, ‖f e.1 - f e.tip‖^2 := by
  let b := a / 4
  have hb : 0 < b := by positivity
  obtain ⟨M, hM, hm⟩ := exp_mass hb
  refine ⟨2/b^2 * M^2, by positivity, ?_⟩
  intro R _ E _ f
  let w (x : Site R R) (e : Bond R) := Real.exp (-b*siteDist x e.1)
  let g (e : Bond R) := ‖f e.1 - f e.tip‖^2
  have hw (x : Site R R) (e : Bond R) : 0 ≤ w x e := Real.exp_nonneg _
  have hmass (e : Bond R) : ∑ x, w x e ≤ M := by
    simpa only [w, dist_comm] using hm R e.1
  calc
    _ ≤ ∑ x, ∑ y, (2/b^2) * ∑ e, (w x e * w y e) * g e := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      have h := pair_bound hb f x y
      have he : -4*b = -a := by dsimp [b]; ring
      simpa only [he, w, g] using h
    _ = (2/b^2) * ∑ e, ((∑ x, w x e)^2 * g e) := by
      simp only [← Finset.mul_sum]
      congr 1
      have hswap (x : Site R R) : (∑ y, ∑ e, w x e * w y e * g e) =
          ∑ e, ∑ y, w x e * w y e * g e := Finset.sum_comm
      simp only [hswap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Finset.sum_nonneg fun x _ => hw x e) (hmass e) 2) (sq_nonneg _)

omit [NeZero R] in
private theorem weighted_chord_sq {n : ℕ} (u v : Sph n) (a b : ℝ) (ha : 0 ≤ a) :
    a^2 * ‖(u : Amb n) - v‖^2 ≤
      2 * ‖a • (u : Amb n) - b • (v : Amb n)‖^2 + 2 * (a-b)^2 := by
  have he : a • ((u : Amb n) - v) =
      (a • (u : Amb n) - b • (v : Amb n)) + (b-a) • (v : Amb n) := by module
  have h := norm_add_le (a • (u : Amb n) - b • (v : Amb n)) ((b-a) • (v : Amb n))
  rw [← he, norm_smul, Real.norm_of_nonneg ha, norm_smul, Real.norm_eq_abs,
    show ‖(v : Amb n)‖ = 1 by simp, mul_one, abs_sub_comm b a] at h
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ a * ‖(u : Amb n) - v‖) h 2
  rw [mul_pow] at hh
  nlinarith only [hh, sq_abs (a-b),
    sq_nonneg (‖a • (u : Amb n) - b • (v : Amb n)‖ - |a-b|)]

omit [NeZero R] in
private theorem weighted_field_sq {n : ℕ} (u v : Sph n) (a b : ℝ) :
    ‖a • (u : Amb n) - b • (v : Amb n)‖^2 =
      a*b*‖(u : Amb n) - v‖^2 + (a-b)^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, show ‖(u : Amb n)‖ = 1 by simp,
    show ‖(v : Amb n)‖ = 1 by simp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The cutoff-weighted path estimate of P2:L1555. -/
theorem cutoff_path_sum {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R n : ℕ) [NeZero R] (η : Site R R → ℝ)
      (q : Config (Site R R) n), (∀ x, 0 ≤ η x) →
      (∑ x, ∑ y, Real.exp (-a * siteDist x y) *
        ((η x - η y)^2 + η x^2 * ‖(q x : Amb n) - q y‖^2)) ≤
          M * (cutoffPower η q + dirichlet η) := by
  obtain ⟨B, hB, hpath⟩ := exponential_path_sum ha
  refine ⟨5*B, by positivity, ?_⟩
  intro R n _ η q hη
  let f (x : Site R R) := η x • (q x : Amb n)
  let w (x y : Site R R) := Real.exp (-a * siteDist x y)
  have h₁ := hpath R ℝ η
  have h₂ := hpath R (Amb n) f
  have hD : (∑ e : Bond R, ‖η e.1 - η e.tip‖^2) = dirichlet η := by
    unfold dirichlet
    apply Finset.sum_congr rfl
    intro e _
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hE : (∑ e : Bond R, ‖f e.1 - f e.tip‖^2) = cutoffPower η q + dirichlet η := by
    unfold cutoffPower dirichlet
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [f]
    rw [weighted_field_sq]
    unfold chord
    ring
  rw [hD] at h₁
  rw [hE] at h₂
  simp only [Real.norm_eq_abs, sq_abs] at h₁
  have hEpos : 0 ≤ cutoffPower η q := Finset.sum_nonneg fun e _ =>
    mul_nonneg (mul_nonneg (hη _) (hη _)) (sq_nonneg _)
  have hDpos : 0 ≤ dirichlet η := Finset.sum_nonneg fun e _ => sq_nonneg _
  calc
    _ ≤ ∑ x, ∑ y, w x y *
        (3*(η x - η y)^2 + 2*‖f x - f y‖^2) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have h := weighted_chord_sq (q x) (q y) (η x) (η y) (hη x)
      dsimp [f]
      linarith
    _ = 3*(∑ x, ∑ y, w x y * (η x - η y)^2) +
        2*(∑ x, ∑ y, w x y * ‖f x - f y‖^2) := by
      simp_rw [mul_add, ← mul_assoc, mul_comm (w _ _) 3, mul_comm (w _ _) 2,
        mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      dsimp [w]
      nlinarith only [h₁, h₂, mul_nonneg hB.le hEpos]

end
end SigmaModel.MovesRemainderTrace
