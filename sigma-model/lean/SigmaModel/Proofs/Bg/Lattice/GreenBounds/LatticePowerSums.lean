module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.CenteredLattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

/-!
# Lattice power sums for the energy remainder

The square shells count the terms in the errors and tails in L2604–L2606.
The Euclidean radius is comparable to the radius of the square shells.
-/

public section

namespace SigmaModel.Bg.GreenBounds

private def shellIndex (x : Lattice) : ℕ := max (x 0).natAbs (x 1).natAbs

private theorem shellIndex_le_radius (x : Lattice) : (shellIndex x : ℝ) ≤ latticeRadius x := by
  have hi (i : Fin 2) : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  unfold shellIndex
  rw [Nat.cast_max, hi, hi]
  exact max_le (abs_coord_le_latticeRadius x 0) (abs_coord_le_latticeRadius x 1)

private theorem radius_le_two_shellIndex (x : Lattice) :
    latticeRadius x ≤ 2 * (shellIndex x : ℝ) := by
  have h (i : Fin 2) : |(x i : ℝ)| ≤ (shellIndex x : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    fin_cases i
    · exact_mod_cast le_max_left (x 0).natAbs (x 1).natAbs
    · exact_mod_cast le_max_right (x 0).natAbs (x 1).natAbs
  have hi (i : Fin 2) : (x i : ℝ) ^ 2 ≤ (shellIndex x : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [latticeRadius_sq, Fin.sum_univ_two, mul_pow]
  nlinarith only [hi 0, hi 1, sq_nonneg (shellIndex x : ℝ)]

private def latticeBox (n : ℕ) : Finset Lattice :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem mem_latticeBox (n : ℕ) (x : Lattice) :
    x ∈ latticeBox n ↔ shellIndex x ≤ n := by
  have hi (i : Fin 2) : (-(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ)) ↔ (x i).natAbs ≤ n := by
    rw [← abs_le, Int.abs_eq_natAbs]
    omega
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two, shellIndex, max_le_iff]
  have h₀ := hi 0
  have h₁ := hi 1
  tauto

private theorem latticeBox_card (n : ℕ) : (latticeBox n).card = (2 * n + 1) ^ 2 := by
  unfold latticeBox
  rw [Pi.card_Icc]
  simp only [Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def latticeShell (n : ℕ) : Finset Lattice :=
  (latticeBox n).filter (fun x => shellIndex x = n)

private theorem mem_latticeShell (n : ℕ) (x : Lattice) :
    x ∈ latticeShell n ↔ shellIndex x = n := by
  simp only [latticeShell, Finset.mem_filter, mem_latticeBox]
  omega

private theorem latticeShell_card_le (n : ℕ) : (latticeShell n).card ≤ 8 * (n + 1) := by
  cases n with
  | zero =>
    have h : latticeShell 0 ⊆ latticeBox 0 := Finset.filter_subset _ _
    exact (Finset.card_le_card h).trans (by rw [latticeBox_card]; decide)
  | succ n =>
    have h : latticeShell (n + 1) = latticeBox (n + 1) \ latticeBox n := by
      ext x
      simp only [mem_latticeShell, Finset.mem_sdiff, mem_latticeBox]
      omega
    rw [h, Finset.card_sdiff_of_subset (by
      intro x hx
      exact (mem_latticeBox _ _).mpr ((mem_latticeBox _ _).mp hx |>.trans (Nat.le_succ _))),
      latticeBox_card, latticeBox_card]
    have he : (2 * (n + 1) + 1) ^ 2 = (2 * n + 1) ^ 2 + 8 * (n + 1) := by ring
    omega

private theorem sum_shell_le (f : Lattice → ℝ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hfg : ∀ x, f x ≤ g (shellIndex x)) (n : ℕ) :
    (∑' x : {x : Lattice // shellIndex x = n}, f x.1) ≤ 8 * (n + 1) * g n := by
  classical
  let e : ↑(latticeShell n) ≃ {x : Lattice // shellIndex x = n} :=
    Equiv.subtypeEquivRight (mem_latticeShell n)
  have he : (∑' x : {x : Lattice // shellIndex x = n}, f x.1) =
      ∑ x ∈ latticeShell n, f x := by
    calc
      _ = ∑' x : ↑(latticeShell n), f x.1 := (e.tsum_eq (fun x => f x.1)).symm
      _ = ∑ x ∈ (latticeShell n).attach, f x.1 := tsum_fintype _
      _ = _ := Finset.sum_attach _ _
  rw [he]
  calc
    _ ≤ ∑ x ∈ latticeShell n, g n := Finset.sum_le_sum fun x hx => by
      simpa only [(mem_latticeShell n x).mp hx] using hfg x
    _ = ((latticeShell n).card : ℝ) * g n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast latticeShell_card_le n) (hg n)

private theorem shell_sum_bound (f : Lattice → ℝ) (g : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ n, 0 ≤ g n) (hfg : ∀ x, f x ≤ g (shellIndex x))
    (hs : Summable (fun n => 8 * (n + 1) * g n)) :
    Summable f ∧ (∑' x, f x) ≤ ∑' n, 8 * (n + 1) * g n := by
  classical
  have hfin (n : ℕ) : Summable (fun x : {x : Lattice // shellIndex x = n} => f x.1) := by
    let e : ↑(latticeShell n) ≃ {x : Lattice // shellIndex x = n} :=
      Equiv.subtypeEquivRight (mem_latticeShell n)
    exact e.summable_iff.mp Summable.of_finite
  have hsum : Summable (fun n => ∑' x : {x : Lattice // shellIndex x = n}, f x.1) :=
    hs.of_nonneg_of_le (fun n => tsum_nonneg fun x => hf x.1) (sum_shell_le f g hg hfg)
  have hF : Summable f := (summable_partition hf
    (s := fun n => {x | shellIndex x = n}) fun x => ⟨shellIndex x, rfl, fun _ h => h.symm⟩).mpr
      ⟨hfin, hsum⟩
  refine ⟨hF, ?_⟩
  have hEq : (∑' n : ℕ, ∑' x : {x : Lattice // shellIndex x = n}, f x.1) = ∑' x, f x :=
    (hF.hasSum.tsum_fiberwise shellIndex).tsum_eq
  rw [← hEq]
  exact Summable.tsum_le_tsum (sum_shell_le f g hg hfg) hsum hs

private theorem summable_nat_inverse_shifted {m : ℕ} (hm : 1 < m) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ m) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hm)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem summable_radius_cube :
    Summable (fun x : Lattice => 1 / (1 + latticeRadius x) ^ 3) := by
  let f (x : Lattice) := 1 / (1 + latticeRadius x) ^ 3
  let g (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 3
  have h (x : Lattice) : f x ≤ g (shellIndex x) := by
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [shellIndex_le_radius x]) _)
  have hs : Summable (fun n : ℕ => 8 * ((n : ℝ) + 1) * g n) := by
    refine ((summable_nat_inverse_shifted (m := 2) (by decide)).mul_left 8).congr fun n => ?_
    dsimp [g]
    field_simp
  exact (shell_sum_bound f g (fun x => by
    have := latticeRadius_nonneg x
    dsimp [f]
    positivity) (fun n => by dsimp [g]; positivity) h hs).1

theorem latticeRadius_zero : latticeRadius (0 : Lattice) = 0 := by
  have h : (fun i : Fin 2 => (((0 : Lattice) i : ℤ) : ℝ)) = 0 := by funext i; simp
  rw [latticeRadius, h, WithLp.toLp_zero, norm_zero]

theorem finite_inverse_radius_sum_le (s : ℕ) (S : Finset Lattice)
    (hS : ∀ x ∈ S, latticeRadius x ≤ s) :
    (∑ x ∈ S, 1 / latticeRadius x) ≤ 16 * ((s : ℝ) + 1) := by
  classical
  let f := (↑S : Set Lattice).indicator (fun x => 1 / latticeRadius x)
  let g (n : ℕ) : ℝ := if n ≤ s then 2 / ((n : ℝ) + 1) else 0
  have hf (x : Lattice) : 0 ≤ f x := Set.indicator_nonneg (fun x _ =>
    one_div_nonneg.mpr (latticeRadius_nonneg x)) x
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; split_ifs <;> positivity
  have hfg (x : Lattice) : f x ≤ g (shellIndex x) := by
    by_cases hx : x ∈ S
    · have ht : shellIndex x ≤ s := by exact_mod_cast (shellIndex_le_radius x).trans (hS x hx)
      change (↑S : Set Lattice).indicator _ x ≤ _
      rw [Set.indicator_of_mem hx]
      dsimp [g]
      rw [ite_eq_left ht]
      by_cases hx₀ : x = 0
      · subst x
        rw [latticeRadius_zero, div_zero]
        positivity
      · have hr := latticeRadius_ge_one hx₀
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hr, shellIndex_le_radius x]
    · change (↑S : Set Lattice).indicator _ x ≤ _
      rw [Set.indicator_of_notMem hx]
      exact hg _
  have hg' (n : ℕ) : 8 * ((n : ℝ) + 1) * g n = if n ≤ s then 16 else 0 := by
    unfold g
    split_ifs
    · field_simp
      ring
    · rw [mul_zero]
  have hs' : HasSum (fun n : ℕ => if n ≤ s then (16 : ℝ) else 0) (16 * ((s : ℝ) + 1)) := by
    have ht (n : ℕ) (hn : n ∉ Finset.range (s + 1)) : (if n ≤ s then (16 : ℝ) else 0) = 0 := by
      simp only [Finset.mem_range, not_lt] at hn
      rw [ite_eq_right (by omega)]
    have hh : (∑ n ∈ Finset.range (s + 1), if n ≤ s then (16 : ℝ) else 0) =
        16 * ((s : ℝ) + 1) := by
      have ht (n : ℕ) (hn : n ∈ Finset.range (s + 1)) : n ≤ s := by
        simp only [Finset.mem_range] at hn
        omega
      rw [Finset.sum_congr rfl (fun n hn => ite_eq_left (ht n hn))]
      simp [mul_comm]
    rw [← hh]
    exact hasSum_sum_of_ne_finset_zero ht
  have hs : Summable (fun n : ℕ => 8 * ((n : ℝ) + 1) * g n) := by
    simpa only [hg'] using hs'.summable
  have h := (shell_sum_bound f g hf hg hfg hs).2
  simp_rw [hg'] at h
  rw [hs'.tsum_eq] at h
  have hsum : (∑' x, f x) = ∑ x ∈ S, 1 / latticeRadius x := by
    rw [show f = (↑S : Set Lattice).indicator (fun x => 1 / latticeRadius x) from rfl,
      ← tsum_subtype, tsum_fintype]
    exact Finset.sum_attach S (fun x : Lattice => 1 / latticeRadius x)
  rwa [hsum] at h

private theorem inverse_cube_series_tail (N : ℕ) :
    (∑' j : ℕ, 1 / (((j : ℝ) + (N : ℝ) + 1) ^ 3)) ≤ 2 / ((N : ℝ) + 1) ^ 2 := by
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) + N + 1) ^ 3
  let w (j : ℕ) : ℝ := 1 / ((j : ℝ) + N + 1) ^ 2
  have he (j : ℕ) : f j ≤ 2 * (w j - w (j + 1)) := by
    let a : ℝ := (j : ℝ) + N + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have ha₁ : 1 ≤ a := by
      dsimp [a]
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
    have h : (↑(j + 1) : ℝ) + N + 1 = a + 1 := by push_cast; dsimp [a]; ring
    change 1 / a ^ 3 ≤ 2 * (1 / a ^ 2 - 1 / ((↑(j + 1) : ℝ) + N + 1) ^ 2)
    rw [h]
    field_simp
    have ha₂ : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha₁
    nlinarith only [ha₂]
  apply Real.tsum_le_of_sum_range_le (by intro j; positivity)
  intro n
  refine (Finset.sum_le_sum fun j _ => he j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have h₀ : 0 ≤ w n := by dsimp [w]; positivity
  dsimp only [w] at *
  rw [Nat.cast_zero, zero_add, mul_sub, mul_one_div]
  exact sub_le_self _ (mul_nonneg (by norm_num) h₀)

private theorem inverse_fourth_tail_shell (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then 8 / ((n : ℝ) + 1) ^ 3 else 0) ≤ 16 / ((N : ℝ) + 1) ^ 2 := by
  let e : ℕ ≃ {n : ℕ // N ≤ n} :=
    { toFun := fun j => ⟨j + N, Nat.le_add_left ..⟩
      invFun := fun n => n.1 - N
      left_inv := fun j => Nat.add_sub_cancel j N
      right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.property) }
  let S : Set ℕ := {n | N ≤ n}
  have h (n : ℕ) : (if N ≤ n then 8 / ((n : ℝ) + 1) ^ 3 else 0) =
      S.indicator (fun n => 8 / ((n : ℝ) + 1) ^ 3) n := by
    by_cases hn : N ≤ n <;> simp [S, Set.indicator, hn]
  simp_rw [h]
  rw [← tsum_subtype]
  change (∑' b : {n : ℕ // N ≤ n}, 8 / ((b.1 : ℝ) + 1) ^ 3) ≤ _
  rw [← e.tsum_eq (fun n => 8 / ((n.1 : ℝ) + 1) ^ 3)]
  change (∑' n : ℕ, 8 / (((n + N : ℕ) : ℝ) + 1) ^ 3) ≤ _
  simp only [Nat.cast_add, ← mul_one_div (8 : ℝ), tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (inverse_cube_series_tail N) (by norm_num)).trans_eq ?_
  ring

/-- The inverse fourth-power tail outside a quarter-period disk is of order area inverse. -/
theorem inverse_radius_four_tail (s : ℕ) [NeZero s] :
    (∑' x : {x : Lattice // (s : ℝ) / 4 < latticeRadius x},
      1 / (1 + latticeRadius x.1) ^ 4) ≤ 1024 / (s : ℝ) ^ 2 := by
  let N := s / 8
  let S : Set Lattice := {x | (s : ℝ) / 4 < latticeRadius x}
  let f := S.indicator (fun x => 1 / (1 + latticeRadius x) ^ 4)
  let g (n : ℕ) : ℝ := if N ≤ n then 1 / ((n : ℝ) + 1) ^ 4 else 0
  have hf (x : Lattice) : 0 ≤ f x := Set.indicator_nonneg (fun x _ => by
    have := latticeRadius_nonneg x
    positivity) x
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; split_ifs <;> positivity
  have hN : (N : ℝ) ≤ (s : ℝ) / 8 := by
    have h : 8 * N ≤ s := by dsimp [N]; omega
    have hh : (8 : ℝ) * N ≤ s := by exact_mod_cast h
    linarith only [hh]
  have hN' : (s : ℝ) / 8 ≤ (N : ℝ) + 1 := by
    have h : s ≤ 8 * (N + 1) := by dsimp [N]; omega
    have hh : (s : ℝ) ≤ 8 * ((N : ℝ) + 1) := by exact_mod_cast h
    linarith only [hh]
  have hfg (x : Lattice) : f x ≤ g (shellIndex x) := by
    by_cases hx : x ∈ S
    · dsimp only [f, g]
      rw [Set.indicator_of_mem hx]
      have hx' : (s : ℝ) / 4 < latticeRadius x := hx
      have hn : N ≤ shellIndex x := by
        exact_mod_cast (show (N : ℝ) ≤ (shellIndex x : ℝ) by
          linarith only [hN, hx', radius_le_two_shellIndex x])
      rw [ite_eq_left hn]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [shellIndex_le_radius x]) _)
    · dsimp only [f]
      rw [Set.indicator_of_notMem hx]
      exact hg _
  have hg' (n : ℕ) : 8 * ((n : ℝ) + 1) * g n =
      if N ≤ n then 8 / ((n : ℝ) + 1) ^ 3 else 0 := by
    unfold g
    split_ifs
    · field_simp
    · rw [mul_zero]
  have hs : Summable (fun n : ℕ => 8 * ((n : ℝ) + 1) * g n) := by
    refine ((summable_nat_inverse_shifted (m := 3) (by decide)).mul_left 8).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    rw [hg']
    split_ifs
    · exact le_of_eq (by ring)
    · positivity
  have ht := (shell_sum_bound f g hf hg hfg hs).2
  simp_rw [hg'] at ht
  change (∑' x, S.indicator (fun x => 1 / (1 + latticeRadius x) ^ 4) x) ≤ _ at ht
  rw [← tsum_subtype] at ht
  refine ht.trans ((inverse_fourth_tail_shell N).trans ?_)
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  calc
    _ ≤ 16 / ((s : ℝ) / 8) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hN' _)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; norm_num

end SigmaModel.Bg.GreenBounds
