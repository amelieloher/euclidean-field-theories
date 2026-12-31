module

public import SigmaModel.Statements.Ends.Search
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Moves.PairTrace.Geometry
public import SigmaModel.Proofs.Replace.Compare.Geometry

/-!
# CompactMassSeedSquare (P2:L1610–1616, L1651)

Every bond of the square of radius `4l` lies in one of the 81 squares of radius `l` whose
centres are spaced `l` apart. So a square which fails the mass ratio `2 · 81` has a covering
square with more than twice its mass. The mass of a radius-`l` square is bounded by the energy
weight at its centre, so from a positive seed there are boundedly many doublings.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactMassSeedSquare

variable {R n : ℕ} [NeZero R]

/-- The offsets of the covering centres, in units of the radius. -/
private def offsets : Finset (ℤ × ℤ) := Finset.Icc (-4) 4 ×ˢ Finset.Icc (-4) 4

/-- The covering centre with offset `c`. -/
private def centre (y : Site R R) (l : ℕ) (c : ℤ × ℤ) : Site R R :=
  y + (((c.1 * l : ℤ) : ZMod R), ((c.2 * l : ℤ) : ZMod R))

private theorem axis_cover {l : ℕ} (hl : 0 < l) (i di : ℤ)
    (hi : -((4 * l : ℕ) : ℤ) ≤ i) (hi' : i ≤ ((4 * l : ℕ) : ℤ)) (hd : 0 ≤ di) (hd' : di ≤ 1) :
    ∃ c ∈ Finset.Icc (-4 : ℤ) 4,
      (-(l : ℤ) ≤ i - c * l ∧ i - c * l ≤ l) ∧
      (-(l : ℤ) ≤ i - c * l + di ∧ i - c * l + di ≤ l) := by
  have hlz : (0 : ℤ) < l := by exact_mod_cast hl
  have h₁ := Int.emod_add_mul_ediv i l
  have h₂ := Int.emod_nonneg i hlz.ne'
  have h₃ := Int.emod_lt_of_pos i hlz
  have h₄ : (-4 : ℤ) ≤ i / l := by
    rw [Int.le_ediv_iff_mul_le hlz]
    push_cast at hi
    linarith
  have h₅ : i / (l : ℤ) ≤ 4 := by
    apply Int.ediv_le_of_le_mul hlz
    push_cast at hi'
    linarith
  refine ⟨i / l, Finset.mem_Icc.mpr ⟨h₄, h₅⟩, ?_⟩
  have h₆ : i - i / (l : ℤ) * l = i % l := by
    rw [mul_comm]
    omega
  rw [h₆]
  omega

omit [NeZero R] in
private theorem mem_ball_centre {y z : Site R R} {l : ℕ} {c : ℤ × ℤ} {i j : ℤ}
    (hz : z = y + ((i : ZMod R), (j : ZMod R)))
    (hi : -(l : ℤ) ≤ i - c.1 * l ∧ i - c.1 * l ≤ l)
    (hj : -(l : ℤ) ≤ j - c.2 * l ∧ j - c.2 * l ≤ l) :
    z ∈ ball (centre y l c) l := by
  refine PairTrace.mem_ball_offsets.mpr
    ⟨i - c.1 * l, j - c.2 * l, hi.1, hi.2, hj.1, hj.2, ?_⟩
  rw [hz]
  unfold centre
  apply Prod.ext
  · simp only [Prod.fst_add]
    push_cast
    ring
  · simp only [Prod.snd_add]
    push_cast
    ring

omit [NeZero R] in
private theorem bond_cover {y : Site R R} {l : ℕ} (hl : 0 < l) (e : Bond R)
    (he : e.1 ∈ ball y (4 * l)) (he' : e.tip ∈ ball y (4 * l)) :
    ∃ c ∈ offsets, e.1 ∈ ball (centre y l c) l ∧ e.tip ∈ ball (centre y l c) l := by
  obtain ⟨i, j, hi, hi', hj, hj', hx⟩ := PairTrace.mem_ball_offsets.mp he
  obtain ⟨di, dj, hd, hd', hf, hf', ht⟩ : ∃ di dj : ℤ, 0 ≤ di ∧ di ≤ 1 ∧ 0 ≤ dj ∧
      dj ≤ 1 ∧ e.tip = y + (((i + di : ℤ) : ZMod R), ((j + dj : ℤ) : ZMod R)) := by
    rcases e with ⟨x, μ⟩
    change x = _ at hx
    subst x
    fin_cases μ
    · refine ⟨1, 0, by omega, by omega, by omega, by omega, ?_⟩
      apply Prod.ext <;> simp [Bond.tip, step, add_assoc]
    · refine ⟨0, 1, by omega, by omega, by omega, by omega, ?_⟩
      apply Prod.ext <;> simp [Bond.tip, step, add_assoc]
  obtain ⟨a, ha, ha₁, ha₂⟩ := axis_cover hl i di hi hi' hd hd'
  obtain ⟨b, hb, hb₁, hb₂⟩ := axis_cover hl j dj hj hj' hf hf'
  refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, mem_ball_centre hx ha₁ hb₁, ?_⟩
  refine mem_ball_centre ht ?_ ?_
  · dsimp only
    omega
  · dsimp only
    omega

private theorem squarePower_nonneg (q : Config (Site R R) n) (z : Site R R) (l : ℕ) :
    0 ≤ squarePower q z l := by
  unfold squarePower
  apply Finset.sum_nonneg
  intro e _
  split
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- The 81 squares of radius `l` cover the bonds of the square of radius `4l`. -/
private theorem squarePower_four_le (q : Config (Site R R) n) (y : Site R R) {l : ℕ}
    (hl : 0 < l) :
    squarePower q y (4 * l) ≤ ∑ c ∈ offsets, squarePower q (centre y l c) l := by
  unfold squarePower
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  have h0 : 0 ≤ chord q e ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hn : ∀ c ∈ offsets, (0 : ℝ) ≤
      if e.1 ∈ ball (centre y l c) l ∧ e.tip ∈ ball (centre y l c) l then
        chord q e ^ p else 0 := by
    intro c _
    split
    · exact h0
    · exact le_rfl
  split
  · rename_i he
    obtain ⟨c, hc, hcov⟩ := bond_cover hl e he.1 he.2
    refine le_trans ?_ (Finset.single_le_sum hn hc)
    rw [ite_eq_left hcov]
  · exact Finset.sum_nonneg hn

/-- P2:L1612: the weight at the centre bounds the mass of a square. -/
private theorem squarePower_le (q : Config (Site R R) n) {ω : ℝ} (hω : 0 ≤ ω)
    (z : Site R R) {l : ℕ} (hl : ω * l ≤ 1) :
    squarePower q z l ≤ Real.exp 2 * Ecut ω q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (CompactMargins.energy_le_Ecut q ω z)
    (Real.exp_nonneg 2))
  unfold squarePower weightedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h0 : 0 ≤ chord q e ^ p := Real.rpow_nonneg (norm_nonneg _) _
  split
  · rename_i he
    have hd : (bondDistance z e : ℝ) ≤ 2 * l := by
      exact_mod_cast (min_le_left _ _).trans (Replace.Compare.siteDist_of_mem_ball he.1)
    have h1 : 1 ≤ Real.exp 2 * Real.exp (-ω * bondDistance z e) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left hd hω]
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 h0
  · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) h0)

/-- P2:L1616: a failed ratio gives a nearby square with more than twice the mass. -/
private theorem exists_double (q : Config (Site R R) n) (y : Site R R) {l : ℕ} (hl : 0 < l)
    (h : ¬ squarePower q y (4 * l) ≤ 2 * (81 : ℕ) * squarePower q y l) :
    ∃ c ∈ offsets, 2 * squarePower q y l < squarePower q (centre y l c) l := by
  by_contra! hall
  apply h
  refine (squarePower_four_le q y hl).trans ((Finset.sum_le_sum hall).trans_eq ?_)
  have hcard : offsets.card = 81 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring

omit [NeZero R] in
private theorem mem_ball_trans {x y : Site R R} {l r : ℕ} {c : ℤ × ℤ} (hc : c ∈ offsets)
    (hy : y ∈ ball (centre x l c) r) : y ∈ ball x (4 * l + r) := by
  obtain ⟨i, j, hi, hi', hj, hj', he⟩ := PairTrace.mem_ball_offsets.mp hy
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hc
  rw [Finset.mem_Icc] at hc₁ hc₂
  have hl : (0 : ℤ) ≤ l := Int.natCast_nonneg l
  have h₁ := mul_le_mul_of_nonneg_right hc₁.1 hl
  have h₂ := mul_le_mul_of_nonneg_right hc₁.2 hl
  have h₃ := mul_le_mul_of_nonneg_right hc₂.1 hl
  have h₄ := mul_le_mul_of_nonneg_right hc₂.2 hl
  refine PairTrace.mem_ball_offsets.mpr ⟨c.1 * l + i, c.2 * l + j, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, by push_cast; omega, ?_⟩
  rw [he]
  unfold centre
  apply Prod.ext
  · simp only [Prod.fst_add]
    push_cast
    ring
  · simp only [Prod.snd_add]
    push_cast
    ring

/-- The doubling search: `m` doublings reach the upper bound `M`. -/
private theorem search (q : Config (Site R R) n) {l : ℕ} (hl : 0 < l) {a M : ℝ} (ha : 0 < a)
    (hM : ∀ z, squarePower q z l ≤ M) (m : ℕ) :
    ∀ x : Site R R, a ≤ squarePower q x l → M < 2 ^ m * squarePower q x l →
      ∃ y ∈ ball x (4 * l * m), a ≤ squarePower q y l ∧
        squarePower q y (4 * l) ≤ 2 * (81 : ℕ) * squarePower q y l := by
  induction m with
  | zero =>
    intro x _ h
    rw [pow_zero, one_mul] at h
    exact absurd (hM x) (not_le.mpr h)
  | succ m ih =>
    intro x hx h
    by_cases hr : squarePower q x (4 * l) ≤ 2 * (81 : ℕ) * squarePower q x l
    · exact ⟨x, Replace.Compare.mem_ball_of_siteDist (by simp [siteDist]), hx, hr⟩
    · obtain ⟨c, hc, hd⟩ := exists_double q x hl hr
      have hn := squarePower_nonneg q x l
      have h' : M < 2 ^ m * squarePower q (centre x l c) l := by
        refine h.trans_le ?_
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hd.le (by positivity)
      obtain ⟨y, hy, hay, hratio⟩ := ih (centre x l c) (by linarith) h'
      refine ⟨y, ?_, hay, hratio⟩
      have e : 4 * l * (m + 1) = 4 * l + 4 * l * m := by ring
      rw [e]
      exact mem_ball_trans hc hy

end SigmaModel.CompactMassSeedSquare

namespace SigmaModel

open CompactMassSeedSquare

theorem CompactMassSeedSquare.proof : CompactMassSeedSquare.Stmt := by
  refine ⟨81, by norm_num, ?_⟩
  intro ω T a hω hω2 _ ha l
  have hl : 2 ≤ l := by
    apply Nat.le_floor
    rw [le_div_iff₀ hω]
    push_cast
    linarith
  have hωl : ω * l ≤ 1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ 1 / ω by positivity)
    rw [le_div_iff₀ hω, mul_comm] at h
    exact h
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp 2 * (6 * T) / a)
  refine ⟨4 * l * (m + 1), Nat.mul_pos (by omega) (by omega), ?_⟩
  intro R _ _ q hq x hx
  have hM (z : Site R R) : squarePower q z l ≤ Real.exp 2 * (6 * T) :=
    (squarePower_le q hω.le z hωl).trans
      (mul_le_mul_of_nonneg_left hq (Real.exp_nonneg _))
  refine search q (by omega) ha hM (m + 1) x hx ?_
  have h2 : (m : ℝ) < 2 ^ (m + 1) := by
    exact_mod_cast (Nat.lt_succ_self m).trans (m + 1).lt_two_pow_self
  calc Real.exp 2 * (6 * T) < m * a := (div_lt_iff₀ ha).mp hm
    _ ≤ 2 ^ (m + 1) * squarePower q x l :=
      mul_le_mul h2.le hx ha.le (by positivity)

end SigmaModel
