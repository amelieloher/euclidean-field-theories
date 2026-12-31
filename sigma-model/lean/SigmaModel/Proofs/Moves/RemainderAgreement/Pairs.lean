module

public import SigmaModel.Proofs.Moves.RemainderAgreement.Match
public import SigmaModel.Proofs.Moves.RemainderAgreement.Quadratic
public import SigmaModel.Proofs.Moves.RemainderAgreement.Sums
public import SigmaModel.Proofs.Compact.Quartic.Normalized

/-! The pair increments and exponential tail in P2:L1186. -/

public section

namespace SigmaModel.CompactRemainder

open Compact CompactQuartic

noncomputable section

private theorem symCoeff_decay {R : ℕ} {K : Matrix (Site R R) (Site R R) ℝ}
    {C a : ℝ} (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * a * siteDist x y))
    (x y : Site R R) :
    |symCoeff K x y| ≤ C * Real.exp (-2 * a * siteDist x y) := by
  have h₁ := hK x y
  have h₂ := hK y x
  rw [Bg.PathGeometry.dist_comm y x] at h₂
  unfold symCoeff
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (K x y) (K y x)]

/-- Difference of the two scalar products of a pair. -/
def pairChange {X : Type*} {n : ℕ} (q₀ q₁ : Config X n) (x y : X) : ℝ :=
  inner ℝ (q₁ x : Amb n) (q₁ y : Amb n) - inner ℝ (q₀ x : Amb n) (q₀ y : Amb n)

private theorem pairChange_comm {X : Type*} {n : ℕ} (q₀ q₁ : Config X n) (x y : X) :
    pairChange q₀ q₁ x y = pairChange q₀ q₁ y x := by
  unfold pairChange
  rw [real_inner_comm (q₁ x : Amb n), real_inner_comm (q₀ x : Amb n)]

private theorem pairChange_self {X : Type*} {n : ℕ} (q₀ q₁ : Config X n) (x : X) :
    pairChange q₀ q₁ x x = 0 := by
  simp [pairChange]

private theorem pairChange_abs {X : Type*} {n : ℕ} (q₀ q₁ : Config X n) (x y : X) :
    |pairChange q₀ q₁ x y| ≤ 2 := by
  have h₀ := abs_real_inner_le_norm (q₀ x : Amb n) (q₀ y : Amb n)
  have h₁ := abs_real_inner_le_norm (q₁ x : Amb n) (q₁ y : Amb n)
  rw [spin_norm, spin_norm, one_mul] at h₀ h₁
  unfold pairChange
  have ht := abs_sub_le (inner ℝ (q₁ x : Amb n) (q₁ y : Amb n)) 0
    (inner ℝ (q₀ x : Amb n) (q₀ y : Amb n))
  simp only [sub_zero, zero_sub, abs_neg] at ht
  linarith

private theorem inner_spin {n : ℕ} (p q : Sph n) :
    inner ℝ (p : Amb n) (q : Amb n) = 1 - ‖(p : Amb n) - q‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, spin_norm, spin_norm]
  ring

private theorem pairChange_chart {R n : ℕ} {τ : ℝ}
    {q₀ q₁ : Config (Site R R) n} (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ)
    (x y : Site R R) :
    |pairChange q₀ q₁ x y| ≤ (siteDist x y : ℝ) ^ 2 * τ ^ 2 := by
  have H₀ := chord_distance q₀ (fun e => (h₀ e).le) x y
  have H₁ := chord_distance q₁ (fun e => (h₁ e).le) x y
  rw [norm_sub_rev] at H₀ H₁
  have h₀' := pow_le_pow_left₀ (norm_nonneg _) H₀ 2
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) H₁ 2
  unfold pairChange
  rw [inner_spin, inner_spin]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ‖(q₀ x : Amb n) - q₀ y‖,
    sq_nonneg ‖(q₁ x : Amb n) - q₁ y‖]

/-- Pairwise difference after reindexing the second energy by a global match. -/
def pairError {X : Type*} {n : ℕ} (K : Matrix X X ℝ) (E : X ≃ X)
    (q₀ q₁ v₀ v₁ : Config X n) (x y : X) : ℝ :=
  symCoeff K x y * pairChange q₀ q₁ x y -
    symCoeff K (E x) (E y) * pairChange v₀ v₁ (E x) (E y)

theorem pairError_comm {X : Type*} {n : ℕ} (K : Matrix X X ℝ) (E : X ≃ X)
    (q₀ q₁ v₀ v₁ : Config X n) (x y : X) :
    pairError K E q₀ q₁ v₀ v₁ x y = pairError K E q₀ q₁ v₀ v₁ y x := by
  unfold pairError
  rw [symCoeff_comm K x y, symCoeff_comm K (E x) (E y),
    pairChange_comm q₀ q₁ x y, pairChange_comm v₀ v₁ (E x) (E y)]

private theorem pairError_near {R n : ℕ} {K : Matrix (Site R R) (Site R R) ℝ}
    {E : Site R R ≃ Site R R} {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    {τ a B C p : ℝ} {s : ℕ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * a * siteDist x y))
    (hE : ∀ x y, siteDist (E x) (E y) = siteDist x y)
    (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ)
    (x y : Site R R)
    (hq₀x : q₀ x = v₀ (E x)) (hq₀y : q₀ y = v₀ (E y))
    (hq₁x : q₁ x = v₁ (E x)) (hq₁y : q₁ y = v₁ (E y))
    (hc : |symCoeff K x y - symCoeff K (E x) (E y)| * τ ^ 2 ≤
      B * Real.exp (-2 * p * s)) :
    |pairError K E q₀ q₁ v₀ v₁ x y| ≤
      (B + 2 * C) * Real.exp (-p * s) * ((siteDist x y : ℝ) ^ 2 *
        Real.exp (-a * siteDist x y)) := by
  have hcoeff : |symCoeff K x y - symCoeff K (E x) (E y)| ≤
      2 * C * Real.exp (-2 * a * siteDist x y) := by
    have h := symCoeff_decay hK (E x) (E y)
    rw [hE] at h
    have h' := abs_sub_le (symCoeff K x y) 0 (symCoeff K (E x) (E y))
    simp only [sub_zero, zero_sub, abs_neg] at h'
    linarith [h', h, symCoeff_decay hK x y]
  have hc' : |symCoeff K x y - symCoeff K (E x) (E y)| * τ ^ 2 ≤
      2 * C * Real.exp (-2 * (a * siteDist x y)) := by
    rw [show -2 * a * (siteDist x y : ℝ) =
      -2 * (a * siteDist x y) by ring] at hcoeff
    exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)).trans hcoeff
  have hb := exponential_interpolation hB (show 0 ≤ 2 * C by positivity)
    (show |symCoeff K x y - symCoeff K (E x) (E y)| * τ ^ 2 ≤
      B * Real.exp (-2 * (p * s)) by
        rw [show -2 * (p * (s : ℝ)) = -2 * p * s by ring]
        exact hc) hc'
  have he : pairChange v₀ v₁ (E x) (E y) = pairChange q₀ q₁ x y := by
    simp only [pairChange, ← hq₀x, ← hq₀y, ← hq₁x, ← hq₁y]
  unfold pairError
  rw [he, ← sub_mul, abs_mul]
  calc
    _ ≤ |symCoeff K x y - symCoeff K (E x) (E y)| *
        ((siteDist x y : ℝ) ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left (pairChange_chart h₀ h₁ x y) (abs_nonneg _)
    _ = (|symCoeff K x y - symCoeff K (E x) (E y)| * τ ^ 2) *
        (siteDist x y : ℝ) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring_nf)

private theorem pairError_far {R n : ℕ} {K : Matrix (Site R R) (Site R R) ℝ}
    {E : Site R R ≃ Site R R} {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    {a C η : ℝ} {s : ℕ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hηa : η ≤ a)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * a * siteDist x y))
    (hE : ∀ x y, siteDist (E x) (E y) = siteDist x y)
    (x y : Site R R) (hd : s ≤ siteDist x y) :
    |pairError K E q₀ q₁ v₀ v₁ x y| ≤
      4 * C * Real.exp (-η * s) * Real.exp (-a * siteDist x y) := by
  have h (q₀ q₁ : Config (Site R R) n) (x y : Site R R) :
      |symCoeff K x y * pairChange q₀ q₁ x y| ≤
        (C * Real.exp (-2 * a * siteDist x y)) * 2 := by
    rw [abs_mul]
    exact mul_le_mul (symCoeff_decay hK x y) (pairChange_abs q₀ q₁ x y)
      (abs_nonneg _) (by positivity)
  have h' := h v₀ v₁ (E x) (E y)
  rw [hE] at h'
  have ht := abs_sub_le (symCoeff K x y * pairChange q₀ q₁ x y) 0
    (symCoeff K (E x) (E y) * pairChange v₀ v₁ (E x) (E y))
  simp only [sub_zero, zero_sub, abs_neg] at ht
  unfold pairError
  calc
    _ ≤ 4 * C * Real.exp (-2 * a * siteDist x y) := by
      linarith [ht, h q₀ q₁ x y, h']
    _ ≤ _ := by
      rw [show 4 * C * Real.exp (-η * s) * Real.exp (-a * siteDist x y) =
        4 * C * Real.exp (-η * s + -a * siteDist x y) by rw [Real.exp_add]; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hd' : (s : ℝ) ≤ siteDist x y := by exact_mod_cast hd
      have hηd := mul_le_mul_of_nonneg_left hd' hη
      have had := mul_le_mul_of_nonneg_right hηa (Nat.cast_nonneg (siteDist x y))
      linarith

private theorem match_spin_eq {R n : ℕ} [NeZero R] {A A' : Finset (Site R R)}
    {s : ℕ} (m : Match A A' s) (hm : m.sameGrid = true)
    {q v : Config (Site R R) n} (h : m.agree q v) (z : Site R R)
    (hz : z ∈ neighbourhood A s) : q z = v (matchEquiv m z) := by
  rw [matchEquiv_eq m hm ⟨z, hz⟩]
  exact h ⟨z, hz⟩

/-- Every row based at a changed site has an exponentially small comparison
error, with a summable profile in the distance to that site. -/
theorem pairError_row {R n : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true)
    {K : Matrix (Site R R) (Site R R) ℝ} {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    {τ a B C p η : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 ≤ η) (hηa : η ≤ a) (hηp : η ≤ p)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * a * siteDist x y))
    (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ)
    (ha₀ : m.agree q₀ v₀) (ha₁ : m.agree q₁ v₁)
    (hc : ∀ x ∈ A, ∀ y ≠ x,
      |symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)| * τ ^ 2 ≤
        B * Real.exp (-2 * p * s))
    {x : Site R R} (hx : x ∈ A) (y : Site R R) :
    |pairError K (matchEquiv m) q₀ q₁ v₀ v₁ x y| ≤
      (B + 4 * C) * Real.exp (-η * s) * ((1 + (siteDist x y : ℝ) ^ 2) *
        Real.exp (-a * siteDist x y)) := by
  by_cases hxy : x = y
  · subst y
    simp only [pairError, pairChange_self, mul_zero, sub_self, abs_zero]
    positivity
  by_cases hd : siteDist x y ≤ s
  · have hx' : x ∈ neighbourhood A s := mem_neighbourhood hx
    have hy' : y ∈ neighbourhood A s := by
      simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, by rwa [Bg.PathGeometry.dist_comm]⟩
    have h := pairError_near hτ hτ₁ hB hC hK (matchEquiv_dist m) h₀ h₁ x y
      (match_spin_eq m hm ha₀ x hx') (match_spin_eq m hm ha₀ y hy')
      (match_spin_eq m hm ha₁ x hx') (match_spin_eq m hm ha₁ y hy')
      (hc x hx y (Ne.symm hxy))
    refine h.trans ?_
    gcongr <;> linarith
  · refine (pairError_far (s := s) (q₀ := q₀) (q₁ := q₁) (v₀ := v₀) (v₁ := v₁)
      hC hη hηa hK (matchEquiv_dist m) x y (by omega)).trans ?_
    calc
      _ ≤ (B + 4 * C) * Real.exp (-η * s) * Real.exp (-a * siteDist x y) := by
        gcongr
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        conv_lhs => rw [← one_mul (Real.exp (-a * siteDist x y))]
        have hd' : 1 ≤ 1 + (siteDist x y : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (siteDist x y : ℝ)]
        exact mul_le_mul_of_nonneg_right hd' (Real.exp_nonneg _)

private theorem quadratic_change {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (q₀ q₁ : Config X n) :
    spinQuadratic K q₁ - spinQuadratic K q₀ =
      (∑ x, ∑ y, symCoeff K x y * pairChange q₀ q₁ x y) / 2 := by
  rw [spinQuadratic_sym K q₁, spinQuadratic_sym K q₀, ← sub_div]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, pairChange]

private theorem quadratic_error_sum {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (E : X ≃ X) (q₀ q₁ v₀ v₁ : Config X n) :
    (spinQuadratic K q₁ - spinQuadratic K q₀) -
      (spinQuadratic K v₁ - spinQuadratic K v₀) =
      (∑ x, ∑ y, pairError K E q₀ q₁ v₀ v₁ x y) / 2 := by
  rw [quadratic_change, quadratic_change, ← sub_div]
  have h (f : X → X → ℝ) : (∑ x, ∑ y, f (E x) (E y)) = ∑ x, ∑ y, f x y := by
    simp only [Equiv.sum_comp]
    exact Equiv.sum_comp E (fun x => ∑ y, f x y)
  rw [← h (fun x y => symCoeff K x y * pairChange v₀ v₁ x y)]
  simp only [← Finset.sum_sub_distrib, pairError]

/-- The matched quadratic increments inherit exponential agreement from the
two-site coefficient tests and the matrix tail. -/
theorem quadratic_agreement {R n : ℕ} [NeZero R] {A A' : Finset (Site R R)} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = true)
    {K : Matrix (Site R R) (Site R R) ℝ} {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    {τ a B C p η M : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 ≤ η) (hηa : η ≤ a) (hηp : η ≤ p)
    (hK : ∀ x y, |K x y| ≤ C * Real.exp (-2 * a * siteDist x y))
    (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ)
    (ha₀ : m.agree q₀ v₀) (ha₁ : m.agree q₁ v₁)
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A', v₀ x = v₁ x)
    (hc : ∀ x ∈ A, ∀ y ≠ x,
      |symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)| * τ ^ 2 ≤
        B * Real.exp (-2 * p * s))
    (hM : ∀ x : Site R R, ∑ y,
      (1 + (siteDist x y : ℝ) ^ 2) * Real.exp (-a * siteDist x y) ≤ M) :
    |(spinQuadratic K q₁ - spinQuadratic K q₀) -
      (spinQuadratic K v₁ - spinQuadratic K v₀)| ≤
      (B + 4 * C) * M * A.card * Real.exp (-η * s) := by
  let f := pairError K (matchEquiv m) q₀ q₁ v₀ v₁
  let L := (B + 4 * C) * Real.exp (-η * s)
  have hz (x : Site R R) (hx : x ∉ A) (y : Site R R) (hy : y ∉ A) : f x y = 0 := by
    have hx' : matchEquiv m x ∉ A' := fun h => hx ((matchEquiv_mem m hm x).mpr h)
    have hy' : matchEquiv m y ∉ A' := fun h => hy ((matchEquiv_mem m hm y).mpr h)
    simp [f, pairError, pairChange, hq x hx, hq y hy, hv _ hx', hv _ hy']
  have hrow (x : Site R R) (hx : x ∈ A) : ∑ y, |f x y| ≤ L * M := by
    calc
      _ ≤ ∑ y, L * ((1 + (siteDist x y : ℝ) ^ 2) * Real.exp (-a * siteDist x y)) :=
        Finset.sum_le_sum fun y _ =>
          pairError_row m hm hτ hτ₁ hB hC hη hηa hηp hK h₀ h₁ ha₀ ha₁ hc hx y
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM x) (by dsimp [L]; positivity)
  have hsum := sum_symmetric_support A f (pairError_comm K (matchEquiv m) q₀ q₁ v₀ v₁)
    hz hrow
  rw [quadratic_error_sum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change |∑ x, ∑ y, f x y| / 2 ≤ _
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact hsum.trans_eq (by dsimp [L]; ring)

end
end SigmaModel.CompactRemainder
