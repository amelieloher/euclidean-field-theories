module

public import YMFlow.M3.Proofs.Ends.Jets
public import YMFlow.M3.Proofs.Ends.Const
public import YMFlow.M3.Proofs.Ends.NineCell
public import YMFlow.Lib.LatticeSym.RS1

/-!
# l.ends, helper: the weights of Step 5 (B:628-645)

For a configuration `c` of nine slots, `us c` and `et c` are the centres of the slots and of the retained labels relative to the cell point, `mo = us - et`.
The weight `χ_R(slots) - χ_R(retained labels)` is the sum of the products `tA`, `tB`, `tE` with the derivatives of `χ_R` at the difference of the cell points and
of a remainder of the size `R⁻³` (`wei_split`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ}

/-- The centre of three slots. -/
@[expose] def ce3 (b : ℕ) (c : Fin 9 → JSlot N) (i j k : Fin 9) : Dir → ℝ :=
  (1 / 3 : ℝ) • ((jointSiteSites b).pos (c i).1 + (jointSiteSites b).pos (c j).1 + (jointSiteSites b).pos (c k).1)

/-- The cell point. -/
@[expose] def cp0 (b : ℕ) (c : Fin 9 → JSlot N) : Dir → ℝ := ptR (sCellPt b (c 0).1)

/-- The centre of the slots and that of the retained labels, relative to the cell point. -/
@[expose] def us (b : ℕ) (c : Fin 9 → JSlot N) : Dir → ℝ := ce3 b c 3 4 5 - cp0 b c
@[expose] def et (b : ℕ) (c : Fin 9 → JSlot N) : Dir → ℝ := ce3 b c 0 1 2 - cp0 b c

theorem mo9_eq (k : Dir) (c : Fin 9 → JSlot N) : mo9 b k c = us b c k - et b c k := by
  show (1 / 3 : ℝ) * _ = (1 / 3 * (_ + _ + _) - _) - (1 / 3 * (_ + _ + _) - _)
  ring

theorem cfgDist_nonneg (c : Fin 9 → JSlot N) : 0 ≤ cfgDist (k := 8) b c := Real.iSup_nonneg fun _ => enorm4_nonneg _

theorem slot_dist (c : Fin 9 → JSlot N) (r : Fin 9) : enorm4 ((jointSiteSites b).pos (c r).1 - cp0 b c) ≤ cfgDist (k := 8) b c :=
  le_ciSup (f := fun r : Fin 9 => enorm4 ((jointSiteSites b).pos (c r).1 - ptR (sCellPt b (c 0).1))) (Set.finite_range _).bddAbove r

theorem ce3_dist (c : Fin 9 → JSlot N) (i j k : Fin 9) : enorm4 (ce3 b c i j k - cp0 b c) ≤ cfgDist (k := 8) b c := by
  have e : ce3 b c i j k - cp0 b c = (1 / 3 : ℝ) • (((jointSiteSites b).pos (c i).1 - cp0 b c + ((jointSiteSites b).pos (c j).1 - cp0 b c)) +
      ((jointSiteSites b).pos (c k).1 - cp0 b c)) := by
    unfold ce3; module
  rw [e, YMFlow.Lib.Misc.enorm4_smul (by norm_num)]
  have h1 := YMFlow.Lib.Taylor.enorm4_add_le ((jointSiteSites b).pos (c i).1 - cp0 b c + ((jointSiteSites b).pos (c j).1 - cp0 b c)) ((jointSiteSites b).pos (c k).1 - cp0 b c)
  have h2 := YMFlow.Lib.Taylor.enorm4_add_le ((jointSiteSites b).pos (c i).1 - cp0 b c) ((jointSiteSites b).pos (c j).1 - cp0 b c)
  have a := slot_dist (b := b) c i
  have b' := slot_dist (b := b) c j
  have d := slot_dist (b := b) c k
  linarith

theorem us_le (c : Fin 9 → JSlot N) : enorm4 (us b c) ≤ cfgDist (k := 8) b c := ce3_dist c 3 4 5

theorem et_le (c : Fin 9 → JSlot N) : enorm4 (et b c) ≤ cfgDist (k := 8) b c := ce3_dist c 0 1 2

theorem et_k (c : Fin 9 → JSlot N) (k : Dir) : |et b c k| ≤ cfgDist (k := 8) b c := (YMFlow.Lib.Misc.abs_le_enorm4 _ k).trans (et_le c)

theorem mo_k (c : Fin 9 → JSlot N) (k : Dir) : |mo9 b k c| ≤ 2 * cfgDist (k := 8) b c := by
  rw [mo9_eq]
  have h1 := (YMFlow.Lib.Misc.abs_le_enorm4 _ k).trans (us_le (b := b) c)
  have h2 := et_k (b := b) c k
  exact (abs_sub _ _).trans (by linarith)

theorem dc9_abs (c : Fin 9 → JSlot N) : |dc9 c| ≤ 1 := by
  unfold dc9; split_ifs <;> simp

/-- Two configurations: the difference of the cell points. -/
@[expose] def yy (b : ℕ) (c₁ c₂ : Fin 9 → JSlot N) : Dir → ℝ := ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)

theorem yy_eq (c₁ c₂ : Fin 9 → JSlot N) : yy b c₁ c₂ = cp0 b c₁ - cp0 b c₂ := by
  funext k; show (((sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) k : ℤ) : ℝ) = _; rw [Pi.sub_apply, Int.cast_sub]; rfl

/-- **The weight of Step 5.** -/
@[expose] def wei (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ :=
  if 4 ≤ R then dc9 c₁ * dc9 c₂ * (chiR χ R (ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5) - chiR χ R (ce3 b c₁ 0 1 2 - ce3 b c₂ 0 1 2)) else 0

/-- The factor at a vertex which does not cancel, of the second order. -/
@[expose] def q1 (b : ℕ) (k : Dir) (c : Fin 9 → JSlot N) : ℝ := -(et b c k + 1 / 2 * mo9 b k c)
@[expose] def q2 (b : ℕ) (k l : Dir) (c : Fin 9 → JSlot N) : ℝ := (et b c k + 1 / 2 * mo9 b k c) * mo9 b l c

/-- The terms of the first order. -/
@[expose] def tA (b : ℕ) (χ : ℝ → ℝ) (k : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := (dc9 c₁ * mo9 b k c₁) * dc9 c₂ * j1 χ R k (yy b c₁ c₂)
@[expose] def tA' (b : ℕ) (χ : ℝ → ℝ) (k : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := dc9 c₁ * (dc9 c₂ * mo9 b k c₂) * -j1 χ R k (yy b c₁ c₂)

/-- The terms of the second order, with the cancellation at the first vertex and at the second vertex. -/
@[expose] def tB (b : ℕ) (χ : ℝ → ℝ) (k l : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := (dc9 c₁ * mo9 b l c₁) * (j2 χ R k l (yy b c₁ c₂) * (dc9 c₂ * q1 b k c₂))
@[expose] def tB' (b : ℕ) (χ : ℝ → ℝ) (k l : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := dc9 c₁ * (j2 χ R k l (yy b c₁ c₂) * (dc9 c₂ * q2 b k l c₂))
@[expose] def tE (b : ℕ) (χ : ℝ → ℝ) (k l : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := (dc9 c₂ * mo9 b l c₂) * (j2 χ R k l (yy b c₁ c₂) * (dc9 c₁ * q1 b k c₁))
@[expose] def tE' (b : ℕ) (χ : ℝ → ℝ) (k l : Dir) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := dc9 c₂ * (j2 χ R k l (yy b c₁ c₂) * (dc9 c₁ * q2 b k l c₁))

/-- The Taylor polynomial of the weight. -/
@[expose] def tay (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ :=
  ∑ k, (tA b χ k R c₁ c₂ + tA' b χ k R c₁ c₂) + ∑ k, ∑ l, ((tB b χ k l R c₁ c₂ + tB' b χ k l R c₁ c₂) + (tE b χ k l R c₁ c₂ + tE' b χ k l R c₁ c₂))

/-- The remainder. -/
@[expose] def rem (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (c₁ c₂ : Fin 9 → JSlot N) : ℝ := wei b χ R c₁ c₂ - tay b χ R c₁ c₂

theorem tay_eq {R : ℝ} (hR : 4 ≤ R) (c₁ c₂ : Fin 9 → JSlot N) : tay b χ R c₁ c₂ = dc9 c₁ * dc9 c₂ *
    (iteratedFDeriv ℝ 1 (chiR χ R) (yy b c₁ c₂) (fun _ => (us b c₁ - et b c₁) - (us b c₂ - et b c₂)) +
      iteratedFDeriv ℝ 2 (chiR χ R) (yy b c₁ c₂) ![et b c₁ - et b c₂, (us b c₁ - et b c₁) - (us b c₂ - et b c₂)] +
      (1 / 2) * iteratedFDeriv ℝ 2 (chiR χ R) (yy b c₁ c₂) (fun _ => (us b c₁ - et b c₁) - (us b c₂ - et b c₂))) := by
  have e : (fun _ : Fin 2 => (us b c₁ - et b c₁) - (us b c₂ - et b c₂)) = ![(us b c₁ - et b c₁) - (us b c₂ - et b c₂), (us b c₁ - et b c₁) - (us b c₂ - et b c₂)] := by
    funext i; fin_cases i <;> rfl
  rw [e, j1_sum hR, j2_sum hR, j2_sum hR]
  unfold tay
  rw [add_assoc, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold tA tA'
    rw [mo9_eq, mo9_eq]
    simp only [Pi.sub_apply]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold tB tB' tE tE' q1 q2
    simp only [mo9_eq, Pi.sub_apply]
    ring

theorem tay_small {R : ℝ} (hR : ¬4 ≤ R) (c₁ c₂ : Fin 9 → JSlot N) : tay b χ R c₁ c₂ = 0 := by
  have h1 : ∀ k x, j1 χ R k x = 0 := fun k x => if_neg hR
  have h2 : ∀ k l x, j2 χ R k l x = 0 := fun k l x => if_neg hR
  unfold tay tA tA' tB tB' tE tE'
  simp only [h1, h2, neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- **The remainder is of the third order.** -/
theorem rem_le (hχ : IsCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ c₁ c₂ : Fin 9 → JSlot N,
    |rem b χ R c₁ c₂| ≤ C * R⁻¹ ^ 3 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂)) ^ 3 := by
  obtain ⟨C, hC, h⟩ := chiR_taylor hχ
  refine ⟨C * 6 ^ 3, by positivity, fun R hR c₁ c₂ => ?_⟩
  have hR0 : 0 < R := by linarith
  have a0 := cfgDist_nonneg (b := b) c₁
  have b0 := cfgDist_nonneg (b := b) c₂
  set D := max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂) with hD
  have hD1 : cfgDist (k := 8) b c₁ ≤ D := le_max_left _ _
  have hD2 : cfgDist (k := 8) b c₂ ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := a0.trans hD1
  by_cases q : 4 ≤ R
  swap
  · unfold rem wei
    rw [if_neg q, tay_small q, sub_zero, abs_zero]; positivity
  have h1 := h R hR0 (yy b c₁ c₂) (et b c₁ - et b c₂) ((us b c₁ - et b c₁) - (us b c₂ - et b c₂))
  have e1 : yy b c₁ c₂ + (et b c₁ - et b c₂) = ce3 b c₁ 0 1 2 - ce3 b c₂ 0 1 2 := by rw [yy_eq]; unfold et; abel
  have e2 : yy b c₁ c₂ + (et b c₁ - et b c₂) + ((us b c₁ - et b c₁) - (us b c₂ - et b c₂)) = ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5 := by
    rw [yy_eq]; unfold et us; abel
  rw [e2, e1] at h1
  unfold rem wei
  rw [if_pos q, tay_eq q, ← mul_sub, abs_mul]
  have hd : |dc9 c₁ * dc9 c₂| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (dc9_abs _) (abs_nonneg _) (dc9_abs _)
  have n1 := (YMFlow.Lib.Poly.norm_le_enorm4 (et b c₁)).trans (et_le c₁)
  have n2 := (YMFlow.Lib.Poly.norm_le_enorm4 (et b c₂)).trans (et_le c₂)
  have n3' := (YMFlow.Lib.Poly.norm_le_enorm4 (us b c₁)).trans (us_le c₁)
  have n4 := (YMFlow.Lib.Poly.norm_le_enorm4 (us b c₂)).trans (us_le c₂)
  have hn : ‖et b c₁ - et b c₂‖ + ‖(us b c₁ - et b c₁) - (us b c₂ - et b c₂)‖ ≤ 6 * (1 + D) := by
    have m1 := norm_sub_le (et b c₁) (et b c₂)
    have m2 := norm_sub_le (us b c₁ - et b c₁) (us b c₂ - et b c₂)
    have m3 := norm_sub_le (us b c₁) (et b c₁)
    have m4 := norm_sub_le (us b c₂) (et b c₂)
    linarith
  refine (mul_le_mul hd h1 (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  calc _ ≤ C * (6 * (1 + D)) ^ 3 * R⁻¹ ^ 3 := by gcongr
    _ = _ := by ring

/-- The remainder lives near the annulus. -/
theorem rem_supp (hχ : IsCutoff χ) {R : ℝ} {c₁ c₂ : Fin 9 → JSlot N} (h : rem b χ R c₁ c₂ ≠ 0) :
    R - 8 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂)) ≤ enorm4 (yy b c₁ c₂) ∧
      enorm4 (yy b c₁ c₂) ≤ 2 * R + 8 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂)) := by
  have a0 := cfgDist_nonneg (b := b) c₁
  set D := max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂) with hD
  have hD1 : cfgDist (k := 8) b c₁ ≤ D := le_max_left _ _
  have hD2 : cfgDist (k := 8) b c₂ ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := a0.trans hD1
  by_cases q : 4 ≤ R
  swap
  · refine absurd ?_ h
    unfold rem wei
    rw [if_neg q, tay_small q, sub_zero]
  have hR0 : 0 < R := by linarith
  by_cases t : tay b χ R c₁ c₂ = 0
  · have hw : wei b χ R c₁ c₂ ≠ 0 := fun w => h (by unfold rem; rw [w, t, sub_zero])
    unfold wei at hw
    rw [if_pos q] at hw
    obtain ⟨g1, g2⟩ := YMFlow.Lib.Misc.chiR_ne_annulus hχ hR0 (right_ne_zero_of_mul hw)
    have u1 := us_le (b := b) c₁
    have u2 := us_le (b := b) c₂
    have v1 := et_le (b := b) c₁
    have v2 := et_le (b := b) c₂
    have e1 : ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5 - (ce3 b c₁ 0 1 2 - ce3 b c₂ 0 1 2) = (us b c₁ - et b c₁) - (us b c₂ - et b c₂) := by unfold us et; abel
    have s : ∀ x y : Dir → ℝ, enorm4 (x - y) ≤ enorm4 x + enorm4 y := fun x y => by
      have := tri4 x 0 y
      rwa [sub_zero, zero_sub, YMFlow.Lib.Taylor.enorm4_neg] at this
    have d1 : enorm4 (ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5 - (ce3 b c₁ 0 1 2 - ce3 b c₂ 0 1 2)) ≤ 4 * D := by
      rw [e1]
      have := s (us b c₁ - et b c₁) (us b c₂ - et b c₂)
      have := s (us b c₁) (et b c₁)
      have := s (us b c₂) (et b c₂)
      linarith
    have e2 : ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5 = yy b c₁ c₂ + (us b c₁ - us b c₂) := by rw [yy_eq]; unfold us; abel
    have e3 : yy b c₁ c₂ = (ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5) - (us b c₁ - us b c₂) := by rw [e2]; abel
    have d2 := s (us b c₁) (us b c₂)
    have d3 := YMFlow.Lib.Taylor.enorm4_add_le (yy b c₁ c₂) (us b c₁ - us b c₂)
    have d4 := s (ce3 b c₁ 3 4 5 - ce3 b c₂ 3 4 5) (us b c₁ - us b c₂)
    rw [← e2] at d3
    rw [← e3] at d4
    constructor <;> linarith
  · have hj : R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R := by
      by_contra hn
      refine t ?_
      have h1 : ∀ k, j1 χ R k (yy b c₁ c₂) = 0 := fun k => by by_contra g; exact hn (j1_supp hχ g).2
      have h2 : ∀ k l, j2 χ R k l (yy b c₁ c₂) = 0 := fun k l => by by_contra g; exact hn (j2_supp hχ g).2
      unfold tay tA tA' tB tB' tE tE'
      simp only [h1, h2, neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    constructor <;> linarith

end YMFlow.M3.Proofs.Ends
