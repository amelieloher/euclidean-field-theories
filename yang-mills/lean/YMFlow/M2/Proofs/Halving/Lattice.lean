module

public import YMFlow.M2.Proofs.Halving.Det
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Poly.Poly04
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# x.halving: explicit lattice sums

`Σ_{z ∈ ℤ} e^{-a|z|} ≤ 1 + 2/a`, hence `Σ_{x ∈ ℤ⁴} e^{-κ|x|} ≤ (1 + 8/κ)⁴`; the column sums
`Σ_f |a(f)|` and their tails outside a ball for `|a(f)| ≤ C e^{-κ|f - y|}`, with constants explicit in
`κ` (the decay of `J_{m',j}` is `c/ℓ_j`, 06:333). The sets `Y` (finite) and `Y' ⊆ Y` of Step 3.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

theorem int_exp_le {a : ℝ} (ha : 0 < a) :
    ∑' z : ℤ, ENNReal.ofReal (Real.exp (-(a * (z.natAbs : ℝ)))) ≤ ENNReal.ofReal (1 + 2 / a) := by
  set r := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hg : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have e1 : ∀ n : ℕ, Real.exp (-(a * (((n : ℤ)).natAbs : ℝ))) = r ^ n := fun n => by
    simp only [Int.natAbs_natCast, hr, ← Real.exp_nat_mul]; congr 1; ring
  have e2 : ∀ n : ℕ, Real.exp (-(a * ((-((n : ℤ) + 1)).natAbs : ℝ))) = r * r ^ n := fun n => by
    have h : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [h, ← pow_succ']; simp only [hr, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hs1 : Summable fun n : ℕ => Real.exp (-(a * (((n : ℤ)).natAbs : ℝ))) :=
    hg.congr fun n => (e1 n).symm
  have hs2 : Summable fun n : ℕ => Real.exp (-(a * ((-((n : ℤ) + 1)).natAbs : ℝ))) :=
    (hg.mul_left r).congr fun n => (e2 n).symm
  set F : ℤ → ℝ := fun z => Real.exp (-(a * (z.natAbs : ℝ))) with hF
  have hs := Summable.of_nat_of_neg_add_one (f := F) hs1 hs2
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := F) (fun _ => (Real.exp_pos _).le) hs,
    tsum_of_nat_of_neg_add_one (f := F) hs1 hs2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_congr e1, tsum_congr e2, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hpos : 0 < 1 - r := by linarith
  have h1 : r * (1 + a) ≤ 1 := by
    have h2 := Real.add_one_le_exp a
    have h3 : r * Real.exp a = 1 := by rw [hr, ← Real.exp_add]; simp
    calc r * (1 + a) = r * (a + 1) := by ring
      _ ≤ r * Real.exp a := mul_le_mul_of_nonneg_left h2 hr0
      _ = 1 := h3
  have key : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by rw [div_eq_mul_inv]; ring
  rw [key, div_le_iff₀ hpos]
  have h4 : 2 * r ≤ 2 / a * (1 - r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  have e : (1 + 2 / a) * (1 - r) = (1 - r) + 2 / a * (1 - r) := by ring
  rw [e]; linarith

theorem pt_exp_le {κ : ℝ} (hκ : 0 < κ) :
    ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) ≤
      ENNReal.ofReal ((1 + 8 / κ) ^ 4) := by
  have h1 : ∀ x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) ≤
      ∏ i, ENNReal.ofReal (Real.exp (-((κ / 4) * (((x i).natAbs : ℕ) : ℝ)))) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := Lib.Series.sum_natAbs_le_Scaling x
    have e : ∑ i : Dir, -((κ / 4) * (((x i).natAbs : ℕ) : ℝ)) =
        -((κ / 4) * ∑ i, (((x i).natAbs : ℕ) : ℝ)) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [e]
    nlinarith
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [Lib.Series.tsum_pi_prod (β := ℤ) 4
    (fun _ z => ENNReal.ofReal (Real.exp (-((κ / 4) * ((z.natAbs : ℕ) : ℝ)))))]
  have h2 := int_exp_le (a := κ / 4) (by positivity)
  have e8 : 2 / (κ / 4) = 8 / κ := by field_simp; norm_num
  rw [e8] at h2
  calc ∏ _i : Dir, ∑' z : ℤ, ENNReal.ofReal (Real.exp (-((κ / 4) * ((z.natAbs : ℕ) : ℝ))))
      ≤ ∏ _i : Dir, ENNReal.ofReal (1 + 8 / κ) := Finset.prod_le_prod' fun _ _ => h2
    _ = ENNReal.ofReal ((1 + 8 / κ) ^ 4) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

/-- The column sum: `Σ_f |a(f)| ≤ 4 C (1 + 8/κ)⁴` if `|a(f)| ≤ C e^{-κ|f - y|}`. -/
theorem col_sum_explicit {a : Link ℤ → ℝ} {CJ κ : ℝ} (hκ : 0 < κ) (hCJ : 0 ≤ CJ) (y : Pt ℤ)
    (ha : ∀ f, |a f| ≤ CJ * Real.exp (-(κ * (pdist f.1 y : ℝ)))) :
    ∑' f, ENNReal.ofReal |a f| ≤ ENNReal.ofReal (CJ * (4 * (1 + 8 / κ) ^ 4)) := by
  calc ∑' f, ENNReal.ofReal |a f|
      ≤ ∑' f : Link ℤ, ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (-(κ * (pdist f.1 y : ℝ)))) :=
        ENNReal.tsum_le_tsum fun f => by rw [← ENNReal.ofReal_mul hCJ]; exact ENNReal.ofReal_le_ofReal (ha f)
    _ = ENNReal.ofReal CJ * ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist f.1 y : ℝ)))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal CJ * (4 * ENNReal.ofReal ((1 + 8 / κ) ^ 4)) := by
        gcongr
        exact (Lib.Series.tsum_fine_le κ y).trans (by gcongr; exact pt_exp_le hκ)
    _ = _ := by
        rw [ENNReal.ofReal_mul hCJ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The tail outside the ball `|f - y| ≤ R`: `≤ 4 C e^{-κR/2} (1 + 16/κ)⁴`. -/
theorem col_tail_explicit {a : Link ℤ → ℝ} {CJ κ : ℝ} (hκ : 0 < κ) (hCJ : 0 ≤ CJ) (y : Pt ℤ) (R : ℝ)
    (ha : ∀ f, |a f| ≤ CJ * Real.exp (-(κ * (pdist f.1 y : ℝ)))) :
    ∑' f, {f : Link ℤ | (pdist f.1 y : ℝ) ≤ R}ᶜ.indicator (fun f => ENNReal.ofReal |a f|) f ≤
      ENNReal.ofReal (CJ * Real.exp (-(κ / 2 * R)) * (4 * (1 + 8 / (κ / 2)) ^ 4)) := by
  have hb : ∀ f, |{f : Link ℤ | (pdist f.1 y : ℝ) ≤ R}ᶜ.indicator a f| ≤
      CJ * Real.exp (-(κ / 2 * R)) * Real.exp (-(κ / 2 * (pdist f.1 y : ℝ))) := by
    intro f
    by_cases hf : (pdist f.1 y : ℝ) ≤ R
    · rw [Set.indicator_of_notMem (by simpa using hf)]; simp only [abs_zero]; positivity
    · rw [Set.indicator_of_mem (by simpa using hf)]
      refine (ha f).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      push Not at hf
      nlinarith
  refine le_trans (le_of_eq (tsum_congr fun f => ?_))
    (col_sum_explicit (by positivity) (by positivity) y hb)
  by_cases hf : (pdist f.1 y : ℝ) ≤ R
  · rw [Set.indicator_of_notMem (by simpa using hf), Set.indicator_of_notMem (by simpa using hf)]
    simp
  · rw [Set.indicator_of_mem (by simpa using hf), Set.indicator_of_mem (by simpa using hf)]

/-! ## The sets `Y'` and `Y` -/

/-- `Y = {f : |f - y| ≤ R + r}` as a finite set (`nearFin` around the link `(y, 0)`). -/
@[expose] def ballY (y : Pt ℤ) (R : ℝ) : Finset (Link ℤ) := Lib.Graphs.nearFin ⌊R⌋₊ (y, 0)

theorem mem_ballY {y : Pt ℤ} {R : ℝ} {f : Link ℤ} (h : (pdist f.1 y : ℝ) ≤ R) : f ∈ ballY y R := by
  unfold ballY
  refine Lib.Graphs.mem_nearFin ?_
  simp only [ldist]; rw [Lib.LatticeSym.pdist_comm']; exact h

theorem card_ballY {y : Pt ℤ} {R : ℝ} (hR : 1 ≤ R) : ((ballY y R).card : ℝ) ≤ 324 * R ^ 4 :=
  Lib.Graphs.card_nearFin_le hR _

/-- `Y' ⊆ Y` and the links outside `Y` are outside `Y_{m'}(f)` for `f ∈ Y'`. -/
theorem sep_ballY {β : ℝ} {y : Pt ℤ} {R : ℝ} {f g : Link ℤ} (hf : (pdist f.1 y : ℝ) ≤ R)
    (hg : g ∉ ballY y (R + Real.log β ^ 4)) : g ∉ nearLinks β f := by
  intro hn
  refine hg (mem_ballY ?_)
  have h1 := Lib.LatticeSym.pdist_triangle g.1 f.1 y
  have h2 : (pdist g.1 f.1 : ℝ) ≤ Real.log β ^ 4 := by
    have : (ldist f g : ℝ) ≤ Real.log β ^ 4 := hn
    simp only [ldist] at this; rwa [Lib.LatticeSym.pdist_comm']
  have h3 : (pdist g.1 y : ℝ) ≤ (pdist g.1 f.1 : ℝ) + (pdist f.1 y : ℝ) := by exact_mod_cast h1
  linarith

/-! ## Elementary bounds -/

/-- `L^a e^{wL - cL⁴} ≤ K` for `L ≥ 1`. -/
theorem quartic_exp_le {c w a : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → L ^ a * Real.exp (w * L - c * L ^ 4) ≤ K := by
  refine ⟨Real.exp ((w + a) * max 1 (2 * (w + a) / c)), (Real.exp_pos _).le, fun L hL => ?_⟩
  have h1 : L ^ a ≤ Real.exp (a * L) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have := Real.log_le_self (by linarith : (0 : ℝ) ≤ L)
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 := Lib.Poly.lin_le_quartic hc (by linarith : 0 ≤ w + a) hL
  calc L ^ a * Real.exp (w * L - c * L ^ 4) ≤ Real.exp (a * L) * Real.exp (w * L - c * L ^ 4) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp ((w + a) * L - c * L ^ 4) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ c * L ^ 4 := by positivity
        linarith

/-- Products of polynomial bounds. -/
theorem poly_mul {L P Q K1 K2 a1 a2 : ℝ} (hL : 0 < L) (hP : 0 ≤ P)
    (h1 : P ≤ K1 * L ^ a1) (h2 : Q ≤ K2 * L ^ a2) (hQ : 0 ≤ Q) :
    P * Q ≤ (K1 * K2) * L ^ (a1 + a2) := by
  rw [Real.rpow_add hL]
  calc P * Q ≤ (K1 * L ^ a1) * (K2 * L ^ a2) := mul_le_mul h1 h2 hQ (hP.trans h1)
    _ = _ := by ring

end YMFlow.M2.Proofs.Halving
