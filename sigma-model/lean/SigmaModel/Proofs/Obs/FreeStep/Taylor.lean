module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Fourth-order bounds at zero for the fine symbol in `FreeStep` (L847, L6683–L6695). -/

public section

namespace SigmaModel.FreeStep

theorem cosine_quartic (z : ℂ) :
    ‖Complex.cos z - (1 - z ^ 2 / 2)‖ ≤ ‖z‖ ^ 4 * Real.exp ‖z‖ := by
  let u := z * Complex.I
  let P (w : ℂ) := ∑ m ∈ Finset.range 4, w ^ m / (m.factorial : ℂ)
  have hp : (P u + P (-u)) / 2 = 1 - z ^ 2 / 2 := by
    simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      Nat.cast_succ, Nat.cast_zero, u]
    linear_combination (norm := ring) (z ^ 2 / 2) * Complex.I_sq
  rw [Complex.cos, ← hp, neg_mul, ← sub_div, norm_div]
  change ‖Complex.exp u + Complex.exp (-u) - (P u + P (-u))‖ / ‖(2 : ℂ)‖ ≤ _
  have hsub : Complex.exp u + Complex.exp (-u) - (P u + P (-u)) =
      (Complex.exp u - P u) + (Complex.exp (-u) - P (-u)) := by ring
  rw [hsub, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h₀ := Complex.norm_exp_sub_sum_le_norm_mul_exp u 4
  have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) 4
  have hu : ‖u‖ = ‖z‖ := by simp [u]
  have hs := (norm_add_le (Complex.exp u - P u) (Complex.exp (-u) - P (-u))).trans
    (add_le_add h₀ h₁)
  rw [norm_neg, hu] at hs
  linarith

private noncomputable def phase (p : Fin 2 → ℂ) (x : Lattice) : ℂ :=
  ∑ i, p i * (x i : ℂ)

private theorem phase_bound (p : Fin 2 → ℂ) (x : Lattice) :
    ‖phase p x‖ ≤ ‖p‖ * latticeSize x := by
  rw [phase, latticeSize, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm p i) (abs_nonneg _)

private theorem moment_weight_le {a : ℝ} (ha : 0 < a) (x : Lattice) (n : ℕ) :
    latticeSize x ^ n * Real.exp (a / 4 * latticeSize x) ≤
      (n.factorial / (a / 4) ^ n) * Real.exp (a * euclNorm x) := by
  have hn : 0 ≤ latticeSize x := Finset.sum_nonneg fun i _ => abs_nonneg (x i : ℝ)
  have hb : 0 < a / 4 := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (a / 4 * latticeSize x) (mul_nonneg hb.le hn) n
  rw [mul_pow, div_le_iff₀ hf] at h
  have hp : latticeSize x ^ n ≤
      (n.factorial / (a / 4) ^ n) * Real.exp (a / 4 * latticeSize x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb n), mul_comm (latticeSize x ^ n)]
    exact h.trans_eq (mul_comm _ _)
  calc
    _ ≤ ((n.factorial / (a / 4) ^ n) * Real.exp (a / 4 * latticeSize x)) *
          Real.exp (a / 4 * latticeSize x) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (n.factorial / (a / 4) ^ n) * Real.exp (a / 2 * latticeSize x) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) ha.le]

theorem form_moments {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (n : ℕ) :
    Summable (fun x => |κ x| * (latticeSize x ^ n *
      Real.exp (F.rate / 4 * latticeSize x))) ∧
    (∑' x, |κ x| * (latticeSize x ^ n * Real.exp (F.rate / 4 * latticeSize x))) ≤
      (n.factorial / (F.rate / 4) ^ n) * F.upper := by
  let f x := |κ x| * (latticeSize x ^ n * Real.exp (F.rate / 4 * latticeSize x))
  have hn (x : Lattice) : 0 ≤ latticeSize x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hf (x : Lattice) : 0 ≤ f x :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (hn x) _) (Real.exp_pos _).le)
  have hS (S : Finset Lattice) :
      ∑ x ∈ S, f x ≤ (n.factorial / (F.rate / 4) ^ n) * F.upper := by
    calc
      _ ≤ ∑ x ∈ S, (n.factorial / (F.rate / 4) ^ n) *
          (Real.exp (F.rate * euclNorm x) * |κ x|) := by
        apply Finset.sum_le_sum
        intro x _
        unfold f
        calc
          _ ≤ |κ x| * ((n.factorial / (F.rate / 4) ^ n) *
              Real.exp (F.rate * euclNorm x)) :=
            mul_le_mul_of_nonneg_left (moment_weight_le F.rate_pos x n) (abs_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := F.rate_pos
        exact mul_le_mul_of_nonneg_left (hκ.decay S) (by positivity)
  exact ⟨summable_of_sum_le hf hS, Real.tsum_le_of_sum_le hf hS⟩

/-- The analytic quadratic term of the input form. -/
noncomputable def quadraticTerm (κ : Lattice → ℝ) (p : Fin 2 → ℂ) : ℂ :=
  ∑' x, -(κ x : ℂ) * phase p x ^ 2 / 2

private theorem quadratic_summable {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℂ) : Summable (fun x => ‖-(κ x : ℂ) * phase p x ^ 2 / 2‖) := by
  apply ((form_moments hκ 2).1.mul_left (‖p‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hn : 0 ≤ latticeSize x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hp := pow_le_pow_left₀ (norm_nonneg _) (phase_bound p x) 2
  have he := Real.one_le_exp (mul_nonneg (div_nonneg F.rate_pos.le (by norm_num : 0 ≤ (4 : ℝ))) hn)
  rw [mul_pow] at hp
  simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ |κ x| * (‖p‖ ^ 2 * latticeSize x ^ 2) := by
      refine (div_le_self (by positivity) (by norm_num)).trans ?_
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = ‖p‖ ^ 2 * (|κ x| * latticeSize x ^ 2) := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right (sq_nonneg _) he

theorem quadratic_remainder {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {p : Fin 2 → ℂ} (hp : ‖p‖ ≤ F.rate / 4) :
    ‖waveSymbol κ p - waveSymbol κ 0 - quadraticTerm κ p‖ ≤
      (24 / (F.rate / 4) ^ 4) * F.upper * ‖p‖ ^ 4 := by
  let f x := (κ x : ℂ) * (Complex.cos (phase p x) - (1 - phase p x ^ 2 / 2))
  let m x := |κ x| * (latticeSize x ^ 4 * Real.exp (F.rate / 4 * latticeSize x))
  have hb (x : Lattice) : ‖f x‖ ≤ ‖p‖ ^ 4 * m x := by
    have hn : 0 ≤ latticeSize x := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hphase := phase_bound p x
    have he := hphase.trans (mul_le_mul_of_nonneg_right hp hn)
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, m]
    calc
      _ ≤ |κ x| * (‖phase p x‖ ^ 4 * Real.exp ‖phase p x‖) :=
        mul_le_mul_of_nonneg_left (cosine_quartic _) (abs_nonneg _)
      _ ≤ |κ x| * ((‖p‖ * latticeSize x) ^ 4 *
          Real.exp (F.rate / 4 * latticeSize x)) := by gcongr
      _ = _ := by ring
  have hf := ((form_moments hκ 4).1.mul_left (‖p‖ ^ 4)).of_nonneg_of_le
    (fun x => norm_nonneg (f x)) hb
  have hsum := summable_abs_of_decay F.rate_pos.le hκ.decay
  have hc : Summable (fun x => (κ x : ℂ)) := by
    apply Summable.of_norm
    simpa using hsum
  have hq := (quadratic_summable hκ p).of_norm
  have hp' : p ∈ Bg.momentumStrip (F.rate / 2) := fun i =>
    ((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ i).trans hp)).trans_lt (by
      linarith [F.rate_pos])
  have hw := (waveSymbol_of_sums F.rate_pos hκ.decay).2.1 p hp'
  have he (x : Lattice) : (κ x : ℂ) * Complex.cos (phase p x) =
      f x + (κ x : ℂ) + (-(κ x : ℂ) * phase p x ^ 2 / 2) := by unfold f; ring
  rw [waveSymbol_eq_cos (even_of_turn hκ.turn) p hw, show waveSymbol κ 0 = ∑' x, (κ x : ℂ) by
    simp [waveSymbol, Bg.latticeWave]]
  change ‖(∑' x, (κ x : ℂ) * Complex.cos (phase p x)) -
    (∑' x, (κ x : ℂ)) - quadraticTerm κ p‖ ≤ _
  rw [tsum_congr he, (hf.of_norm.add hc).tsum_add hq, hf.of_norm.tsum_add hc, quadraticTerm]
  have hcancel (x y z : ℂ) : x + y + z - y - z = x := by ring
  rw [hcancel]
  refine (norm_tsum_le_tsum_norm hf).trans ?_
  exact (hf.tsum_le_tsum hb ((form_moments hκ 4).1.mul_left (‖p‖ ^ 4))).trans (by
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (form_moments hκ 4).2 (pow_nonneg (norm_nonneg p) 4)
    norm_num [Nat.factorial] at h
    convert h using 1
    ring)

/-- The normalized quadratic dispersion in complex momentum. -/
@[expose] noncomputable def momentumSquare (p : Fin 2 → ℂ) : ℂ := ∑ i, p i ^ 2

theorem latticeSymbol_le_square (p : Fin 2 → ℝ) :
    latticeSymbol p ≤ ∑ i, p i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  linarith [Real.one_sub_sq_div_two_le_cos (x := p i)]

theorem latticeSymbol_ge_square (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (∑ i, p i ^ 2) ≤ latticeSymbol p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Real.cos_le_one_sub_mul_cos_sq (hp i)
  ring_nf at h ⊢
  linarith only [h]

theorem latticeSymbol_quartic {p : Fin 2 → ℝ} (hp : ‖p‖ ≤ 1) :
    ‖(latticeSymbol p : ℂ) - momentumSquare (realMomentum p)‖ ≤
      4 * Real.exp 1 * ‖p‖ ^ 4 := by
  have he (i : Fin 2) : ((2 - 2 * Real.cos (p i) : ℝ) : ℂ) -
      (p i : ℂ) ^ 2 = -2 * (Complex.cos (p i : ℂ) - (1 - (p i : ℂ) ^ 2 / 2)) := by
    simp
    ring
  simp only [latticeSymbol, momentumSquare, Complex.ofReal_sum, ← Finset.sum_sub_distrib,
    realMomentum, he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 2, 2 * (‖p‖ ^ 4 * Real.exp 1) := by
      apply Finset.sum_le_sum
      intro i _
      have h := cosine_quartic (p i : ℂ)
      have hi : ‖(p i : ℂ)‖ ≤ ‖p‖ := by simpa using norm_le_pi_norm p i
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi 4)
          (Real.exp_le_exp.mpr (hi.trans hp)) (Real.exp_pos _).le (by positivity))) (by norm_num)
    _ = _ := by simp; ring

private theorem waveSymbol_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    waveSymbol κ 0 = 0 := by
  have h := hκ.elliptic 0 (fun i => by simp [Real.pi_pos.le])
  simp [latticeSymbol] at h
  have hz : realMomentum 0 = 0 := by funext i; simp [realMomentum]
  rw [← hz, waveSymbol_real (even_of_turn hκ.turn)
    (summable_abs_of_decay F.rate_pos.le hκ.decay), le_antisymm h.2 h.1]
  rfl

private theorem norm_realMomentum (p : Fin 2 → ℝ) : ‖realMomentum p‖ = ‖p‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (fun i => by
      simpa [realMomentum] using norm_le_pi_norm p i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (realMomentum p))).mpr (fun i => by
      simpa [realMomentum] using norm_le_pi_norm (realMomentum p) i)

private theorem quad_smul (κ : Lattice → ℝ) (z : ℂ) (p : Fin 2 → ℂ) :
    quadraticTerm κ (z • p) = z ^ 2 * quadraticTerm κ p := by
  rw [quadraticTerm, quadraticTerm, ← tsum_mul_left]
  apply tsum_congr
  intro x
  have h : phase (z • p) x = z * phase p x := by
    simp [phase, mul_assoc, Pi.smul_apply, mul_add]
  rw [h]
  ring

private theorem square_smul (z : ℂ) (p : Fin 2 → ℂ) :
    momentumSquare (z • p) = z ^ 2 * momentumSquare p := by
  simp [momentumSquare, mul_add, mul_pow]

private theorem norm_square_le (p : Fin 2 → ℝ) : (∑ i, p i ^ 2) ≤ 2 * ‖p‖ ^ 2 := by
  have hh (i : Fin 2) : p i ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs (p i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm p i) _
  simpa [Fin.sum_univ_two, two_mul] using add_le_add (hh 0) (hh 1)

private theorem quadratic_match_real {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (p : Fin 2 → ℝ) :
    quadraticTerm κ (realMomentum p) = momentumSquare (realMomentum p) := by
  have hU : 0 ≤ F.upper := by simpa using hκ.decay ∅
  let r := min 1 (F.rate / 4)
  have hr : 0 < r := lt_min zero_lt_one (div_pos F.rate_pos (by norm_num))
  let B := (24 / (F.rate / 4) ^ 4) * F.upper + 4 * F.upper + 4 * Real.exp 1
  have hb : 0 ≤ B := by have := F.rate_pos; dsimp [B]; positivity
  have local_le (q : Fin 2 → ℝ) (hq : ‖q‖ ≤ r) :
      ‖quadraticTerm κ (realMomentum q) - momentumSquare (realMomentum q)‖ ≤ B * ‖q‖ ^ 4 := by
    have hR := quadratic_remainder hκ (p := realMomentum q) (by
      rw [norm_realMomentum]; exact hq.trans (min_le_right _ _))
    rw [waveSymbol_zero hκ, sub_zero, norm_realMomentum,
      waveSymbol_real (even_of_turn hκ.turn) (summable_abs_of_decay F.rate_pos.le hκ.decay)] at hR
    have hd := hκ.expand q fun i =>
      (show |q i| ≤ ‖q‖ by simpa using norm_le_pi_norm q i).trans
        ((hq.trans (min_le_left _ _)).trans (by linarith [Real.pi_gt_three]))
    have hD : ‖(formSymbol κ q : ℂ) - (latticeSymbol q : ℂ)‖ ≤ 4 * F.upper * ‖q‖ ^ 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine hd.trans ?_
      have hs := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg (q i))
        (norm_square_le q) 2
      calc
        _ ≤ F.upper * (2 * ‖q‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hs hU
        _ = _ := by ring
    have hl := latticeSymbol_quartic (hq.trans (min_le_left _ _))
    let x := quadraticTerm κ (realMomentum q)
    let y := (formSymbol κ q : ℂ)
    let z := (latticeSymbol q : ℂ)
    let w := momentumSquare (realMomentum q)
    have h₁ : ‖x - y‖ ≤ (24 / (F.rate / 4) ^ 4) * F.upper * ‖q‖ ^ 4 := by
      rw [norm_sub_rev]
      exact hR
    have hxy : ‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := by
      have he : x - w = ((x - y) + (y - z)) + (z - w) := by ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine hxy.trans ((add_le_add (add_le_add h₁ hD) hl).trans_eq ?_)
    unfold B
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  let t := min (r / (‖p‖ + 1)) (min 1 (ε / (B * ‖p‖ ^ 4 + 1)))
  have ht : 0 < t := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htε : t ≤ ε / (B * ‖p‖ ^ 4 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have htR : t * ‖p‖ ≤ r := by
    have h := (le_div_iff₀ (by positivity : 0 < ‖p‖ + 1)).mp
      (min_le_left (r / (‖p‖ + 1)) (min 1 (ε / (B * ‖p‖ ^ 4 + 1))))
    linarith
  have hs : realMomentum (t • p) = (t : ℂ) • realMomentum p := by
    funext i
    simp [realMomentum]
  have hn : ‖t • p‖ = t * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h := local_le (t • p) (by rwa [hn])
  rw [hs, quad_smul, square_smul, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, hn, mul_pow] at h
  have hu : ‖quadraticTerm κ (realMomentum p) - momentumSquare (realMomentum p)‖ ≤
      t ^ 2 * (B * ‖p‖ ^ 4) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    convert h using 1
    ring
  have hε' := (le_div_iff₀ (by positivity : 0 < B * ‖p‖ ^ 4 + 1)).mp htε
  calc
    _ ≤ t ^ 2 * (B * ‖p‖ ^ 4) := hu
    _ ≤ t * (B * ‖p‖ ^ 4 + 1) :=
      mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left ht1 ht.le])
        (by linarith) (by positivity) ht.le
    _ ≤ 0 + ε := by rwa [zero_add]

private theorem quadratic_match {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (p : Fin 2 → ℂ) :
    quadraticTerm κ p = momentumSquare p := by
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  let w : Fin 2 → ℝ := ![1, 1]
  let q (z : Fin 2 → ℂ) (x : Lattice) := -(κ x : ℂ) * phase z x ^ 2 / 2
  have hu : quadraticTerm κ (realMomentum u) = 1 := by
    rw [quadratic_match_real hκ]
    norm_num [momentumSquare, realMomentum, Fin.sum_univ_two, u]
  have hv : quadraticTerm κ (realMomentum v) = 1 := by
    rw [quadratic_match_real hκ]
    norm_num [momentumSquare, realMomentum, Fin.sum_univ_two, v]
  have hw : quadraticTerm κ (realMomentum w) = 2 := by
    rw [quadratic_match_real hκ]
    norm_num [momentumSquare, realMomentum, Fin.sum_univ_two, w]
  have hsum (z : Fin 2 → ℂ) : Summable (q z) := (quadratic_summable hκ z).of_norm
  have he (x : Lattice) : q p x =
      p 0 ^ 2 * q (realMomentum u) x + p 1 ^ 2 * q (realMomentum v) x +
        p 0 * p 1 * ((q (realMomentum w) x - q (realMomentum u) x) - q (realMomentum v) x) := by
    simp [q, phase, realMomentum, Fin.sum_univ_two, u, v, w]
    ring
  change (∑' x, q p x) = _
  rw [tsum_congr he, ((hsum _).mul_left _ |>.add ((hsum _).mul_left _)).tsum_add
    ((((hsum _).sub (hsum _)).sub (hsum _)).mul_left _)]
  rw [((hsum _).mul_left _).tsum_add ((hsum _).mul_left _)]
  simp only [tsum_mul_left, ((hsum _).sub (hsum _)).tsum_sub (hsum _),
    (hsum _).tsum_sub (hsum _)]
  change p 0 ^ 2 * quadraticTerm κ (realMomentum u) +
    p 1 ^ 2 * quadraticTerm κ (realMomentum v) + p 0 * p 1 *
      ((quadraticTerm κ (realMomentum w) - quadraticTerm κ (realMomentum u)) -
        quadraticTerm κ (realMomentum v)) = _
  norm_num [hu, hv, hw, momentumSquare, Fin.sum_univ_two]

theorem waveSymbol_quartic {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {p : Fin 2 → ℂ} (hp : ‖p‖ ≤ F.rate / 4) :
    ‖waveSymbol κ p - momentumSquare p‖ ≤
      (24 / (F.rate / 4) ^ 4) * F.upper * ‖p‖ ^ 4 := by
  simpa only [waveSymbol_zero hκ, sub_zero, quadratic_match hκ] using quadratic_remainder hκ hp

theorem waveSymbol_tilt {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Fin 2 → ℝ) {v : Fin 2 → ℂ} (hv : ‖v‖ ≤ F.rate / 8) :
    ‖waveSymbol κ (realMomentum x + v) - waveSymbol κ (realMomentum x)‖ ≤
      8 * F.upper / F.rate * ‖v‖ := by
  have hU : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have hr := F.rate_pos
  have h := (Bg.StripCauchy.proof (F.rate / 2) (F.rate / 4) F.upper
    (by linarith) hU (waveSymbol κ) (waveSymbol_of_sums hr hκ.decay).1.2.1
    (waveSymbol_of_sums hr hκ.decay).1.2.2 (realMomentum x) (by
      intro i
      simpa using show 0 < F.rate / 4 by positivity) v).2 (by
        linarith) 1
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, zero_smul, add_zero, pow_one] at h
  refine h.trans_eq ?_
  have he : F.rate / 2 - F.rate / 4 = F.rate / 4 := by ring
  rw [he]
  ring

end SigmaModel.FreeStep
