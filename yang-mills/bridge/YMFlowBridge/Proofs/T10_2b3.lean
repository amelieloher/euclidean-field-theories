import YMFlowBridge.Statements.Hessian
import YMFlowBridge.Statements.Group
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Proof of T10.2b3

Freezing each slot phase gives the curl Gram matrix. A first moment of the
path budgets bounds the error after the two curl factors.
-/

noncomputable section

namespace Bridge.T10_2b3

open scoped ComplexConjugate

open YMFlow YM YM.RG YM.RG.Supply YM.Lattice

private def phase (k : Dir → ℝ) (x : Pt ℤ) : ℂ :=
  Complex.exp (Complex.I * ((∑ a, k a * (x a : ℝ) : ℝ) : ℂ))

private theorem phase_add (k : Dir → ℝ) (x y : Pt ℤ) :
    phase k (x + y) = phase k x * phase k y := by
  simp only [phase, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

private theorem phase_unit (k : Dir → ℝ) (a : Dir) :
    phase k (unit a) = Complex.exp (Complex.I * k a) := by
  classical
  simp [phase, unit, Pi.single_apply, Finset.sum_ite_eq']

private theorem exp_diff (t : ℝ) : ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have h : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
  linarith

private theorem phase_diff (k : Dir → ℝ) (x : Pt ℤ) (L : ℝ)
    (hx : ∀ a, |(x a : ℝ)| ≤ L) : ‖phase k x - 1‖ ≤ 4 * ‖k‖ * L := by
  refine (exp_diff _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Dir, ‖k‖ * L := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (Real.norm_eq_abs (k a) ▸ norm_le_pi_norm k a)
        (hx a) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Dir, mul_assoc]

private theorem offset_bound (a : Slot) (j : Dir) : |(a.offset j : ℝ)| ≤ a.length := by
  have step_bound (d : Step) : |((d.vec : Pt ℤ) j : ℝ)| ≤ 1 := by
    rcases d with ⟨i, neg⟩
    cases neg <;> by_cases h : j = i <;> simp [Step.vec, step, h]
  have walk_bound (w : Walk) (x : Pt ℤ) :
      |((YM.Lattice.stop x w j : ℤ) : ℝ)| ≤ |(x j : ℝ)| + w.length := by
    induction w generalizing x with
    | nil => simp [YM.Lattice.stop]
    | cons d w ih =>
      rw [YM.Lattice.stop, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h := ih (x + d.vec)
      rw [Pi.add_apply, Int.cast_add] at h
      linarith only [h, abs_add_le (x j : ℝ) ((d.vec : Pt ℤ) j : ℝ), step_bound d]
  have h := walk_bound a.walk 0
  simp only [Pi.zero_apply, Int.cast_zero, abs_zero, zero_add] at h
  exact h.trans (by simp [Slot.length])

private def amplitude (k : Dir → ℝ) (z : Dir → ℂ) (q : PlaqAxes) : ℂ :=
  hvec k q.val.1 * z q.val.2 - hvec k q.val.2 * z q.val.1

private theorem curl_wave (k : Dir → ℝ) (z : Dir → ℂ) (x : Pt ℤ) (q : PlaqAxes) :
    curl (planeWave k z) (x, q) = phase k x * amplitude k z q := by
  have hw (y : Pt ℤ) (a : Dir) : planeWave k z (y, a) = phase k y * z a := by
    simp [planeWave, phase, Complex.ofReal_sum]
  simp only [curl, hw, phase_add, phase_unit, amplitude, hvec]
  ring

private def freq (σ : SignedPerm) (k : Dir → ℝ) (a : Dir) : ℝ :=
  if σ.2 (σ.1 a) then -k (σ.1 a) else k (σ.1 a)

private def factor (σ : SignedPerm) (k : Dir → ℝ) (a : Dir) : ℂ :=
  if σ.2 (σ.1 a) then -Complex.exp (-(Complex.I * k (σ.1 a))) else 1

private theorem pull_wave (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) :
    pullLin σ (planeWave k z) =
      planeWave (freq σ k) (fun a => factor σ k a * z (σ.1 a)) := by
  have hw (l : Dir → ℝ) (v : Dir → ℂ) (x : Pt ℤ) (a : Dir) :
      planeWave l v (x, a) = phase l x * v a := by
    simp [planeWave, phase, Complex.ofReal_sum]
  have hp (x : Pt ℤ) : phase k (σ.toSym.apply x) = phase (freq σ k) x := by
    unfold phase
    congr 2
    rw [← Equiv.sum_comp σ.1 (fun a => k a * (σ.toSym.apply x a : ℝ))]
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro a _
    cases h : σ.2 (σ.1 a) <;>
      simp [SignedPerm.toSym, Sym.apply, Sym.sgn, freq, h]
  have hn (a : Dir) : phase k (-unit a) = Complex.exp (-(Complex.I * k a)) := by
    have hh : phase k (-unit a) = (phase k (unit a))⁻¹ := by
      simp [phase, mul_neg, Finset.sum_neg_distrib, Complex.exp_neg]
    rw [hh, phase_unit, Complex.exp_neg]
  funext e
  rcases e with ⟨x, a⟩
  cases h : σ.2 (σ.1 a)
  · simp [pullLin, Sym.applyLink, SignedPerm.toSym, h, hw, ← hp, factor]
  · simp only [pullLin, Sym.applyLink, show σ.toSym.perm = σ.1 from rfl,
      show σ.toSym.flip = σ.2 from rfl, h, if_true, Bool.false_eq_true,
      if_false, hw, factor]
    rw [sub_eq_add_neg, phase_add, hn, hp]
    ring

private theorem factor_norm (σ : SignedPerm) (k : Dir → ℝ) (a : Dir) :
    ‖factor σ k a‖ = 1 := by
  cases h : σ.2 (σ.1 a) <;>
    simp [factor, h, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]

private theorem factor_hvec (σ : SignedPerm) (k : Dir → ℝ) (a : Dir) :
    hvec (freq σ k) a = factor σ k a * hvec k (σ.1 a) := by
  cases h : σ.2 (σ.1 a)
  · simp [freq, factor, hvec, h]
  · simp only [freq, factor, hvec, h, if_true, Complex.ofReal_neg, mul_neg]
    rw [neg_mul, mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    ring

private theorem gram (h z v : Dir → ℂ) :
    (∑ q : PlaqAxes, star (h q.val.1 * z q.val.2 - h q.val.2 * z q.val.1) *
        (h q.val.1 * v q.val.2 - h q.val.2 * v q.val.1)) =
      (∑ a, star (h a) * h a) * (∑ a, star (z a) * v a) -
        (∑ a, star (z a) * h a) * (∑ a, star (h a) * v a) := by
  have orientations : (Finset.univ : Finset PlaqAxes) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [orientations]
  simp [Fin.sum_univ_four, Fin.isValue]
  ring

private theorem gram_pull (σ : SignedPerm) (k : Dir → ℝ) (i j : Dir) :
    (∑ q : PlaqAxes,
      star (amplitude (freq σ k) (fun a => factor σ k a * (Pi.single i 1 : Dir → ℂ) (σ.1 a)) q) *
        amplitude (freq σ k) (fun a => factor σ k a * (Pi.single j 1 : Dir → ℂ) (σ.1 a)) q) =
      symbolK0 k i j := by
  classical
  have cancel (a : Dir) (x y : ℂ) :
      star (factor σ k a * x) * (factor σ k a * y) = star x * y := by
    have hu : star (factor σ k a) * factor σ k a = 1 := by
      change conj (factor σ k a) * factor σ k a = 1
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, factor_norm]
      norm_num
    calc
      _ = (star (factor σ k a) * factor σ k a) * (star x * y) := by rw [star_mul]; ring
      _ = _ := by rw [hu, one_mul]
  unfold amplitude
  rw [gram (hvec (freq σ k)) (fun a => factor σ k a * (Pi.single i 1 : Dir → ℂ) (σ.1 a))
    (fun a => factor σ k a * (Pi.single j 1 : Dir → ℂ) (σ.1 a))]
  simp only [factor_hvec, cancel]
  let z : Dir → ℂ := Pi.single i 1
  let v : Dir → ℂ := Pi.single j 1
  rw [Equiv.sum_comp σ.1 (fun a => star (hvec k a) * hvec k a),
    Equiv.sum_comp σ.1 (fun a => star (z a) * v a),
    Equiv.sum_comp σ.1 (fun a => star (z a) * hvec k a),
    Equiv.sum_comp σ.1 (fun a => star (hvec k a) * v a)]
  have hs : (∑ a, star (hvec k a) * hvec k a) = (hsq k : ℂ) := by
    simp only [hsq, Complex.ofReal_sum]
    congr 1
    funext a
    change conj (hvec k a) * hvec k a = _
    rw [mul_comm, Complex.mul_conj]
  rw [hs]
  by_cases hij : i = j <;>
    simp [z, v, hij, eq_comm (a := j), Pi.single_apply, apply_ite, ite_mul, symbolK0,
      Matrix.vecMulVec_apply, Matrix.smul_apply]

private theorem amplitude_bound (k : Dir → ℝ) (z : Dir → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1)
    (q : PlaqAxes) : ‖amplitude k z q‖ ≤ 2 * ‖k‖ := by
  have hh (a : Dir) : ‖hvec k a‖ ≤ ‖k‖ :=
    (exp_diff (k a)).trans (Real.norm_eq_abs (k a) ▸ norm_le_pi_norm k a)
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul]
  have hb (a b : Dir) : ‖hvec k a‖ * ‖z b‖ ≤ ‖k‖ :=
    (mul_le_mul (hh a) (hz b) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  linarith only [hb q.val.1 q.val.2, hb q.val.2 q.val.1]

private theorem phase_norm (k : Dir → ℝ) (x : Pt ℤ) : ‖phase k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem slot_wave (k : Dir → ℝ) (z : Dir → ℂ) (a : Slot) :
    slotCurl a (planeWave k z) = phase k a.offset * amplitude k z a.plaq :=
  curl_wave k z a.offset a.plaq

private theorem slot_error (k : Dir → ℝ) (z : Dir → ℂ) (a : Slot) (D : ℝ)
    (hD : ‖amplitude k z a.plaq‖ ≤ D) :
    ‖slotCurl a (planeWave k z) - amplitude k z a.plaq‖ ≤
      (4 * ‖k‖ * D) * a.length := by
  rw [slot_wave, show phase k a.offset * amplitude k z a.plaq - amplitude k z a.plaq =
    (phase k a.offset - 1) * amplitude k z a.plaq by ring, norm_mul]
  calc
    _ ≤ (4 * ‖k‖ * a.length) * D :=
      mul_le_mul (phase_diff k a.offset a.length (offset_bound a)) hD (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem slot_world (k : Dir → ℝ) (z : Dir → ℂ) (a : Slot) :
    ‖slotCurl a (planeWave k z)‖ = ‖amplitude k z a.plaq‖ := by
  rw [slot_wave, norm_mul, phase_norm, one_mul]

private theorem weighted_length (σ : ℝ) (hσ : 0 < σ) (l : ℕ) :
    (l : ℝ) ≤ σ⁻¹ * Real.exp (σ * l) := by
  have h := Real.add_one_le_exp (σ * l)
  have hc : σ * l ≤ Real.exp (σ * l) := by linarith
  calc
    _ = σ⁻¹ * (σ * l) := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hσ.le)

private theorem tsum_bound {f : ℕ → ℂ} {g : ℕ → ℝ} {M : ℝ}
    (hg : Summable g) (hM : ∑' a, g a ≤ M) (hf : ∀ a, ‖f a‖ ≤ g a) :
    Summable f ∧ ‖∑' a, f a‖ ≤ M := by
  have hs : Summable fun a => ‖f a‖ := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg).trans hM)⟩

private def frozenRow {Gg : Gauge} (R : PathData Gg) (q : PlaqAxes) (D : PlaqAxes → ℂ) :
    ℂ := ∑ a : PlaqAxes, (R.symbol0 q a : ℂ) * D a

private theorem row_frozen {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (q : PlaqAxes) (D : PlaqAxes → ℂ) :
    Summable (fun n => ((R.row q n).1 : ℂ) * D (R.row q n).2.plaq) ∧
      (∑' n, ((R.row q n).1 : ℂ) * D (R.row q n).2.plaq) = frozenRow R q D := by
  classical
  have hs (a : PlaqAxes) : Summable fun n =>
      ((if (R.row q n).2.plaq = a then (R.row q n).1 else 0 : ℝ) : ℂ) * D a :=
    (Complex.summable_ofReal.mpr (h.symTerms q a)).mul_right _
  have he (n : ℕ) : ((R.row q n).1 : ℂ) * D (R.row q n).2.plaq =
      ∑ a : PlaqAxes, ((if (R.row q n).2.plaq = a then (R.row q n).1 else 0 : ℝ) : ℂ) * D a := by
    simp [apply_ite, ite_mul]
  simp_rw [he]
  refine ⟨summable_sum (fun a _ => hs a), ?_⟩
  rw [Summable.tsum_finsetSum (fun a _ => hs a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [tsum_mul_right]
  congr 1
  exact (Complex.ofReal_tsum _).symm

private theorem row_estimates {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (k : Dir → ℝ) (z : Dir → ℂ) (q : PlaqAxes) {D : ℝ}
    (hD : 0 ≤ D) (hz : ∀ a, ‖amplitude k z a‖ ≤ D) :
    ‖rowCurl R q (planeWave k z)‖ ≤ K * D ∧
    ‖frozenRow R q (amplitude k z)‖ ≤ K * D ∧
    ‖rowCurl R q (planeWave k z) - frozenRow R q (amplitude k z)‖ ≤
      (4 * ‖k‖ * D * σ⁻¹) * K := by
  let g (n : ℕ) := |(R.row q n).1| * Real.exp (σ * (R.row q n).2.length)
  obtain ⟨_, hg, hK⟩ := h.rows q
  have major (n : ℕ) : |(R.row q n).1| ≤ g n :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg h.width.le (Nat.cast_nonneg _)))
  obtain ⟨hw, hwB⟩ := tsum_bound (M := K * D) (hg.mul_right D)
    (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hK hD)
    (f := fun n => ((R.row q n).1 : ℂ) * slotCurl (R.row q n).2 (planeWave k z))
    (fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, slot_world]
      exact mul_le_mul (major n) (hz _) (norm_nonneg _) (by positivity))
  obtain ⟨hf, he⟩ := row_frozen h q (amplitude k z)
  refine ⟨hwB, ?_, ?_⟩
  · rw [← he]
    exact (tsum_bound (M := K * D) (hg.mul_right D)
      (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hK hD)
      (fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (major n) (hz _) (norm_nonneg _) (by positivity))).2
  · unfold rowCurl
    rw [← he, ← hw.tsum_sub hf]
    apply (tsum_bound (M := (4 * ‖k‖ * D * σ⁻¹) * K) (hg.mul_left (4 * ‖k‖ * D * σ⁻¹)) ?_ ?_).2
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hK (by have := h.width; positivity)
    · intro n
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |(R.row q n).1| * ((4 * ‖k‖ * D) * (R.row q n).2.length) :=
          mul_le_mul_of_nonneg_left (slot_error k z _ D (hz _)) (abs_nonneg _)
        _ ≤ |(R.row q n).1| * ((4 * ‖k‖ * D) *
              (σ⁻¹ * Real.exp (σ * (R.row q n).2.length))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (weighted_length σ h.width _) (by positivity)) (abs_nonneg _)
        _ = _ := by ring

private theorem pairing_error (a b x y : ℂ) :
    ‖star a * b - star x * y‖ ≤ ‖a - x‖ * ‖b‖ + ‖x‖ * ‖b - y‖ := by
  rw [show star a * b - star x * y = star (a - x) * b + star x * (b - y) by
    rw [star_sub]; ring]
  simpa only [norm_mul, norm_star] using norm_add_le (star (a - x) * b) (star x * (b - y))

private theorem frozen_metric {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (A B : PlaqAxes → ℂ) :
    (c.direct : ℂ) * (∑ q, star (A q) * B q) +
      (∑ q, star (frozenRow R q A) * frozenRow R q B) = ∑ q, star (A q) * B q := by
  classical
  let δ (a b : PlaqAxes) : ℂ := if a = b then 1 else 0
  have hd : (∑ a, ∑ b, δ a b * (star (A a) * B b)) = ∑ a, star (A a) * B a := by
    simp [δ, ite_mul]
  have hm (a b : PlaqAxes) :
      (c.direct : ℂ) * δ a b + ∑ q, (R.symbol0 q a : ℂ) * (R.symbol0 q b : ℂ) = δ a b := by
    have hc := congrArg Complex.ofReal (h.metric a b)
    by_cases hab : a = b <;> simpa [hab, δ, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul] using hc
  have hr : (∑ q, star (frozenRow R q A) * frozenRow R q B) =
      ∑ a, ∑ b, (∑ q, (R.symbol0 q a : ℂ) * (R.symbol0 q b : ℂ)) * (star (A a) * B b) := by
    simp only [frozenRow, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    simp_rw [show ∀ q : PlaqAxes,
      (∑ b : PlaqAxes, ∑ a : PlaqAxes,
        (conj (A a) * (R.symbol0 q a : ℂ)) * ((R.symbol0 q b : ℂ) * B b)) =
      ∑ a : PlaqAxes, ∑ b : PlaqAxes,
        (conj (A a) * (R.symbol0 q a : ℂ)) * ((R.symbol0 q b : ℂ) * B b) from
      fun _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hr, ← hd]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, ← add_mul, hm]

private def loopPair (L : Fin 2 → PlaqAxes) (A B : PlaqAxes → ℂ) : ℂ :=
  star (A (L 0)) * B (L 1) + star (A (L 1)) * B (L 0)

private theorem frozen_loop {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (A B : PlaqAxes → ℂ) :
    Summable (fun n => (loopTrace R n : ℂ) * loopPair (fun i => ((R.loop n).leg i).plaq) A B) ∧
      (∑' n, (loopTrace R n : ℂ) * loopPair (fun i => ((R.loop n).leg i).plaq) A B) = 0 := by
  classical
  let f (L : Fin 2 → PlaqAxes) (j : Gg.ColorIndex) (n : ℕ) :=
    (R.loop_coeff L (fun _ => j) n : ℂ) * loopPair L A B
  have hs (L) (j) : Summable (f L j) :=
    (Complex.summable_ofReal.mpr (h.loopTerms L (fun _ => j)).1).mul_right _
  have hz (L) (j) : ∑' n, f L j n = 0 := by
    dsimp only [f]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, (h.loop_normal L (fun _ => j)).1]
    simp
  have he (n : ℕ) : (loopTrace R n : ℂ) * loopPair (fun i => ((R.loop n).leg i).plaq) A B =
      ∑ L : Fin 2 → PlaqAxes, ∑ j : Gg.ColorIndex, f L j n := by
    simp only [f, PathData.loop_coeff, apply_ite Complex.ofReal, Complex.ofReal_zero,
      ite_mul, zero_mul, Finset.sum_ite_irrel]
    simp [loopTrace, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [he]
  have hL (L) : Summable fun n => ∑ j, f L j n := summable_sum (fun j _ => hs L j)
  refine ⟨summable_sum (fun L _ => hL L), ?_⟩
  rw [Summable.tsum_finsetSum (fun L _ => hL L)]
  simp_rw [Summable.tsum_finsetSum (fun j _ => hs _ j), hz, Finset.sum_const_zero]

private theorem trace_bound {Gg : Gauge} (R : PathData Gg) (n : ℕ) :
    ‖(loopTrace R n : ℂ)‖ ≤ (Fintype.card Gg.ColorIndex : ℝ) * (R.loop n).magnitude := by
  rw [Complex.norm_real, Real.norm_eq_abs, loopTrace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Gg.ColorIndex, (R.loop n).magnitude := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.single_le_sum (f := fun b => |(R.loop n).coeff b|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (fun _ => j))
    _ = _ := by simp

private def actualLoop {Gg : Gauge} (R : PathData Gg) (U V : Link ℤ → ℂ) (n : ℕ) : ℂ :=
  (loopTrace R n : ℂ) *
    (star (slotCurl ((R.loop n).leg 0) U) * slotCurl ((R.loop n).leg 1) V +
      star (slotCurl ((R.loop n).leg 1) U) * slotCurl ((R.loop n).leg 0) V)

private theorem loop_estimate {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (k : Dir → ℝ) (z v : Dir → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hz : ∀ a, ‖amplitude k z a‖ ≤ D) (hv : ∀ a, ‖amplitude k v a‖ ≤ D) :
    ‖∑' n, actualLoop R (planeWave k z) (planeWave k v) n‖ ≤
      (Fintype.card Gg.ColorIndex : ℝ) * (8 * ‖k‖ * D ^ 2 * σ⁻¹) * Λ := by
  let frozen (n : ℕ) := (loopTrace R n : ℂ) *
      loopPair (fun i => ((R.loop n).leg i).plaq) (amplitude k z) (amplitude k v)
  obtain ⟨hs, hzsum⟩ := frozen_loop h (amplitude k z) (amplitude k v)
  have he (a b : Slot) :
      ‖star (slotCurl a (planeWave k z)) * slotCurl b (planeWave k v) -
        star (amplitude k z a.plaq) * amplitude k v b.plaq‖ ≤
        (4 * ‖k‖ * D ^ 2) * (a.length + b.length : ℝ) := by
    refine (pairing_error ..).trans ?_
    rw [slot_world]
    calc
      _ ≤ ((4 * ‖k‖ * D) * a.length) * D + D * ((4 * ‖k‖ * D) * b.length) :=
        add_le_add
          (mul_le_mul (slot_error k z a D (hz _)) (hv _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hz _) (slot_error k v b D (hv _)) (norm_nonneg _) hD)
      _ = _ := by ring
  let M := (Fintype.card Gg.ColorIndex : ℝ) * (8 * ‖k‖ * D ^ 2 * σ⁻¹)
  obtain ⟨_, hb, hΛ⟩ := h.two
  have hM : 0 ≤ M := by have := h.width; dsimp [M]; positivity
  have hb' (n : ℕ) :
      ‖actualLoop R (planeWave k z) (planeWave k v) n - frozen n‖ ≤ M * (R.loop n).budget σ := by
    dsimp only [actualLoop, frozen, loopPair]
    rw [← mul_sub, norm_mul, add_sub_add_comm]
    have hl : (R.loop n).length = ((R.loop n).leg 0).length + ((R.loop n).leg 1).length := by
      simp [Atom.length, Fin.sum_univ_two]
    have hh := add_le_add (he ((R.loop n).leg 0) ((R.loop n).leg 1))
      (he ((R.loop n).leg 1) ((R.loop n).leg 0))
    have hh' := (norm_add_le _ _).trans hh
    rw [← Nat.cast_add, ← hl, add_comm (((R.loop n).leg 1).length : ℝ), ← Nat.cast_add, ← hl] at hh'
    refine (mul_le_mul (trace_bound R n) hh' (norm_nonneg _) (by unfold Atom.magnitude; positivity)).trans ?_
    calc
      _ = ((Fintype.card Gg.ColorIndex : ℝ) * (R.loop n).magnitude) *
          ((8 * ‖k‖ * D ^ 2) * (R.loop n).length) := by ring
      _ ≤ ((Fintype.card Gg.ColorIndex : ℝ) * (R.loop n).magnitude) *
          ((8 * ‖k‖ * D ^ 2) * (σ⁻¹ * Real.exp (σ * (R.loop n).length))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (weighted_length σ h.width _) (by positivity)) (by unfold Atom.magnitude; positivity)
      _ = _ := by unfold M Atom.budget; ring
  obtain ⟨hd, hdB⟩ := tsum_bound (M := M * Λ) (hb.mul_left M)
    (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hΛ hM) hb'
  have ha : Summable (actualLoop R (planeWave k z) (planeWave k v)) := by
    have hs' : Summable frozen := hs
    simpa only [sub_add_cancel] using hd.add hs'
  rw [ha.tsum_sub hs, show ∑' n, frozen n = 0 from hzsum, sub_zero] at hdB
  exact hdB

private def errorConstant (Gg : Gauge) (σ K : ℝ) : ℝ :=
  (Fintype.card PlaqAxes : ℝ) * (32 * σ⁻¹ * K ^ 2) +
    (Fintype.card Gg.ColorIndex : ℝ) * (32 * σ⁻¹)

private theorem row_pair_estimate {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ : ℝ}
    (h : R.Bounds c σ K Λ) (k : Dir → ℝ) (z v : Dir → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ a, ‖amplitude k z a‖ ≤ 2 * r) (hv : ∀ a, ‖amplitude k v a‖ ≤ 2 * r)
    (hk : ‖k‖ ≤ r) (q : PlaqAxes) :
    ‖star (rowCurl R q (planeWave k z)) * rowCurl R q (planeWave k v) -
      star (frozenRow R q (amplitude k z)) * frozenRow R q (amplitude k v)‖ ≤
      (32 * σ⁻¹ * K ^ 2) * r ^ 3 := by
  obtain ⟨_, hzF, hzE⟩ := row_estimates h k z q (show 0 ≤ 2 * r by positivity) hz
  obtain ⟨hvW, _, hvE⟩ := row_estimates h k v q (show 0 ≤ 2 * r by positivity) hv
  have hh : 0 ≤ K * (2 * r) := (norm_nonneg _).trans hzF
  have hK : 0 ≤ K := by
    obtain ⟨hg, hs, hsum⟩ := h.rows q
    exact (tsum_nonneg hg).trans hsum
  have hσ := h.width
  have hb : 4 * ‖k‖ * (2 * r) * σ⁻¹ * K ≤ 4 * r * (2 * r) * σ⁻¹ * K := by gcongr
  refine (pairing_error ..).trans ?_
  calc
    _ ≤ (4 * r * (2 * r) * σ⁻¹ * K) * (K * (2 * r)) +
        (K * (2 * r)) * (4 * r * (2 * r) * σ⁻¹ * K) :=
      add_le_add (mul_le_mul (hzE.trans hb) hvW (norm_nonneg _) (by positivity))
        (mul_le_mul hzF (hvE.trans hb) (norm_nonneg _) hh)
    _ = _ := by ring

private theorem normalized_loop {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ α : ℝ}
    (h : R.Bounds c σ K Λ) (hα : 0 < α) (hΛ : Λ ≤ α)
    (k : Dir → ℝ) (z v : Dir → ℂ) (r : ℝ) (hr : 0 ≤ r) (hk : ‖k‖ ≤ r)
    (hz : ∀ a, ‖amplitude k z a‖ ≤ 2 * r) (hv : ∀ a, ‖amplitude k v a‖ ≤ 2 * r) :
    ‖((α⁻¹ * (Fintype.card Gg.ColorIndex : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑' n, actualLoop R (planeWave k z) (planeWave k v) n‖ ≤
      (Fintype.card Gg.ColorIndex : ℝ) * (32 * σ⁻¹) * r ^ 3 := by
  let d : ℝ := Fintype.card Gg.ColorIndex
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hd' : d⁻¹ ≤ 1 := by
    cases hc : Fintype.card Gg.ColorIndex with
    | zero => simp [d, hc]
    | succ m =>
      have : (1 : ℝ) ≤ d := by dsimp [d]; rw [hc, Nat.cast_succ]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact inv_le_one_of_one_le₀ this
  have hσ := h.width
  have hE := loop_estimate h k z v (show 0 ≤ 2 * r by positivity) hz hv
  change _ ≤ d * (8 * ‖k‖ * (2 * r) ^ 2 * σ⁻¹) * Λ at hE
  have hb : 0 ≤ Λ := by
    obtain ⟨hg, _, ht⟩ := h.two
    exact (tsum_nonneg hg).trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ α⁻¹ * (d * (8 * ‖k‖ * (2 * r) ^ 2 * σ⁻¹) * Λ) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq (mul_one _))
        hE (norm_nonneg _) (by positivity)
    _ ≤ α⁻¹ * (d * (8 * r * (2 * r) ^ 2 * σ⁻¹) * α) := by gcongr
    _ = _ := by field_simp; ring

private theorem sesq_estimate {Gg : Gauge} {R : PathData Gg} {c : Clip} {σ K Λ α : ℝ}
    (h : R.Bounds c σ K Λ) (hα : 0 < α) (hΛ : Λ ≤ α)
    (σp : SignedPerm) (k : Dir → ℝ) (i j : Dir) :
    ‖wSesq R c α (pullLin σp (planeWave k (Pi.single i 1)))
        (pullLin σp (planeWave k (Pi.single j 1))) - symbolK0 k i j‖ ≤
      errorConstant Gg σ K * ‖k‖ ^ 3 := by
  classical
  let r := ‖k‖
  let l := freq σp k
  let z (a : Dir) := factor σp k a * (Pi.single i 1 : Dir → ℂ) (σp.1 a)
  let v (a : Dir) := factor σp k a * (Pi.single j 1 : Dir → ℂ) (σp.1 a)
  have hl : ‖l‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonempty _).2
    intro a
    cases he : σp.2 (σp.1 a) <;> simpa [l, freq, he] using norm_le_pi_norm k (σp.1 a)
  have hzv (b a : Dir) : ‖factor σp k a * (Pi.single b 1 : Dir → ℂ) (σp.1 a)‖ ≤ 1 := by
    rw [norm_mul, factor_norm, one_mul, Pi.single_apply]
    split <;> simp
  have hz (a) : ‖amplitude l z a‖ ≤ 2 * r :=
    (amplitude_bound l z (hzv i) a).trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hv (a) : ‖amplitude l v a‖ ≤ 2 * r :=
    (amplitude_bound l v (hzv j) a).trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hc : ∀ (a : Dir → ℂ) q, curl (planeWave l a) (0, q) = amplitude l a q := by
    intro a q
    rw [curl_wave]
    simp [phase]
  have hm := (frozen_metric h (amplitude l z) (amplitude l v)).trans (gram_pull σp k i j)
  rw [pull_wave, pull_wave]
  change ‖wSesq R c α (planeWave l z) (planeWave l v) - symbolK0 k i j‖ ≤ _
  rw [← hm]
  unfold wSesq
  simp only [hc]
  rw [show ∀ (a b e f : ℂ), a + b + e - (a + f) = (b - f) + e from fun _ _ _ _ => by ring,
    ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add
    (b := ∑ _ : PlaqAxes, (32 * σ⁻¹ * K ^ 2) * r ^ 3) ?_
    (normalized_loop h hα hΛ l z v r (norm_nonneg _) hl hz hv)).trans_eq ?_)
  · refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum (fun q _ => row_pair_estimate h l z v r (norm_nonneg _) hz hv hl q)
  · simp [errorConstant, r, mul_assoc, add_mul]

private theorem scale {n : ℕ} {p : Sheet (G n)} {b : Side} (F : HS.PrefixFamily p b)
    {nn v i : ℕ} {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hu : Coarse F nn v i u w)
    (h10 : T10_1.Stmt) {h₁ : ℝ} (h₁12 : 12 ≤ h₁) (hbar : h₁ ≤ F.bar)
    (hdbar : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar) :
    h₁ ≤ (F.levels nn).clock.hatBeta i ∧
      (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧
      u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hi : i ≤ nn := Nat.le_of_lt hu.lt
  have hi' : i + 1 ≤ nn := hu.lt
  have hh : (F.levels nn).clock.hatBeta i = F.bar + i * d := F.hat nn i hi
  have hh' : (F.levels nn).clock.hatBeta (i + 1) = (F.levels nn).clock.hatBeta i + d := by
    change YM.HS.H (F.levels nn) (i + 1) = _
    rw [F.hat nn (i + 1) hi', hh, Nat.cast_add, Nat.cast_one]
    dsimp only [d]
    ring
  have hlog : 0 < Real.log b.val := by
    rw [← F.block nn i hu.lt]
    exact YM.HS.step_pos (F.levels nn) i
  have hd : 0 < d := by
    dsimp only [d]
    rw [YM.HS.SU.slope n]
    positivity
  have hbelow : F.bar ≤ (F.levels nn).clock.hatBeta i := by
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hband := hu.band
  change (F.levels nn).clock.hatBeta (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * (F.levels nn).clock.hatBeta (i + 1) at hband
  rw [hh'] at hband
  have hdrift := hu.relays.drift
  rw [F.block nn i hu.lt] at hdrift
  change |w.beta - u.beta - d| ≤ _ at hdrift
  exact ⟨hbar.trans hbelow, h10.1 _ _ _ _ hd (h₁12.trans (hbar.trans hbelow))
    (hdbar.trans hbelow) hband.1 hband.2 (hdrift.trans (F.drift nn i hu.lt))⟩

theorem proof (n : ℕ) (h10 : T10_1.Stmt) : T10_2b3.Stmt n := by
  intro p _ b
  obtain ⟨_, _, _, _, _, _, hscale⟩ := h10.2
  obtain ⟨h₁, h₁12, hcap⟩ := hscale 1 zero_lt_one
  let P := p.profile p.first
  let d := (G n).slopeConstant * Real.log b.val
  refine ⟨errorConstant (G n) P.width P.paths, max h₁ (3 * d), ?_⟩
  intro C hC F hF nn v i u w hu k
  obtain ⟨hh, hlo, hhi⟩ := scale F hu h10 h₁12
    ((le_max_left _ _).trans hF) ((le_max_right _ _).trans hF)
  have hα : 0 < u.beta := by linarith only [h₁12, hh, hlo]
  have hΛ := (hcap (F.levels nn) i u.beta hh hlo hhi).2.2
  have hb := hu.lives.valid.paths
  rw [F.params nn i (Nat.le_of_lt hu.lt)] at hb
  have hentry (i j : Dir) := fun σp : SignedPerm =>
    sesq_estimate hb hα (by simpa only [one_mul] using hΛ) σp k i j
  unfold mnorm
  apply (pi_norm_le_iff_of_nonempty _).2
  intro a
  apply (pi_norm_le_iff_of_nonempty _).2
  intro j
  let m := Fintype.card SignedPerm
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SignedPerm)
  simp only [Matrix.sub_apply, wMult, Matrix.of_apply]
  change ‖(((m : ℝ)⁻¹ : ℝ) : ℂ) * (∑ σp : SignedPerm,
    wSesq u.path u.clip u.beta (pullLin σp (planeWave k (Pi.single a 1)))
      (pullLin σp (planeWave k (Pi.single j 1)))) - symbolK0 k a j‖ ≤ _
  have hconst : (((m : ℝ)⁻¹ : ℝ) : ℂ) * (∑ _ : SignedPerm, symbolK0 k a j) = symbolK0 k a j := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hm.ne', Complex.ofReal_one, one_mul, m]
  rw [← hconst, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ σp : SignedPerm,
        ‖wSesq u.path u.clip u.beta (pullLin σp (planeWave k (Pi.single a 1)))
          (pullLin σp (planeWave k (Pi.single j 1))) - symbolK0 k a j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _ : SignedPerm, errorConstant (G n) P.width P.paths * ‖k‖ ^ 3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σp _ => hentry a j σp))
        (inv_nonneg.mpr hm.le)
    _ = errorConstant (G n) P.width P.paths * ‖k‖ ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, m,
        inv_mul_cancel₀ hm.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end Bridge.T10_2b3
