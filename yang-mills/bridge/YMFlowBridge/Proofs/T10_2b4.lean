import YMFlowBridge.Statements.Hessian
import YMFlowBridge.Statements.Group
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Proof of T10.2b3

The clip and path budgets compare the pulled plane-wave forms.
-/

noncomputable section

namespace Bridge.T10_2b4

open YMFlow YM YM.RG YM.RG.Supply YM.Lattice YM.Wilson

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
    rw [← Equiv.sum_comp σ.1 (fun j => k j * (σ.toSym.apply x j : ℝ))]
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

private abbrev Orientation := {ij : Dir × Dir // ij.1 < ij.2}

private theorem free_form (k : Dir → ℝ) (z : Dir → ℂ) :
    hform (symbolK0 k) z =
      ∑ q : Orientation, Complex.normSq
        (hvec k q.1.1 * z q.1.2 - hvec k q.1.2 * z q.1.1) := by
  have orientations : (Finset.univ : Finset Orientation) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [orientations]
  unfold hform symbolK0 hsq
  simp [dotProduct, Matrix.mulVec_apply, Matrix.row, Matrix.vecMulVec_apply,
    Matrix.one_apply, Fin.sum_univ_four, Fin.isValue, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring


private theorem factor_normSq (σ : SignedPerm) (k : Dir → ℝ) (i : Dir) :
    Complex.normSq (factor σ k i) = 1 := by
  unfold factor
  split
  · rw [Complex.normSq_neg, ← Complex.sq_norm]
    have h : -(Complex.I * (k (σ.1 i) : ℂ)) = Complex.I * ((-k (σ.1 i) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, Complex.norm_exp_I_mul_ofReal, one_pow]
  · exact Complex.normSq_one

private theorem hvec_freq (σ : SignedPerm) (k : Dir → ℝ) (i : Dir) :
    hvec (freq σ k) i = factor σ k i * hvec k (σ.1 i) := by
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [freq, factor, hvec, h, if_true, Complex.ofReal_neg, mul_neg]
    rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
    ring
  · simp [freq, factor, hvec, h]

private theorem free_form_expanded (k : Dir → ℝ) (z : Dir → ℂ) :
    hform (symbolK0 k) z =
      hsq k * (∑ i, Complex.normSq (z i)) -
        Complex.normSq (∑ i, star (hvec k i) * z i) := by
  unfold hform symbolK0 hsq
  simp [dotProduct, Matrix.mulVec_apply, Matrix.row, Matrix.vecMulVec_apply,
    Matrix.one_apply, Fin.sum_univ_four, Fin.isValue, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem free_form_pull (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) :
    hform (symbolK0 (freq σ k)) (fun i => factor σ k i * z (σ.1 i)) =
      hform (symbolK0 k) z := by
  simp only [free_form_expanded, hsq, hvec_freq, Complex.normSq_mul, factor_normSq, one_mul]
  have h (i : Dir) : star (factor σ k i * hvec k (σ.1 i)) * (factor σ k i * z (σ.1 i)) =
      star (hvec k (σ.1 i)) * z (σ.1 i) := by
    rw [star_mul]
    calc
      _ = (star (factor σ k i) * factor σ k i) * (star (hvec k (σ.1 i)) * z (σ.1 i)) := by ring
      _ = _ := by
        have ht := Complex.mul_conj (factor σ k i)
        change factor σ k i * star (factor σ k i) = _ at ht
        rw [mul_comm (star (factor σ k i)), ht, factor_normSq]
        simp
  simp_rw [h]
  rw [Equiv.sum_comp σ.1 (fun i => Complex.normSq (hvec k i)),
    Equiv.sum_comp σ.1 (fun i => Complex.normSq (z i)),
    Equiv.sum_comp σ.1 (fun i => star (hvec k i) * z i)]

private theorem curl_energy (k : Dir → ℝ) (z : Dir → ℂ) (x : Pt ℤ) :
    ∑ q : PlaqAxes, ‖curl (planeWave k z) (x, q)‖ ^ 2 = hform (symbolK0 k) z := by
  rw [free_form]
  apply Finset.sum_congr rfl
  intro q _
  rw [curl_wave, norm_mul]
  have hp : ‖phase k x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [hp, one_mul, Complex.sq_norm]
  rfl

private theorem curl_pulled_energy (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) (x : Pt ℤ) :
    ∑ q : PlaqAxes, ‖curl (pullLin σ (planeWave k z)) (x, q)‖ ^ 2 =
      hform (symbolK0 k) z := by
  rw [pull_wave, curl_energy, free_form_pull]

private theorem curl_bound (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) (p : Plaq ℤ) :
    ‖curl (pullLin σ (planeWave k z)) p‖ ≤ Real.sqrt (hform (symbolK0 k) z) := by
  apply Real.le_sqrt_of_sq_le
  rw [← curl_pulled_energy σ k z p.1]
  exact Finset.single_le_sum (fun q _ => sq_nonneg ‖curl (pullLin σ (planeWave k z)) (p.1, q)‖) (Finset.mem_univ p.2)

private theorem tsum_bound {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have hn := hg.of_nonneg_of_le (fun i => norm_nonneg (f i)) h
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hg)

variable {Gg : Gauge}

private theorem row_mass (R : PathData Gg) {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (q : PlaqAxes) :
    Summable (fun i => |(R.row q i).1|) ∧ (∑' i, |(R.row q i).1|) ≤ P := by
  obtain ⟨_, hs, ht⟩ := hb.rows q
  have h (i : ℕ) : |(R.row q i).1| ≤ |(R.row q i).1| * Real.exp (δ * (R.row q i).2.length) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity [hb.width]))
  have hsum := hs.of_nonneg_of_le (fun i => abs_nonneg (R.row q i).1) h
  exact ⟨hsum, (hsum.tsum_le_tsum h hs).trans ht⟩

private theorem loop_mass (R : PathData Gg) {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) :
    Summable (fun i => (R.loop i).magnitude) ∧ (∑' i, (R.loop i).magnitude) ≤ L := by
  obtain ⟨_, hs, ht⟩ := hb.two
  have hn (i : ℕ) : 0 ≤ (R.loop i).magnitude := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h (i : ℕ) : (R.loop i).magnitude ≤ (R.loop i).budget δ :=
    le_mul_of_one_le_right (hn i) (Real.one_le_exp (by positivity [hb.width]))
  have hsum := hs.of_nonneg_of_le hn h
  exact ⟨hsum, (hsum.tsum_le_tsum h hs).trans ht⟩

private theorem trace_bound (R : PathData Gg) (i : ℕ) :
    |loopTrace R i| ≤ Fintype.card Gg.ColorIndex * (R.loop i).magnitude := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Gg.ColorIndex, (R.loop i).magnitude := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.single_le_sum (fun b _ => abs_nonneg ((R.loop i).coeff b))
        (Finset.mem_univ (fun _ => j))
    _ = _ := by simp

private theorem row_summable {R : PathData Gg} {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (q : PlaqAxes) (A : Link ℤ → ℂ) {t : ℝ}
    (hA : ∀ a : Slot, ‖slotCurl a A‖ ≤ t) :
    Summable (fun i => ((R.row q i).1 : ℂ) * slotCurl (R.row q i).2 A) := by
  apply Summable.of_norm_bounded ((row_mass R hb q).1.mul_right t)
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)

private def loopTerm (R : PathData Gg) (A B : Link ℤ → ℂ) (i : ℕ) : ℂ :=
  (loopTrace R i : ℂ) *
    (star (slotCurl ((R.loop i).leg 0) A) * slotCurl ((R.loop i).leg 1) B +
      star (slotCurl ((R.loop i).leg 1) A) * slotCurl ((R.loop i).leg 0) B)

private theorem loop_term_bound (R : PathData Gg) (A B : Link ℤ → ℂ) {t u : ℝ}
    (hA : ∀ a : Slot, ‖slotCurl a A‖ ≤ t) (hB : ∀ a : Slot, ‖slotCurl a B‖ ≤ u) (i : ℕ) :
    ‖loopTerm R A B i‖ ≤ (R.loop i).magnitude * (Fintype.card Gg.ColorIndex * (2 * (t * u))) := by
  have hp (a b : Slot) : ‖star (slotCurl a A) * slotCurl b B‖ ≤ t * u := by
    rw [norm_mul, norm_star]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA a))
  have hs := (norm_add_le _ _).trans (add_le_add (hp ((R.loop i).leg 0) ((R.loop i).leg 1))
    (hp ((R.loop i).leg 1) ((R.loop i).leg 0)))
  rw [loopTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (Fintype.card Gg.ColorIndex * (R.loop i).magnitude) * (t * u + t * u) :=
      mul_le_mul (trace_bound R i) hs (norm_nonneg _) ((abs_nonneg _).trans (trace_bound R i))
    _ = _ := by ring

private def basisWave (σ : SignedPerm) (k : Dir → ℝ) (i : Dir) :=
  pullLin σ (planeWave k (Pi.single i 1))

private theorem wave_expand (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) (e : Link ℤ) :
    pullLin σ (planeWave k z) e = ∑ i, z i * basisWave σ k i e := by
  classical
  unfold basisWave pullLin
  split <;> simp [planeWave, Pi.single_apply, mul_ite, mul_neg, mul_comm]

private theorem curl_expand (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) (p : Plaq ℤ) :
    curl (pullLin σ (planeWave k z)) p = ∑ i, z i * curl (basisWave σ k i) p := by
  simp only [curl, wave_expand, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem row_expand {R : PathData Gg} {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) (q : PlaqAxes) :
    rowCurl R q (pullLin σ (planeWave k z)) = ∑ i, z i * rowCurl R q (basisWave σ k i) := by
  simp only [rowCurl, slotCurl]
  simp_rw [curl_expand, Finset.mul_sum, mul_left_comm ((R.row q _).1 : ℂ), ← tsum_mul_left]
  rw [Summable.tsum_finsetSum]
  intro i _
  exact (row_summable hb q (basisWave σ k i)
    (fun a => curl_bound σ k (Pi.single i 1) (a.offset, a.plaq))).mul_left _

private def contract (z : Dir → ℂ) (M : Dir → Dir → ℂ) : ℂ :=
  ∑ i, ∑ j, (star (z i) * z j) * M i j

private theorem contract_pair (z a b : Dir → ℂ) :
    contract z (fun i j => star (a i) * b j) =
      star (∑ i, z i * a i) * (∑ j, z j * b j) := by
  rw [star_sum, Finset.sum_mul]
  simp only [contract, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contract_add (z : Dir → ℂ) (M N : Dir → Dir → ℂ) :
    contract z (fun i j => M i j + N i j) = contract z M + contract z N := by
  simp only [contract, mul_add, Finset.sum_add_distrib]

private theorem contract_scale (z : Dir → ℂ) (c : ℂ) (M : Dir → Dir → ℂ) :
    contract z (fun i j => c * M i j) = c * contract z M := by
  simp only [contract, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contract_sum {ι : Type*} [Fintype ι] (z : Dir → ℂ)
    (M : ι → Dir → Dir → ℂ) :
    contract z (fun i j => ∑ q, M q i j) = ∑ q, contract z (M q) := by
  simp only [contract, Finset.mul_sum]
  calc
    _ = ∑ i : Dir, ∑ q : ι, ∑ j : Dir, (star (z i) * z j) * M q i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

private theorem contract_tsum (z : Dir → ℂ) (M : ℕ → Dir → Dir → ℂ)
    (hs : ∀ i j, Summable (fun m => M m i j)) :
    contract z (fun i j => ∑' m, M m i j) = ∑' m, contract z (M m) := by
  have hh (i : Dir) : (∑ j : Dir, ∑' m, (star (z i) * z j) * M m i j) =
      ∑' m, ∑ j : Dir, (star (z i) * z j) * M m i j :=
    (Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => (hs i j).mul_left _)).symm
  simp only [contract, ← tsum_mul_left, hh]
  exact (Summable.tsum_finsetSum (fun i (_ : i ∈ Finset.univ) =>
    (hasSum_sum (fun j (_ : j ∈ Finset.univ) => ((hs i j).mul_left (star (z i) * z j)).hasSum)).summable)).symm


private theorem contract_loop (R : PathData Gg) (σ : SignedPerm) (k : Dir → ℝ)
    (z : Dir → ℂ) (m : ℕ) :
    contract z (fun i j => loopTerm R (basisWave σ k i) (basisWave σ k j) m) =
      loopTerm R (pullLin σ (planeWave k z)) (pullLin σ (planeWave k z)) m := by
  simp only [loopTerm, contract_scale, contract_add, contract_pair, slotCurl, curl_expand]

private theorem contract_sesq {R : PathData Gg} {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (α : ℝ) (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) :
    contract z (fun i j => wSesq R clip α (basisWave σ k i) (basisWave σ k j)) =
      wSesq R clip α (pullLin σ (planeWave k z)) (pullLin σ (planeWave k z)) := by
  have hs (i j : Dir) : Summable (loopTerm R (basisWave σ k i) (basisWave σ k j)) :=
    Summable.of_norm_bounded ((loop_mass R hb).1.mul_right _)
      (loop_term_bound R _ _
        (fun a => curl_bound σ k (Pi.single i 1) (a.offset, a.plaq))
        (fun a => curl_bound σ k (Pi.single j 1) (a.offset, a.plaq)))
  simp only [wSesq, ← loopTerm.eq_1, contract_add, contract_scale, contract_sum, contract_pair,
    ← curl_expand, ← row_expand hb, contract_tsum z _ hs, contract_loop]

private theorem diagonal_mult {R : PathData Gg} {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (α : ℝ) (k : Dir → ℝ) (z : Dir → ℂ) :
    hform (wMult R clip α k) z = (Fintype.card SignedPerm : ℝ)⁻¹ *
      ∑ σ : SignedPerm, (wSesq R clip α (pullLin σ (planeWave k z))
        (pullLin σ (planeWave k z))).re := by
  have hf (M : Matrix Dir Dir ℂ) : hform M z = (contract z (fun i j => M i j)).re := by
    unfold hform contract dotProduct
    congr 1
    simp only [Matrix.mulVec_apply, Matrix.row, dotProduct, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf]
  simp only [wMult, Matrix.of_apply, ← basisWave.eq_1, contract_scale, contract_sum,
    contract_sesq hb, Complex.re_sum, Complex.re_ofReal_mul]

private theorem row_bound {R : PathData Gg} {clip : Clip} {δ P L : ℝ}
    (hb : R.Bounds clip δ P L) (q : PlaqAxes) (A : Link ℤ → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ a : Slot, ‖slotCurl a A‖ ≤ t) :
    ‖rowCurl R q A‖ ≤ P * t := by
  obtain ⟨hs, hP⟩ := row_mass R hb q
  refine (tsum_bound (hs.mul_right t) (fun i => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hP ht

private theorem re_star_mul_self (x : ℂ) : (star x * x).re = ‖x‖ ^ 2 := by
  change ((starRingEnd ℂ) x * x).re = _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem sesq_bounds {R : PathData Gg} {clip : Clip} {δ P L α : ℝ}
    (hb : R.Bounds clip δ P L) (hα : 0 < α) (hL : L ≤ clip.direct / 4 * α)
    (σ : SignedPerm) (k : Dir → ℝ) (z : Dir → ℂ) :
    (clip.direct / 2) * hform (symbolK0 k) z ≤
      (wSesq R clip α (pullLin σ (planeWave k z)) (pullLin σ (planeWave k z))).re ∧
    (wSesq R clip α (pullLin σ (planeWave k z)) (pullLin σ (planeWave k z))).re ≤
      (3 * clip.direct / 2 + Fintype.card PlaqAxes * P ^ 2) * hform (symbolK0 k) z := by
  let A := pullLin σ (planeWave k z)
  let E := hform (symbolK0 k) z
  have he : 0 ≤ E := by
    dsimp only [E]
    rw [← curl_pulled_energy σ k z 0]
    positivity
  let t := Real.sqrt E
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = E := Real.sq_sqrt he
  have hA (a : Slot) : ‖slotCurl a A‖ ≤ t := curl_bound σ k z (a.offset, a.plaq)
  have hr (q : PlaqAxes) : ‖rowCurl R q A‖ ^ 2 ≤ P ^ 2 * E := by
    rw [← ht2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (row_bound hb q A ht hA) 2
  have hrs : (∑ q : PlaqAxes, ‖rowCurl R q A‖ ^ 2) ≤ Fintype.card PlaqAxes * P ^ 2 * E := by
    calc
      _ ≤ ∑ _ : PlaqAxes, P ^ 2 * E := Finset.sum_le_sum fun q _ => hr q
      _ = _ := by simp [mul_assoc]
  obtain ⟨hs, hmass⟩ := loop_mass R hb
  let d : ℝ := Fintype.card Gg.ColorIndex
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hl : ‖∑' i, loopTerm R A A i‖ ≤ L * (d * (2 * E)) := by
    have hh := tsum_bound (hs.mul_right (d * (2 * (t * t)))) (loop_term_bound R A A hA hA)
    rw [tsum_mul_right, ← sq, ht2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hmass (by positivity))
  have hloop : |(∑' i, loopTerm R A A i).re| * (α⁻¹ * d⁻¹) ≤ clip.direct / 2 * E := by
    calc
      _ ≤ (L * (d * (2 * E))) * (α⁻¹ * d⁻¹) :=
        mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hl) (by positivity)
      _ ≤ (clip.direct / 4 * α * (d * (2 * E))) * (α⁻¹ * d⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) (by positivity)
      _ ≤ _ := by
        rcases hd.eq_or_lt with h | h
        · simpa [← h] using mul_nonneg (div_nonneg clip.quadratic_pos.le (by norm_num : (0 : ℝ) ≤ 2)) he
        · field_simp [h.ne', hα.ne']
          ring_nf
          rfl
  change clip.direct / 2 * E ≤ (wSesq R clip α A A).re ∧
    (wSesq R clip α A A).re ≤ (3 * clip.direct / 2 + Fintype.card PlaqAxes * P ^ 2) * E
  simp only [wSesq, ← loopTerm.eq_1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum,
    re_star_mul_self, show (∑ q : PlaqAxes, ‖curl A (0, q)‖ ^ 2) = E from curl_pulled_energy σ k z 0]
  have hrows : 0 ≤ ∑ q : PlaqAxes, ‖rowCurl R q A‖ ^ 2 := by positivity
  have habs : |(∑' i, loopTerm R A A i).re * (α⁻¹ * d⁻¹)| ≤ clip.direct / 2 * E := by
    rwa [abs_mul, abs_of_nonneg (show 0 ≤ α⁻¹ * d⁻¹ by positivity)]
  have hloop' := abs_le.mp habs
  dsimp only [d] at hloop'
  constructor <;> nlinarith only [hrs, hrows, hloop'.1, hloop'.2]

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

theorem proof (n : ℕ) (h10 : T10_1.Stmt) : T10_2b4.Stmt n := by
  intro p _ b
  let stage := p.profile p.first
  let direct := stage.clip.direct
  have hdirect : 0 < direct := stage.clip.quadratic_pos
  obtain ⟨_, _, _, _, _, _, hscale⟩ := h10.2
  obtain ⟨h₁, h₁12, hcap⟩ := hscale (direct / 4) (by positivity)
  refine ⟨direct / 2, 3 * direct / 2 + Fintype.card PlaqAxes * stage.paths ^ 2,
    max h₁ (3 * ((G n).slopeConstant * Real.log b.val)), by positivity, ?_⟩
  intro c C _ hc hC F hF nn v i u w hu k z
  have ⟨hh, hlo, hhi⟩ := scale F hu h10 h₁12 ((le_max_left _ _).trans hF)
    ((le_max_right _ _).trans hF)
  have hα : 0 < u.beta := by linarith
  have hL := (hcap (F.levels nn) i u.beta hh hlo hhi).2.2
  have hp := F.params nn i (Nat.le_of_lt hu.lt)
  have hclip : u.clip = stage.clip := hu.lives.clip.trans (congrArg Stage.clip hp)
  have hb := hu.lives.valid.paths
  rw [hp, hclip] at hb
  rw [hclip, diagonal_mult hb]
  let E := hform (symbolK0 k) z
  have he : 0 ≤ E := by
    dsimp only [E]
    rw [← curl_energy k z 0]
    positivity
  let S (σ : SignedPerm) := (wSesq u.path stage.clip u.beta (pullLin σ (planeWave k z))
    (pullLin σ (planeWave k z))).re
  have bounds (σ : SignedPerm) : c * E ≤ S σ ∧ S σ ≤ C * E := by
    have h := sesq_bounds hb hα hL σ k z
    exact ⟨(mul_le_mul_of_nonneg_right hc he).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hC he)⟩
  let D : ℝ := Fintype.card SignedPerm
  have hD : 0 < D := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(Equiv.refl Dir, fun _ => false)⟩)
  change c * E ≤ D⁻¹ * ∑ σ, S σ ∧ D⁻¹ * ∑ σ, S σ ≤ C * E
  constructor
  · have hs : D * (c * E) ≤ ∑ σ, S σ := by
      simpa [D] using (Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => (bounds σ).1))
    rwa [← div_eq_inv_mul, le_div_iff₀ hD, mul_comm]
  · have hs : (∑ σ, S σ) ≤ D * (C * E) := by
      simpa [D] using (Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => (bounds σ).2))
    rwa [← div_eq_inv_mul, div_le_iff₀ hD, mul_comm]

end Bridge.T10_2b4
