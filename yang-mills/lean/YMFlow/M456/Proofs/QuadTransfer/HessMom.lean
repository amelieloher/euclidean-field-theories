module

public import YMFlow.M456.Proofs.QuadTransfer.HessEst
import YMFlow.Lib.LatticeSym.XR1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the transfer of the Hessian term to the Gaussian field

`Σ Y⁰_cY⁰_{c'}K(c,c')` is a quadratic function of the `S_y`, whose second moments are compared by l.movingmoments
(`close_hflat`); with the `L¹` bound this is `E_μ[Hess H(∂Φ_R,∂Φ_R)] ≈ E_G⟨𝔮A, K𝔮A⟩` (`close_hess`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Gaussian (abs_scalarCov_le)

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ} {L : ℕ+} {R : ℕ}

section Close

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {P : Measure Ω'}

theorem Close.const_mul {F : Ω → ℝ} {G : Ω' → ℝ} {c : ℝ} (h : Close μ P F G c) (k : ℝ) :
    Close μ P (fun x => k * F x) (fun y => k * G y) (|k| * c) := by
  refine ⟨h.1.const_mul k, h.2.1.const_mul k, ?_⟩
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)

/-- Replace the left function by one at `L¹` distance at most `B`. -/
theorem Close.of_lpLe {F F' : Ω → ℝ} {G : Ω' → ℝ} {c B : ℝ} (h : Close μ P F G c) (hB : 0 ≤ B)
    (hF : LpLe μ 1 (fun x => F' x - F x) B) : Close μ P F' G (B + c) := by
  have hi : Integrable F' μ := ((LpLe.integrable hF).add h.1).congr
    (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  refine ⟨hi, h.2.1, ?_⟩
  have h1 := Lib.Misc.lpLe_abs_integral_le hF hB
  rw [integral_sub hi h.1] at h1
  calc _ = |(∫ x, F' x ∂μ - ∫ x, F x ∂μ) + (∫ x, F x ∂μ - ∫ y, G y ∂P)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h.2.2)

end Close

/-- The coefficient of `s_ys_{y'}` in the flat form. -/
def hco (R : ℕ) (Kk : Kern) (m : LMat N) (y y' : Link ℤ × LieIdx N) : ℝ :=
  ∑ c ∈ bI N R, ∑ c' ∈ bI N R, scalarCov Kk c c' *
    ((∑ x ∈ bI N R, m x y * d0 x c) * ∑ x ∈ bI N R, m x y' * d0 x c')

theorem sum_quad_swap {β : Type} (I : Finset β) (k a : β → β → ℝ) (s : β → ℝ) :
    ∑ c ∈ I, ∑ c' ∈ I, k c c' * ((∑ y ∈ I, a c y * s y) * ∑ y ∈ I, a c' y * s y) =
      ∑ y ∈ I, ∑ y' ∈ I, (∑ c ∈ I, ∑ c' ∈ I, k c c' * (a c y * a c' y')) * (s y * s y') := by
  have h1 : ∀ c c', k c c' * ((∑ y ∈ I, a c y * s y) * ∑ y ∈ I, a c' y * s y) =
      ∑ p ∈ I ×ˢ I, k c c' * (a c p.1 * a c' p.2) * (s p.1 * s p.2) := fun c c' => by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [h1]
  rw [← Finset.sum_product' I I (fun y y' => (∑ c ∈ I, ∑ c' ∈ I, k c c' * (a c y * a c' y')) * (s y * s y')),
    Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by simp only [Finset.sum_mul]

theorem hflat_eq (Kk : Kern) (m : LMat N) (s : Link ℤ × LieIdx N → ℝ) :
    hflat R Kk m s = ∑ y ∈ bI N R, ∑ y' ∈ bI N R, hco R Kk m y y' * (s y * s y') := by
  have h0 : ∀ c, y0 R m s c = ∑ y ∈ bI N R, (∑ x ∈ bI N R, m x y * d0 x c) * s y := fun c => by
    rw [y0, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
  simp only [hflat, h0]
  exact sum_quad_swap (bI N R) (scalarCov Kk) (fun c y => ∑ x ∈ bI N R, m x y * d0 x c) s

/-- The bound of the coefficients. -/
def bco (N R : ℕ) (CK M : ℝ) : ℝ :=
  (bI N R).card * ((bI N R).card * (CK * ((bI N R).card * (M * (16 * R)) * ((bI N R).card * (M * (16 * R))))))

theorem abs_hco_le {Kk : Kern} {m : LMat N} {CK M : ℝ} (hCK : 0 ≤ CK) (hKk : ∀ e e', |Kk e e'| ≤ CK)
    (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M) (y y' : Link ℤ × LieIdx N) : |hco R Kk m y y'| ≤ bco N R CK M := by
  have h1 : ∀ y c, |∑ x ∈ bI N R, m x y * d0 x c| ≤ (bI N R).card * (M * (16 * R)) := fun y c => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [abs_mul]
    exact mul_le_mul (hM x y) (abs_d0_le (mem_bI.1 hx) c) (abs_nonneg _) hM0
  rw [bco, ← nsmul_eq_mul (bI N R).card, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← nsmul_eq_mul (bI N R).card, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul (abs_scalarCov_le hCK hKk c c')
    (mul_le_mul (h1 y c) (h1 y' c') (abs_nonneg _) (by positivity)) (by positivity) hCK

variable {μ : Measure (Field (Torus L) (SU N))} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {α E : ℝ}

theorem length_stepsOf_le {e : Link ℤ} (he : InBox R e) : ((stepsOf e).length : ℝ) ≤ 4 * R := by
  exact_mod_cast (Lib.LatticeSym.length_rootSteps_le _ _ _).trans (Lib.LatticeSym.sum_natAbs_le he)

/-- The second moments of the `S_y`. -/
theorem close_sv (hT : Sixth.TreeClaims N) (hE : 0 ≤ E) (hM : PairMom μ P A α R E) {y y' : Link ℤ × LieIdx N}
    (hy : InBox R y.1) (hy' : InBox R y'.1) :
    Close μ P (fun U => sv α R y.1 y.2 U * sv α R y'.1 y'.2 U)
      (fun ω => gw R y.1 y.2 (A ω) * gw R y'.1 y'.2 (A ω)) (4 * R * (4 * R) * E) := by
  have h := abs_moment_lists_le hM (stepsOf y.1) (stepsOf y'.1)
    (fun s hs => ⟨plaqWithin_of_mem hy hs, rootSteps_sign _ _ _ s hs⟩)
    (fun s hs => ⟨plaqWithin_of_mem hy' hs, rootSteps_sign _ _ _ s hs⟩) y.2 y'.2
  refine Close.congr (show Close μ P _ _ _ from h) (fun U => rfl)
    (fun ω => by rw [gw_eq hT hy, gw_eq hT hy']) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (length_stepsOf_le hy) (length_stepsOf_le hy')
    (Nat.cast_nonneg _) (by positivity)) hE

/-- **The flat form of the Hessian term and its Gaussian value.** -/
theorem close_hflat (hT : Sixth.TreeClaims N) (hE : 0 ≤ E) (hM : PairMom μ P A α R E) {Kk : Kern} {m : LMat N}
    {CK M : ℝ} (hCK : 0 ≤ CK) (hKk : ∀ e e', |Kk e e'| ≤ CK) (hM0 : 0 ≤ M) (hmM : ∀ x y, |m x y| ≤ M) :
    Close μ P (fun U => hflat R Kk m fun y => sv α R y.1 y.2 U)
      (fun ω => hflat R Kk m fun y => gw R y.1 y.2 (A ω))
      ((bI N R).card * ((bI N R).card * (bco N R CK M * (4 * R * (4 * R) * E)))) := by
  have h := Close.sum (bI N R) fun y hy => Close.sum (bI N R) fun y' hy' =>
    (close_sv hT hE hM (mem_bI.1 hy) (mem_bI.1 hy')).const_mul (hco R Kk m y y')
  refine Close.congr h (fun U => (hflat_eq Kk m _).symm) (fun ω => (hflat_eq Kk m _).symm) ?_
  rw [← nsmul_eq_mul (bI N R).card, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← nsmul_eq_mul (bI N R).card, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y' _ =>
    mul_le_mul_of_nonneg_right (abs_hco_le hCK hKk hM0 hmM y y') (by positivity)

end YMFlow.M456.Proofs.QuadTransfer
