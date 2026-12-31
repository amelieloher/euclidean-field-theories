module

public import SigmaModel.Proofs.Stiff.IncrementHessian.SpinTests
public import SigmaModel.Proofs.Stiff.IncrementHessian.Taylor
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Hessians from matched increments for IncrementHessian
Polarization and the exponential step size in P2:L2887–2890.
-/

public section

namespace SigmaModel.IncrementHessian

open Compact CompactLocalCentres Set

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']

private def rectangle (U : Config (Site R R) n → ℝ) (e : Sph n)
    (x y : Site R R) (w : Amb n) (t : ℝ) : ℝ :=
  (U (spinTest e x y w w t) - U (fun _ => e)) -
    (U (spinTest e x y w 0 t) - U (fun _ => e)) -
    (U (spinTest e x y 0 w t) - U (fun _ => e))

private theorem rectangle_taylor {τ C csp : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (hcsp : 0 ≤ csp)
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hU : IsRegularEnergy τ C csp U) (hK : IsScalarHessian U K)
    (e : Sph n) (w : Bg.SpinTangent e) (hw : ‖w‖ = 1) (x y : Site R R)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ min (1/8) (τ/16)) :
    |rectangle U e x y w t - t ^ 2 * K x y| ≤ 96 * C * t ^ 3 := by
  classical
  let p : Site R R → Amb n := fun _ => e
  let dx : Site R R → Amb n := Pi.single x (w : Amb n)
  let dy : Site R R → Amb n := Pi.single y (w : Amb n)
  have hw' : ‖(w : Amb n)‖ ≤ 1 := by exact le_of_eq hw
  have hz : ‖(0 : Amb n)‖ ≤ 1 := by simp
  have htest (d : Site R R → Amb n) (hd : d ∈ ({dx, dy, dx + dy} : Finset _))
      (s : ℝ) (hs : s ∈ Icc 0 t) :
      p + s • d ∈ ambientChart (chart τ) ∧
        |iteratedFDeriv ℝ 3 (normalizedExtension U) (p + s • d) (fun _ => d)| ≤ 64 * C := by
    have hsmall := hs.2.trans ht'
    have hline (a b : Amb n) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
        spinLine e x y a b s ∈ ambientChart (chart τ) ∧
          |iteratedFDeriv ℝ 3 (normalizedExtension U) (spinLine e x y a b s)
            (fun _ => Pi.single x a + Pi.single y b)| ≤ 64 * C := by
      have hm := spinLine_mem e x y ha hb hτ hs.1 hsmall
      exact ⟨hm, spinLine_third U hU hC hcsp e x y ha hb hs.1 hm
        (hsmall.trans (min_le_left _ _))⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · simpa [spinLine, p, dx] using hline w 0 hw' hz
    · simpa [spinLine, p, dy] using hline 0 w hz hw'
    · exact hline w w hw' hw'
  have h := mixed_taylor (isOpen_ambientChart (chart τ) (isOpen_chart τ))
    (hU.1.of_le (by simp)) p dx dy ht
    (fun d hd s hs => (htest d hd s hs).1) (fun d hd s hs => (htest d hd s hs).2)
  have hessian : iteratedFDeriv ℝ 2 (normalizedExtension U) p ![dx, dy] = K x y := by
    have hj := hK e x y w w
    have hv : (fun j => Pi.single (![x, y] j) (![↑w, ↑w] j)) = ![dx, dy] := by
      funext j
      fin_cases j <;> rfl
    unfold jet at hj
    rw [hv, real_inner_self_eq_norm_sq, show ‖(w : Amb n)‖ = 1 from hw] at hj
    simpa [p] using hj
  have ht₈ := ht'.trans (min_le_left _ _)
  have h₁ : p + t • dx = spinLine e x y w 0 t := by simp [spinLine, p, dx]
  have h₂ : p + t • dy = spinLine e x y 0 w t := by simp [spinLine, p, dy]
  have h₃ : p + t • (dx + dy) = spinLine e x y w w t := rfl
  rw [h₁, h₂, h₃, spinTest_value U e x y hw' hw' ht.le ht₈,
    spinTest_value U e x y hw' hz ht.le ht₈, spinTest_value U e x y hz hw' ht.le ht₈,
    hessian] at h
  change |(_ - _ - _ + normalizedExtension U (fun _ => (e : Amb n))) - _| ≤ _ at h
  rw [normalizedExtension_coe] at h
  convert h using 2
  · unfold rectangle
    ring
  · ring

private theorem rectangle_agreement {τ η : ℝ} {s₀ s : ℕ} (hτ : 0 < τ)
    {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    (hinc : IncrementMatch false τ 1 η s₀ U U') (hs : s₀ ≤ s)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} (hcard : A.card ≤ 2)
    (m : Match A A' s) (hm : m.sameGrid = false) (e : Sph n) {w : Amb n} (hw : ‖w‖ ≤ 1)
    (x y : neighbourhood A s) (hx : x.val ∈ A) (hy : y.val ∈ A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ min (1/8) (τ/16)) :
    |rectangle U e x.val y.val w t - rectangle U' e (m.equiv x).val (m.equiv y).val w t| ≤
      6 * Real.exp (-η * s) := by
  have htest (a b : Amb n) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      |(U (spinTest e x.val y.val a b t) - U (fun _ => e)) -
        (U' (spinTest e (m.equiv x).val (m.equiv y).val a b t) - U' (fun _ => e))| ≤
        2 * Real.exp (-η * s) := by
    have hconst {P : ℕ} : (fun _ : Site P P => e) ∈ chart τ := by
      intro j
      simpa [chord] using hτ
    refine (hinc A A' s hs m hm _ _ _ _ hconst
      (spinTest_chart e x.val y.val ha hb hτ ht ht') hconst
      (spinTest_chart e (m.equiv x).val (m.equiv y).val ha hb hτ ht ht') ?_ ?_
      (fun _ => rfl) (spinTest_agree m e x y a b t)).trans ?_
    · intro j hj
      exact (spinTest_off e x.val y.val j a b t (ne_of_mem_of_not_mem hx hj).symm
        (ne_of_mem_of_not_mem hy hj).symm).symm
    · intro j hj
      exact (spinTest_off e (m.equiv x).val (m.equiv y).val j a b t
        (ne_of_mem_of_not_mem ((m.changed x).mp hx) hj).symm
        (ne_of_mem_of_not_mem ((m.changed y).mp hy) hj).symm).symm
    · simp only [one_mul]
      gcongr
      exact_mod_cast hcard
  have hz : ‖(0 : Amb n)‖ ≤ 1 := by simp
  obtain ⟨h₁, h₂⟩ := abs_le.mp (htest w w hw hw)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (htest w 0 hw hz)
  obtain ⟨h₅, h₆⟩ := abs_le.mp (htest 0 w hz hw)
  unfold rectangle
  exact abs_le.mpr ⟨by linarith only [h₁, h₄, h₆], by linarith only [h₂, h₃, h₅]⟩

/-- Matched increments give scalar Hessian agreement, also at repeated labels. -/
theorem matched_hessian {τ C csp η : ℝ} {s₀ s : ℕ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hcsp : 0 ≤ csp) (hη : 0 ≤ η)
    {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} {K' : Matrix (Site R' R') (Site R' R') ℝ}
    (hU : IsRegularEnergy τ C csp U) (hU' : IsRegularEnergy τ C csp U')
    (hK : IsScalarHessian U K) (hK' : IsScalarHessian U' K')
    (hinc : IncrementMatch false τ 1 η s₀ U U') (hs : s₀ ≤ s)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} (hcard : A.card ≤ 2)
    (m : Match A A' s) (hm : m.sameGrid = false)
    (e : Sph n) (w : Bg.SpinTangent e) (hw : ‖w‖ = 1)
    (x y : neighbourhood A s) (hx : x.val ∈ A) (hy : y.val ∈ A) :
    let δ := min (1/8) (τ/16)
    |K x.val y.val - K' (m.equiv x).val (m.equiv y).val| ≤
      (6 / δ ^ 2 + 192 * C * δ) * Real.exp (-(η/3) * s) := by
  let δ := min (1/8 : ℝ) (τ/16)
  let E := Real.exp (-(η/3) * s)
  let t := δ * E
  change |K x.val y.val - K' (m.equiv x).val (m.equiv y).val| ≤
    (6 / δ ^ 2 + 192 * C * δ) * E
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hE : 0 < E := Real.exp_pos _
  have ht : 0 < t := mul_pos hδ hE
  have ht' : t ≤ δ := mul_le_of_le_one_right hδ.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg s)))
  have hr := rectangle_taylor hτ hC hcsp hU hK e w hw x.val y.val ht ht'
  have hr' := rectangle_taylor hτ hC hcsp hU' hK' e w hw
    (m.equiv x).val (m.equiv y).val ht ht'
  have hi := rectangle_agreement hτ hinc hs hcard m hm e (show ‖(w : Amb n)‖ ≤ 1 from hw.le)
    x y hx hy ht.le ht'
  have hb : t^2 * |K x.val y.val - K' (m.equiv x).val (m.equiv y).val| ≤
      6 * Real.exp (-η * s) + 192 * C * t^3 := by
    rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hr
    obtain ⟨h₃, h₄⟩ := abs_le.mp hr'
    obtain ⟨h₅, h₆⟩ := abs_le.mp hi
    exact abs_le.mpr ⟨by linarith only [h₂, h₃, h₅], by linarith only [h₁, h₄, h₆]⟩
  have hE₃ : E ^ 3 = Real.exp (-η * s) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine le_of_mul_le_mul_left (hb.trans_eq ?_) (sq_pos_of_pos ht)
  rw [← hE₃]
  dsimp only [t]
  field_simp

end

end SigmaModel.IncrementHessian
