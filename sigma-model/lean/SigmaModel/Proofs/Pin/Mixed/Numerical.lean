module

public import SigmaModel.Proofs.Pin.Mixed.Product
public import SigmaModel.Proofs.Pin.Small.MixedRecurrence
public import SigmaModel.Proofs.Lift.Preliminary.Scales
public import SigmaModel.Proofs.Drift.Product.Product

/-! The scalar contraction and reciprocal sum in L4648–L4652. -/

public section

namespace SigmaModel.PinMixed

open MeasureTheory Bg
open scoped ENNReal

/-- Sufficient stiffness for the contraction of the rescaled mixed gradient. -/
theorem contraction_ratio {b b' ρ K D : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hD : 0 ≤ D) (hb : 0 < b) (hb' : 0 < b')
    (hinc : |b'-b| ≤ D) (hlarge : 2*(D+4*K)/(1-ρ^2) ≤ b') :
    b/b' * (ρ^2 + 4*K/b) ≤ (1+ρ^2)/2 := by
  have hρ₂ : ρ^2 < 1 := by nlinarith
  have hl := (div_le_iff₀ (by linarith : 0 < 1-ρ^2)).mp hlarge
  have hbrel : b ≤ b'+D := by linarith [(abs_le.mp hinc).1]
  have hmul := mul_le_mul_of_nonneg_right hbrel (sq_nonneg ρ)
  have hD' := mul_le_mul_of_nonneg_left hρ₂.le hD
  have h : b*ρ^2+4*K ≤ ((1+ρ^2)/2)*b' := by nlinarith
  calc
    _ = (b*ρ^2+4*K)/b' := by field_simp
    _ ≤ _ := (div_le_iff₀ hb').mpr h

/-- Reciprocal sum along the prefix, with the additive one in L4651. -/
theorem reciprocal_budget {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (M : ℝ) (hM : 0 ≤ M) :
    ∃ V T : ℝ, 0 < V ∧ 0 < T ∧
      ∀ {X : TorusChain} {β U : ℝ} {b B : ℕ → ℝ} {J m : ℕ},
        T ≤ U → m ≤ J → LiftPreliminary.ScaleData n L X β M U b B J m →
        ∀ k ≤ m, ∀ i < k, (∑ l ∈ Finset.Ico i k, (b l)⁻¹) ≤
          V * (1 + Real.log (B i / B k)) := by
  let K := 2*stiffGamma n L+2*M
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hKM : M ≤ K := by dsimp [K]; linarith
  obtain ⟨C,T,hC,hT,hrec⟩ := DriftReciprocalSums.proof n L hn hL K (hM.trans hKM)
  let V := (C+1)/stiffGamma n L
  refine ⟨V,T,by dsimp [V]; positivity,hT,?_⟩
  intro X β U b B J m hU hm hs k hk i hi
  have hrec' := (hrec β i k b B hi (hU.trans (hs.Blarge k hk))
    (fun l hl => ⟨(hs.remaining l ((Finset.mem_Icc.mp hl).2.trans hk)).1,
      hs.pos l (((Finset.mem_Icc.mp hl).2.trans hk).trans hm),
      ((hs.remaining l ((Finset.mem_Icc.mp hl).2.trans hk)).2).trans hKM⟩)
    (fun l hl => hs.increment l ((Finset.mem_Ico.mp hl).2.trans_le hk))).2
  have hlog : 0 ≤ Real.log (B i/B k) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ ((hs.Bpos k hk).trans' zero_lt_one)).mpr
    rw [one_mul]
    exact SpinPredictionBounds.remaining_anti hn hL
      (hs.remaining i (hi.le.trans hk)).1 (hs.remaining k hk).1 hi.le
  have hbound : C/B k ≤ C := div_le_self hC.le (hs.Bpos k hk).le
  have hsum : stiffGamma n L * (∑ l ∈ Finset.Ico i k, (b l)⁻¹) ≤
      Real.log (B i/B k)+C := by linarith [(abs_le.mp hrec').2]
  calc
    _ ≤ (C+1)*(1+Real.log (B i/B k)) / stiffGamma n L :=
      (le_div_iff₀ hγ).mpr (by nlinarith [mul_nonneg hC.le hlog])
    _ = _ := by dsimp [V]; ring

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
variable {μ : Measure (X.LocHistory J n)} {p : ℝ}

/-- Apply the scalar recurrence to the actual finite-history moments. -/
theorem mixed_bound (hm : MomentInputs X R k A μ p) {ρ K : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : 0 ≤ K)
    (hb : ∀ i ≤ k.val, 1 ≤ R.strength i)
    (hratio : ∀ i < k.val, R.strength i / R.strength (i+1) *
      (ρ^2+4*K/R.strength i) ≤ (1+ρ^2)/2)
    (hC : ∀ i < k.val, created (R := R) (k := k) (A := A) μ p i ≤
      K / R.strength i * (later (R := R) (k := k) (A := A) μ p (i+1) +
        grad (R := R) (k := k) (A := A) μ p (i+1)))
    (hG : ∀ i < k.val, grad (R := R) (k := k) (A := A) μ p i ≤
      ρ^2 * grad (R := R) (k := k) (A := A) μ p (i+1) +
        4 * created (R := R) (k := k) (A := A) μ p i) :
    ∀ i < k.val, R.strength i * (grad (R := R) (k := k) (A := A) μ p i +
      created (R := R) (k := k) (A := A) μ p i) ≤
      (K+(1+K)*(8*K/(1-ρ^2))) * later (R := R) (k := k) (A := A) μ p (i+1) := by
  let H := later (R := R) (k := k) (A := A) μ p
  let G := grad (R := R) (k := k) (A := A) μ p
  let C := created (R := R) (k := k) (A := A) μ p
  have hrec := PinMixedRecurrence.proof k.val R.strength H G C ρ K hρ hρ' hK
    (fun i hi => ⟨zero_lt_one.trans_le (hb i hi), later_nonneg i, supReal_nonneg _⟩)
    (fun i _ => later_anti hm (Nat.le_succ i)) grad_top hratio
    (fun i hi => ⟨supReal_nonneg _, by
      have hh := hC i hi
      rwa [div_mul_eq_mul_div] at hh, hG i hi⟩)
  intro i hi
  refine (hrec i hi).trans (mul_le_mul_of_nonneg_right ?_ (later_nonneg (i+1)))
  have hρ₂ : ρ^2 < 1 := by nlinarith
  have hh : K / R.strength (i+1) ≤ K := div_le_self hK (hb (i+1) (by omega))
  gcongr

/-- The unscaled sum of transported block norms follows from the weighted mixed estimate. -/
theorem summed_bound (hm : MomentInputs X R k A μ p) {C V r B₀ : ℝ} (hC : 0 ≤ C)

    (hb : ∀ i ≤ k.val, 0 < R.strength i)
    (hCbound : ∀ i < k.val, R.strength i *
      (grad (R := R) (k := k) (A := A) μ p i +
        created (R := R) (k := k) (A := A) μ p i) ≤
        C * later (R := R) (k := k) (A := A) μ p (i+1))
    {i : ℕ}
    (htot : total (R := R) (k := k) (A := A) μ p i ≤
      (Fintype.card (RotPlane n × RotPlane n) : ℝ) * r^2 *
        ∑ l ∈ Finset.Ico i k.val, created (R := R) (k := k) (A := A) μ p l)
    (hsum : (∑ l ∈ Finset.Ico i k.val, (R.strength l)⁻¹) ≤ V*(1+B₀)) :
    total (R := R) (k := k) (A := A) μ p i ≤
      ((Fintype.card (RotPlane n × RotPlane n) : ℝ) * r^2 * C * V) *
        (1+B₀) * later (R := R) (k := k) (A := A) μ p (i+1) := by
  let H := later (R := R) (k := k) (A := A) μ p (i+1)
  have hH : 0 ≤ H := later_nonneg _
  have hbound (l : ℕ) (hl : l ∈ Finset.Ico i k.val) :
      created (R := R) (k := k) (A := A) μ p l ≤ (C*H)*(R.strength l)⁻¹ := by
    obtain ⟨hil,hlk⟩ := Finset.mem_Ico.mp hl
    rw [← div_eq_mul_inv, le_div_iff₀ (hb l hlk.le), mul_comm]
    have hgrad : 0 ≤ grad (R := R) (k := k) (A := A) μ p l := supReal_nonneg _
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgrad) (hb l hlk.le).le).trans
      ((hCbound l hlk).trans ?_)
    exact mul_le_mul_of_nonneg_left (later_anti hm (by omega : i+1 ≤ l+1)) hC
  refine htot.trans ?_
  calc
    _ ≤ (Fintype.card (RotPlane n × RotPlane n) : ℝ) * r^2 *
        ∑ l ∈ Finset.Ico i k.val, (C*H)*(R.strength l)⁻¹ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ ≤ (Fintype.card (RotPlane n × RotPlane n) : ℝ) * r^2 * (C*H*(V*(1+B₀))) := by
      rw [← Finset.mul_sum]
      gcongr
    _ = _ := by ring

end SigmaModel.PinMixed
