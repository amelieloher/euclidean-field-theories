module

public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.Window.Walks

/-!
# Window log determinant
`WindowLogDet`, paper L1169–L1175 and L1195–L1202.
-/

public section

open Matrix Finset MeasureTheory Set
open scoped Matrix

namespace SigmaModel
namespace ObsWindow

variable {V : Type} [DecidableEq V] {A d : V → V → ℝ} {E : Finset V}
variable {cs Cs a₀ r K : ℝ}

private theorem inverse_continuousOn (hA : IsWindowPrecision A d cs Cs a₀ r)
    (hcs : 0 < cs) (S : Finset V) :
    ContinuousOn (fun v : ℝ => (precision A S v)⁻¹) (Set.Ioi 0) := by
  intro v hv
  have huv := (precision_posDef hA hcs S v (le_of_lt hv)).det_pos
  have hc : Continuous (precision A S) := by
    unfold precision
    fun_prop
  have hi := continuousAt_matrix_inv (precision A S v) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ huv.ne')
  exact (hi.comp hc.continuousAt).continuousWithinAt

private theorem windowInv_continuousOn (hA : IsWindowPrecision A d cs Cs a₀ r)
    (hcs : 0 < cs) (y x : V) :
    ContinuousOn (fun v => windowInv A d E r v y x) (Set.Ioi 0) := by
  classical
  let W := window d E r x
  by_cases hm : y ∈ W ∧ x ∈ W
  · let i : W := ⟨y, hm.1⟩
    let j : W := ⟨x, hm.2⟩
    have he : ContinuousOn (fun v => (precision A W v)⁻¹ i j) (Set.Ioi 0) :=
      (continuous_apply_apply i j).comp_continuousOn (inverse_continuousOn hA hcs W)
    exact he.congr (fun v _ => windowInv_apply (v := v) hm.1 hm.2)
  · have hc : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0) := continuousOn_const
    exact hc.congr (fun v _ => windowInv_zero (v := v) hm)

private theorem cov_continuousOn (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) :
    ContinuousOn (covMatrix A d E r) (Set.Ioi 0) := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have hi := windowInv_continuousOn (E := E) hA hcs i j
  have hj := windowInv_continuousOn (E := E) hA hcs j i
  exact (hi.add hj).div_const 2

private theorem defect_continuousOn (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) :
    ContinuousOn (defectMatrix A d E r) (Set.Ioi 0) := by
  rw [show defectMatrix A d E r =
    (fun v => precision A E v * covMatrix A d E r v - 1) from funext (defectMatrix_eq A d E r)]
  have hB : ContinuousOn (precision A E) (Set.Ioi 0) := by
    unfold precision
    fun_prop
  exact (hB.mul (cov_continuousOn hA hcs)).sub continuousOn_const

private theorem abs_continuousOn {ι : Type*} {X : ℝ → Matrix ι ι ℝ}
    (hX : ContinuousOn X (Set.Ioi 0)) : ContinuousOn (fun v => absMatrix (X v)) (Set.Ioi 0) := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact ((continuous_apply_apply i j).comp_continuousOn hX).abs

private theorem integrable_sub_swap {f g : ℝ → ℝ}
    (h : IntegrableOn (fun v => f v - g v) (Set.Ioi 0)) :
    IntegrableOn (fun v => g v - f v) (Set.Ioi 0) := by
  have hn := h.neg
  change IntegrableOn (fun v => -(f v - g v)) (Set.Ioi 0) at hn
  simpa only [neg_sub] using hn

private theorem window_integrable (hd : IsSiteDist d K) (hr : 0 ≤ r) (hcs : 0 < cs)
    (hA : IsWindowPrecision A d cs Cs a₀ r) (x : E) :
    IntegrableOn (fun v => windowInv A d E r v x x - (1 + v)⁻¹) (Set.Ioi 0) := by
  have hx := window_self hd hr x.property
  let S := window d E r x
  let i : S := ⟨x, hx⟩
  have h := (Bg.LogResolvent.proof (precision A S 0) (precision_posDef hA hcs S 0 le_rfl)).1 i
  simpa only [precision, zero_smul, add_zero, windowInv_apply hx hx] using integrable_sub_swap h

private theorem window_resolvent_identity (hA : IsWindowPrecision A d cs Cs a₀ r)
    (hcs : 0 < cs) (hd : IsSiteDist d K) (hr : 0 ≤ r) (i : E)
    {P q : ℝ} (hP : 0 ≤ P) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hC : ∀ v ≥ 0, ∀ i : E, ∑ j : E, |covMatrix A d E r v i j| ≤ P / (1 + v))
    (hU : ∀ v ≥ 0, ∀ i : E, ∑ j : E, |defectMatrix A d E r v i j| ≤ q / (1 + v)) :
    let C := covMatrix A d E r
    let U := defectMatrix A d E r
    let g := fun j v => (C v * (-U v) ^ (j + 1)) i i
    let w := fun j v => (absMatrix (C v) * absMatrix (U v) ^ (j + 1)) i i
    (∀ j, IntegrableOn (w j) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), w j v ≤ P * (Real.pi / 2) * q ^ (j + 1)) ∧
    ∫ v in Set.Ioi (0 : ℝ), ((precision A E v)⁻¹ i i - (1 + v)⁻¹) =
      windowLog A d E r i + ∑' j, ∫ v in Set.Ioi (0 : ℝ), g j v := by
  intro C U g w
  have hc := cov_continuousOn (E := E) hA hcs
  have hu := defect_continuousOn (E := E) hA hcs
  have hca := abs_continuousOn hc
  have hua := abs_continuousOn hu
  have hg : ∀ j, ContinuousOn (g j) (Set.Ioi 0) := fun j =>
    (continuous_apply_apply i i).comp_continuousOn (hc.mul (hu.neg.pow (j + 1)))
  have hw : ∀ j, ContinuousOn (w j) (Set.Ioi 0) := fun j =>
    (continuous_apply_apply i i).comp_continuousOn (hca.mul (hua.pow (j + 1)))
  have hb j v (hv : 0 < v) :
      |g j v| ≤ w j v ∧ w j v ≤ P * q ^ (j + 1) * (1 + v ^ 2)⁻¹ := by
    refine ⟨?_, ?_⟩
    · exact abs_mul_entry_le (fun _ _ => le_rfl)
        (by simpa only [absMatrix, Matrix.of_apply, Matrix.neg_apply, abs_neg] using
          abs_pow_entry_le (-U v) (j + 1)) _ _
    · have hden : 0 < 1 + v := by positivity
      have hbase := abs_walk_bound (C v) (U v)
        (div_nonneg hq hden.le) (hC v hv.le) (hU v hv.le) (j + 1) i i
      refine hbase.trans ?_
      rw [div_pow, div_mul_div_comm, ← pow_succ', div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      calc
        1 + v ^ 2 ≤ (1 + v) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + v) (by omega)
  obtain ⟨hwi, hsum⟩ := walk_integrals hq hq₁ hg hw hb
  refine ⟨hwi, ?_⟩
  have hPdiag (v : ℝ) : C v i i = windowInv A d E r v i i := by
    change (windowInv A d E r v i i + windowInv A d E r v i i) / 2 = _
    ring
  let full (v : ℝ) := (precision A E v)⁻¹ i i - (1 + v)⁻¹
  let localTerm (v : ℝ) := windowInv A d E r v i i - (1 + v)⁻¹
  have hfull : IntegrableOn full (Set.Ioi 0) := by
    have h := (Bg.LogResolvent.proof (precision A E 0)
      (precision_posDef hA hcs E 0 le_rfl)).1 i
    simpa only [precision, zero_smul, add_zero, full] using integrable_sub_swap h
  have hlocal : IntegrableOn localTerm (Set.Ioi 0) := window_integrable hd hr hcs hA i
  have hpoint : EqOn (fun v => ∑' j, g j v) (full - localTerm) (Set.Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    have huv j := (hU v hv'.le j).trans (div_le_self hq (by linarith : 1 ≤ 1 + v))
    have hh := (resolvent_walks (precision A E v) (C v) (U v)
      (defectMatrix_eq A d E r v) hq hq₁ huv i).tsum_eq
    change (∑' j, g j v) = full v - localTerm v
    rw [hh, hPdiag]
    dsimp [full, localTerm]
    ring
  rw [hsum, setIntegral_congr_fun measurableSet_Ioi hpoint]
  change (∫ v in Set.Ioi (0 : ℝ), full v) =
    windowLog A d E r i + ∫ v in Set.Ioi (0 : ℝ), full v - localTerm v
  rw [integral_sub hfull hlocal]
  change (∫ v in Set.Ioi (0 : ℝ), full v) =
    (∫ v in Set.Ioi (0 : ℝ), localTerm v) +
      ((∫ v in Set.Ioi (0 : ℝ), full v) - ∫ v in Set.Ioi (0 : ℝ), localTerm v)
  ring

omit [DecidableEq V] in
private theorem row_from_kernel {a p q : ℝ} {X : V → V → ℝ} (hd : IsSiteDist d K)
    (ha : 0 ≤ a) (hX : Bg.KernelBound d a X p q) (i : E) : ∑ j : E, |X i j| ≤ p := by
  rw [sum_sites E (fun j => |X i j|)]
  refine (Finset.sum_le_sum (fun j _ => le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg ha (hd.nonneg i j))))).trans ?_
  simpa only [Real.norm_eq_abs] using ((hX.1 i).1.sum_le_tsum E
    (fun j _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans (hX.1 i).2

private theorem det_series_sites {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hU : ∀ i, ∑ j, |U i j| ≤ q) :
    0 < (1 + U).det ∧
    Real.log (1 + U).det =
      ∑ i, ∑' j : ℕ, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (U ^ (j + 1)) i i := by
  obtain ⟨hpos, _, hlog⟩ := Bg.LogDetSeries.proof U q hq hq₁ hU
  let a := fun (i : ι) (j : ℕ) => (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (U ^ (j + 1)) i i
  have hbudget (i : ι) := Bg.LogDetWalkBudget.proof (absMatrix U) q hq hq₁
    (fun i j => abs_nonneg (U i j)) hU i
  have hs (i : ι) : Summable (a i) := by
    apply (hbudget i).2.1.of_norm_bounded
    intro j
    simp only [a, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (abs_pow_entry_le U _ i i) (by positivity)
  refine ⟨hpos, hlog.trans ?_⟩
  rw [← Summable.tsum_finsetSum (fun i _ => hs i)]
  congr 1
  funext j
  simp only [a, Matrix.trace, Matrix.diag, ← Finset.mul_sum]
  ring

private theorem site_walk {X Y : V → V → ℝ} (n : ℕ) (i : E) :
    walkDiag E X Y n i = ((Matrix.of fun x y : E => X x y) *
      (Matrix.of fun x y : E => Y x y) ^ n) i i := by
  simp only [walkDiag, dite_eq_left i.property]

private theorem site_one :
    (Matrix.of fun x y : E => if (x : V) = y then (1 : ℝ) else 0) = 1 := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]

end ObsWindow

open ObsWindow in
theorem WindowLogDet.proof : WindowLogDet.Stmt := by
  intro cs Cs a₀ K hcs hCs ha₀ hK
  obtain ⟨a, β, P, R, ha, hβ, hP, hBounds⟩ := WindowBounds.proof cs Cs a₀ K hcs hCs ha₀ hK
  let c := β / 2
  have hc : 0 < c := by positivity
  let N := max 1 (P * (Real.pi / 2))
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨S, hS, ht⟩ := exp_radius c (N * P) 1 hc (mul_pos hN hP) zero_lt_one
  refine ⟨c, max 1 (max R S), hc, ?_⟩
  intro V _ A d r hd hr hA E one absK C U
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hrR := (le_max_left R S).trans ((le_max_right 1 (max R S)).trans hr)
  have hrS := (le_max_right R S).trans ((le_max_right 1 (max R S)).trans hr)
  obtain ⟨hKern, _⟩ := hBounds V A d r hd hrR hA E
  let q := P * Real.exp (-β * r)
  let e := Real.exp (-c * r)
  have hq : 0 ≤ q := by positivity
  have he : 0 < e := Real.exp_pos _
  have he₁ : e < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (zero_lt_one.trans_le hr₁)
  have hNe : N * q ≤ e := by
    have hh := mul_le_mul_of_nonneg_right (ht r hrS) he.le
    dsimp [e, q] at hh ⊢
    rw [mul_assoc (N * P), ← Real.exp_add, one_mul, show -c * r + -c * r = -β * r by
      dsimp [c]; ring] at hh
    rwa [mul_assoc] at hh
  have hqe : q ≤ e := (le_mul_of_one_le_left hq (le_max_left _ _)).trans hNe
  have hq₁ := hqe.trans_lt he₁
  have hrate (j : ℕ) : e ^ (j + 1) = Real.exp (-c * r * (j + 1)) := by
    change Real.exp (-c * r) ^ (j + 1) = _
    rw [← Real.exp_nat_mul]
    push_cast
    ring
  let Cv := covMatrix A d E r
  let Uv := defectMatrix A d E r
  have hCrow (v : ℝ) (hv : 0 ≤ v) (i : E) : ∑ j, |Cv v i j| ≤ P / (1 + v) :=
    row_from_kernel hd (by positivity) (hKern v hv).1 i
  have hUrow (v : ℝ) (hv : 0 ≤ v) (i : E) : ∑ j, |Uv v i j| ≤ q / (1 + v) :=
    row_from_kernel hd (by positivity) (hKern v hv).2 i
  have hU₀ (i : E) : ∑ j, |Uv 0 i j| ≤ q := by simpa using hUrow 0 le_rfl i
  have hsite (i : E) := window_resolvent_identity hA hcs hd hr₀ i hP.le hq hq₁ hCrow hUrow
  have hOne : (Matrix.of fun x y : E => one x y) = 1 := site_one
  have hAbsC (v : ℝ) : (Matrix.of fun x y : E => absK (C v) x y) = absMatrix (Cv v) := rfl
  have hAbsU (v : ℝ) : (Matrix.of fun x y : E => absK (U v) x y) = absMatrix (Uv v) := rfl
  refine ⟨?_, fun x hx => window_integrable hd hr₀ hcs hA ⟨x, hx⟩, ?_⟩
  · intro x hx j
    let i : E := ⟨x, hx⟩
    have hdg := (Bg.LogDetWalkBudget.proof (absMatrix (Uv 0)) q hq hq₁
      (fun i j => abs_nonneg _) hU₀ i).1 j
    have hpow := pow_le_pow_left₀ hq hqe (j + 1)
    have hw (v : ℝ) : walkDiag E (absK (C v)) (absK (U v)) (j + 1) x =
        (absMatrix (Cv v) * absMatrix (Uv v) ^ (j + 1)) i i := by
      rw [site_walk (i := i), hAbsC, hAbsU]
    refine ⟨?_, ?_, ?_⟩
    · rw [site_walk (i := i), hOne, hAbsU, one_mul, ← hrate]
      exact hdg.trans hpow
    · simp only [hw]
      exact ((hsite i).1 j).1
    · simp only [hw, ← hrate]
      refine ((hsite i).1 j).2.trans ?_
      calc
        _ ≤ N * q ^ (j + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ (N * q) ^ (j + 1) := by
          rw [mul_pow N q]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero j))
            (pow_nonneg hq _)
        _ ≤ e ^ (j + 1) := pow_le_pow_left₀ (by positivity) hNe _
  · obtain ⟨hdet, hlog⟩ := det_series_sites (Uv 0) hq hq₁ hU₀
    let B := precision A E 0
    have hBp := (precision_posDef hA hcs E 0 le_rfl).det_pos
    have hprod : (1 + Uv 0).det = B.det * (Cv 0).det := by
      change (1 + defectMatrix A d E r 0).det = _
      rw [defectMatrix_eq, show 1 + (B * Cv 0 - 1) = B * Cv 0 by abel, Matrix.det_mul]
    have hCp : 0 < (Cv 0).det :=
      pos_of_mul_pos_right (hprod ▸ hdet) hBp.le
    refine ⟨hCp, ?_⟩
    rw [hprod, Real.log_mul hBp.ne' hCp.ne'] at hlog
    have hfull := (Bg.LogResolvent.proof B (precision_posDef hA hcs E 0 le_rfl)).2
    have hfull' : -Real.log B.det = ∑ i : E,
        ∫ v in Set.Ioi (0 : ℝ), ((precision A E v)⁻¹ i i - (1 + v)⁻¹) := by
      rw [hfull, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_neg]
      congr 1
      funext v
      simp only [B, precision, zero_smul, add_zero, neg_sub]
    simp_rw [fun i : E => (hsite i).2] at hfull'
    have hsiteSum : (∑ i : E, (windowLog A d E r i +
        (∑' j : ℕ, (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (Uv 0 ^ (j + 1)) i i) +
        (∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), (Cv v * (-Uv v) ^ (j + 1)) i i))) =
        Real.log (Cv 0).det := by
      simp only [Finset.sum_add_distrib] at hfull' ⊢
      linarith only [hlog, hfull']
    change Real.log (Cv 0).det = _
    rw [← hsiteSum, ← Finset.sum_attach E]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [site_walk (i := i), hOne, one_mul]
    rfl

end SigmaModel
