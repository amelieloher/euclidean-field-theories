module

public import YMFlow.M1.Proofs.Tail.Calc
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.SUChart.SUChart07

/-!
# The second difference of `W` and the size of `E` on a torus (helper of Tail, Step 1)

For a family `W` of local functions and a field `A` of the Lie algebra on a torus with `‖A_e‖ ≤ ρ`:
`|W(exp A) + W(exp(-A)) - 2W(1)| ≤ |Λ| · 2 C_2 ρ²` (`W_second_diff`); for admissible data,
`|Σ_X E_X(U)| ≤ #links · α^{-1-c}` (`abs_sum_E_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ}

theorem toReal_tsum_le {ι : Type} (s : ι → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' i, s i ≤ ENNReal.ofReal C) :
    (∀ i, s i ≠ ⊤) ∧ Summable (fun i => (s i).toReal) ∧ ∑' i, (s i).toReal ≤ C := by
  have hne : ∑' i, s i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hfin : ∀ i, s i ≠ ⊤ := fun i => ne_top_of_le_ne_top hne (ENNReal.le_tsum i)
  refine ⟨hfin, ENNReal.summable_toReal hne, ?_⟩
  rw [← ENNReal.tsum_toReal_eq hfin]
  calc (∑' i, s i).toReal ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = C := ENNReal.toReal_ofReal hC

theorem norm_derivX_le {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (j : ℕ) (h : supDeriv f X j ≠ ⊤) (U : Field R (SU N)) :
    ‖derivX f X U j‖ ≤ (supDeriv f X j).toReal := by
  have h1 : (‖derivX f X U j‖₊ : ℝ≥0∞) ≤ supDeriv f X j := le_iSup (fun U => (‖derivX f X U j‖₊ : ℝ≥0∞)) U
  have h2 := ENNReal.toReal_mono h h1
  simpa using h2

/-- `Σ_X ‖D^j a_X‖_∞ ≤ C_j`. -/
theorem supDeriv_tsum_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (j : ℕ) :
    ∑' X, supDeriv (W.a X) X j ≤ ENNReal.ofReal (Cj j) := by
  refine le_trans (ENNReal.tsum_le_tsum fun X => ?_) (W.summable j)
  have h1 : supDeriv (W.a X) X j ≤ cNorm (W.a X) X j := by
    unfold cNorm
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv (W.a X) X i) j
      (Finset.mem_range.mpr (Nat.lt_succ_self j)) le_rfl
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * dOrigin X)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp (mul_nonneg W.c_pos.le (Nat.cast_nonneg _))
  calc supDeriv (W.a X) X j ≤ 1 * cNorm (W.a X) X j := by rw [one_mul]; exact h1
    _ ≤ _ := mul_le_mul_left h2 _

/-- One term: `|a(exp Ã) + a(exp(-Ã)) - 2a(1)| ≤ 2 ‖D²a‖_∞ ρ²`. -/
theorem term_second_diff (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn f (X : Set (Link ℤ))) (hC : IsCk 2 f X) (hfin : supDeriv f X 2 ≠ ⊤)
    (B : Field ℤ (Lie N)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ e, ‖B e‖ ≤ ρ) :
    |f (expField B) + f (expField (-B)) - 2 * f 1| ≤ 2 * ((supDeriv f X 2).toReal * ρ ^ 2) := by
  set a : X → Lie N := fun e => B e.1 with ha
  have hval : ∀ t : ℝ, f (expField (t • B)) = lineFn f X a t := by
    intro t
    apply hdep
    intro e he
    have he' : e ∈ X := he
    simp [expField, expMul, extendZero, he', ha]
  have h1 : f (expField B) = lineFn f X a 1 := by rw [← hval]; simp
  have h2 : f (expField (-B)) = lineFn f X a (-1) := by rw [← hval]; simp
  have h0 : f 1 = lineFn f X a 0 := by
    rw [← hval]
    congr 1
    funext e
    simp [expField, Lib.SUChart.expSU_zero']
  rw [h1, h2, h0]
  have hM : ∀ U, ‖derivX f X U 2‖ ≤ (supDeriv f X 2).toReal := norm_derivX_le f X 2 hfin
  have hs := lineFn_second_diff f X a hC hM
  have hna : ‖a‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ).mpr fun e => hB e.1
  have hMn : 0 ≤ (supDeriv f X 2).toReal := ENNReal.toReal_nonneg
  calc _ ≤ 2 * ((supDeriv f X 2).toReal * ‖a‖ ^ 2) := hs
    _ ≤ 2 * ((supDeriv f X 2).toReal * ρ ^ 2) := by
      gcongr

theorem summable_a {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (hC0 : 0 ≤ Cj 0)
    (V : Field ℤ (SU N)) : Summable fun X => W.a X V := by
  obtain ⟨hfin, hsum, -⟩ := toReal_tsum_le _ hC0 (supDeriv_tsum_le W 0)
  refine Summable.of_norm_bounded hsum fun X => ?_
  rw [Real.norm_eq_abs]
  have h := ENNReal.toReal_mono (hfin X) (Lib.OneStep.abs_le_supDeriv_zero (W.a X) X V)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

/-- The torus sum: `|W(exp A) + W(exp(-A)) - 2W(1)| ≤ |Λ| · 2 C_2 ρ²` if `‖A_e‖ ≤ ρ`. -/
theorem W_second_diff {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (hC0 : 0 ≤ Cj 0)
    (hC2 : 0 ≤ Cj 2) {L : ℕ+} (A : Field (Torus L) (Lie N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ e, ‖A e‖ ≤ ρ) :
    |W.onTorus (expField A) + W.onTorus (expField (-A)) - 2 * W.onTorus (1 : Field (Torus L) (SU N))|
      ≤ (Fintype.card (Pt (Torus L)) : ℝ) * (2 * (Cj 2 * ρ ^ 2)) := by
  obtain ⟨hfin2, hsum2, htsum2⟩ := toReal_tsum_le _ hC2 (supDeriv_tsum_le W 2)
  set B : Pt (Torus L) → Field ℤ (Lie N) := fun x => translate (liftPt x) (periodic L A) with hB
  have hBn : ∀ x e, ‖B x e‖ ≤ ρ := fun x e => hA _
  set d : Pt (Torus L) → Finset (Link ℤ) → ℝ := fun x X =>
    W.a X (expField (B x)) + W.a X (expField (-B x)) - 2 * W.a X 1 with hd
  have hdb : ∀ x X, |d x X| ≤ 2 * ρ ^ 2 * (supDeriv (W.a X) X 2).toReal := by
    intro x X
    have := term_second_diff (W.a X) X (W.dep X) (fun U => ((W.smooth X) U).of_le (WithTop.coe_le_coe.2 le_top))
      (hfin2 X) (B x) hρ (hBn x)
    calc |d x X| ≤ 2 * ((supDeriv (W.a X) X 2).toReal * ρ ^ 2) := this
      _ = _ := by ring
  have hsumd : ∀ x, Summable fun X => |d x X| :=
    fun x => Summable.of_nonneg_of_le (fun X => abs_nonneg _) (hdb x) (hsum2.mul_left _)
  have hx : ∀ x, |∑' X, d x X| ≤ 2 * (Cj 2 * ρ ^ 2) := by
    intro x
    calc |∑' X, d x X| ≤ ∑' X, |d x X| := by
          have := norm_tsum_le_tsum_norm (f := d x) (by simpa [Real.norm_eq_abs] using hsumd x)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' X, 2 * ρ ^ 2 * (supDeriv (W.a X) X 2).toReal :=
          Summable.tsum_le_tsum (hdb x) (hsumd x) (hsum2.mul_left _)
      _ = 2 * ρ ^ 2 * ∑' X, (supDeriv (W.a X) X 2).toReal := hsum2.tsum_mul_left _
      _ ≤ 2 * ρ ^ 2 * Cj 2 := by gcongr
      _ = 2 * (Cj 2 * ρ ^ 2) := by ring
  have hsplit : W.onTorus (expField A) + W.onTorus (expField (-A)) -
      2 * W.onTorus (1 : Field (Torus L) (SU N)) = ∑ x, ∑' X, d x X := by
    simp only [LocalTerms.onTorus, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : translate (liftPt x) (periodic L (expField A)) = expField (B x) := rfl
    have e2 : translate (liftPt x) (periodic L (expField (-A))) = expField (-B x) := rfl
    have e3 : translate (liftPt x) (periodic L (1 : Field (Torus L) (SU N))) = 1 := rfl
    rw [e1, e2, e3]
    rw [← (summable_a W hC0 _).tsum_add (summable_a W hC0 _), ← (summable_a W hC0 _).tsum_mul_left,
      ← ((summable_a W hC0 _).add (summable_a W hC0 _)).tsum_sub ((summable_a W hC0 _).mul_left _)]
  rw [hsplit]
  calc |∑ x, ∑' X, d x X| ≤ ∑ x, |∑' X, d x X| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Pt (Torus L), 2 * (Cj 2 * ρ ^ 2) := Finset.sum_le_sum fun x _ => hx x
    _ = _ := by simp

/-- `|Σ_X E_X(U)| ≤ #links · α^{-1-c}`, from (iii) of the admissible data with `j = 0`. -/
theorem abs_sum_E_le {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) :
    |∑ X, d.E X U| ≤ (Fintype.card (Link (Torus L)) : ℝ) * α ^ (-1 - c) := by
  classical
  have hα : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg (by linarith [d.three_le]) _
  have hc : 0 < c := d.W.c_pos
  set g : Finset (Link (Torus L)) → ℝ≥0∞ := fun X => ENNReal.ofReal |d.E X U| with hg
  have hempty : g ∅ = 0 := by
    have : d.E ∅ U = d.E ∅ 1 := d.E_dep ∅ U 1 (fun e he => absurd he (by simp))
    simp [hg, this, d.E_flat]
  have h1 : ∀ X, g X ≤ ∑ e ∈ X, g X := by
    intro X
    rcases X.eq_empty_or_nonempty with h | ⟨e, he⟩
    · rw [h, hempty]; positivity
    · exact Finset.single_le_sum (f := fun _ => g X) (fun _ _ => by positivity) he
  have h2 : ∀ e : Link (Torus L), ∑ X ∈ Finset.univ.filter (fun X => e ∈ X), g X ≤
      ENNReal.ofReal (α ^ (-1 - c)) := by
    intro e
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) (d.E_bound e 0 (Nat.zero_le _))
    have hw : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ 0) := by
      rw [pow_zero, mul_one, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact Real.one_le_exp (div_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _)) (sq_nonneg _))
    calc g X ≤ supDeriv (d.E X) X 0 := Lib.OneStep.abs_le_supDeriv_zero _ _ _
      _ = 1 * supDeriv (d.E X) X 0 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left hw _
  have h3 : ∑ X, g X ≤ (Fintype.card (Link (Torus L)) : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c)) := by
    calc ∑ X, g X ≤ ∑ X, ∑ e ∈ X, g X := Finset.sum_le_sum fun X _ => h1 X
      _ = ∑ X, ∑ e, if e ∈ X then g X else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ e, ∑ X, if e ∈ X then g X else 0 := Finset.sum_comm
      _ = ∑ e, ∑ X ∈ Finset.univ.filter (fun X => e ∈ X), g X := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _e : Link (Torus L), ENNReal.ofReal (α ^ (-1 - c)) := Finset.sum_le_sum fun e _ => h2 e
      _ = _ := by simp
  have h4 : ENNReal.ofReal |∑ X, d.E X U| ≤ ∑ X, g X := by
    calc ENNReal.ofReal |∑ X, d.E X U| ≤ ENNReal.ofReal (∑ X, |d.E X U|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ X, g X := ENNReal.ofReal_sum_of_nonneg fun X _ => abs_nonneg _
  have h5 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) (h4.trans h3)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hα,
    ENNReal.toReal_natCast] at h5

end YMFlow.M1.Tail
