module

public import YMFlow.M1.Proofs.Pointwise.HInt
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The linear map `s ↦ ∑_l s_l A_l` from `ℝ^i` into the chart space. -/
noncomputable def Tmap {i : ℕ} (At : Fin i → (ι → Lie N)) : (Fin i → ℝ) →L[ℝ] (ι → Lie N) :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin i → ℝ) →L[ℝ] ℝ).smulRight (At l)

omit [Fintype ι] in
theorem Tmap_apply {i : ℕ} (At : Fin i → (ι → Lie N)) (s : Fin i → ℝ) :
    Tmap At s = ∑ l, s l • At l := by
  simp [Tmap]

omit [Fintype ι] in
theorem Tmap_single {i : ℕ} (At : Fin i → (ι → Lie N)) (l : Fin i) :
    Tmap At (Pi.single l 1) = At l := by
  rw [Tmap_apply, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [hl']
  · simp

/-- The component of `Tmap At` at the link `e`. -/
noncomputable def Te {i : ℕ} (At : Fin i → (ι → Lie N)) (e : ι) : (Fin i → ℝ) →L[ℝ] Lie N :=
  (ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N).comp (Tmap At)

omit [Fintype ι] in
theorem norm_Te_le {i : ℕ} (At : Fin i → (ι → Lie N)) (e : ι) (hA : ∀ l, ‖At l e‖ ≤ 1) :
    ‖Te At e‖ ≤ i := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg i) fun s => ?_
  have h1 : Te At e s = ∑ l, s l • At l e := by
    simp [Te, Tmap_apply]
  rw [h1]
  calc ‖∑ l, s l • At l e‖ ≤ ∑ l, ‖s l • At l e‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin i, ‖s‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_smul]
        calc ‖s l‖ * ‖At l e‖ ≤ ‖s l‖ * 1 := mul_le_mul_of_nonneg_left (hA l) (norm_nonneg _)
          _ ≤ ‖s‖ := by rw [mul_one]; exact norm_le_pi_norm s l
    _ = i * ‖s‖ := by simp

omit [Fintype ι] in
theorem Te_eq_zero {i : ℕ} (At : Fin i → (ι → Lie N)) (e : ι) (h : ∀ l, At l e = 0) :
    Te At e = 0 := by
  ext s
  simp [Te, Tmap_apply, h]

theorem contDiff_rrM_single (W : Lib.SUChart.Mat N) : ContDiff ℝ ∞ (Lib.SUChart.rrM N W) :=
  ContDiff.comp (g := fun q : Lie N × Lib.SUChart.Mat N => Lib.SUChart.rrM N q.2 q.1) (f := fun Y : Lie N => (Y, W))
    (Lib.SUChart.contDiff_rrM (N := N)) (contDiff_id.prodMk contDiff_const)

/-- Derivatives of the exponent along the slice. -/
theorem norm_iteratedFDeriv_slice_exponent_le {W : ι → SU N} {i n k : ℕ} {Bm : ℝ}
    (hBm : 0 ≤ Bm)
    (hB : ∀ (V : SU N) (j : ℕ), j ≤ n → ‖iteratedFDeriv ℝ j (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (At : Fin i → (ι → Lie N)) (hA : ∀ l e, ‖At l e‖ ≤ 1) (Es : Finset ι) (hEs : Es.card ≤ k)
    (hA0 : ∀ l e, e ∉ Es → At l e = 0) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun s : Fin i → ℝ => ∑ e, Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) 0‖ ≤
      k * Bm * (i : ℝ) ^ j := by
  have hsm : ∀ e, ContDiff ℝ ∞ (fun s : Fin i → ℝ => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) :=
    fun e => (contDiff_rrM_single ((W e : SU N) : Lib.SUChart.Mat N)).comp (Te At e).contDiff
  rw [iteratedFDeriv_fun_sum_apply (fun e _ => (hsm e).contDiffAt.of_le (by exact_mod_cast le_top))]
  have hterm : ∀ e, ‖iteratedFDeriv ℝ j
      (fun s : Fin i → ℝ => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) 0‖ ≤
        Bm * ‖Te At e‖ ^ j := by
    intro e
    have hr : ContDiff ℝ ∞ (fun Y : Lie N => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) Y) :=
      contDiff_rrM_single _
    have h1 := Lib.Taylor.iteratedFDeriv_comp_clm_at (n := j) (f := fun Y : Lie N => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) Y)
      (Te At e) (x := 0) (hr.contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl
    have h2 : (fun s : Fin i → ℝ => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) =
        (fun Y : Lie N => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) Y) ∘ (Te At e) := rfl
    rw [h2, h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : ‖iteratedFDeriv ℝ j (fun Y : Lie N => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) Y) ((Te At e) 0)‖
        ≤ Bm := by
      rw [map_zero]; exact hB (W e) j hj
    exact mul_le_mul h3 le_rfl (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans h3)
  refine (norm_sum_le _ _).trans ?_
  classical
  have hi0 : (0 : ℝ) ≤ (i : ℝ) ^ j := pow_nonneg (Nat.cast_nonneg i) _
  calc ∑ e, ‖iteratedFDeriv ℝ j
        (fun s : Fin i → ℝ => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) 0‖
      ≤ ∑ e, (if e ∈ Es then Bm * (i : ℝ) ^ j else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs with he
        · refine (hterm e).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _)
            (norm_Te_le At e fun l => hA l e) j) hBm)
        · refine (hterm e).trans ?_
          have h0 : ‖Te At e‖ = 0 := by
            rw [Te_eq_zero At e fun l => hA0 l e he]; exact ContinuousLinearMap.opNorm_zero
          rw [h0, zero_pow (by omega : j ≠ 0), mul_zero]
    _ = Es.card * (Bm * (i : ℝ) ^ j) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ k * Bm * (i : ℝ) ^ j := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hEs) hBm) hi0

/-- The derivatives of the integrand `exp(-γ ∑_e ρ(exp((T s)_e) W_e))` along the slice at `0`. -/
theorem norm_iteratedFDeriv_gH_slice_le {W : ι → SU N} {i n k : ℕ} {Bm γ : ℝ} (hγ : 1 ≤ γ)
    (hBm : 1 ≤ Bm) (hk : 1 ≤ k)
    (hB : ∀ (V : SU N) (j : ℕ), j ≤ n → ‖iteratedFDeriv ℝ j (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (At : Fin i → (ι → Lie N)) (hA : ∀ l e, ‖At l e‖ ≤ 1) (Es : Finset ι) (hEs : Es.card ≤ k)
    (hA0 : ∀ l e, e ∉ Es → At l e = 0) {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fun s : Fin i → ℝ =>
        gH N ι γ (Tmap At s, fun e => ((W e : SU N) : Lib.SUChart.Mat N))) 0‖ ≤
      m.factorial * gH N ι γ (0, fun e => ((W e : SU N) : Lib.SUChart.Mat N)) * (γ * k * Bm * i) ^ m := by
  have hsm : ∀ e, ContDiff ℝ ∞ (fun s : Fin i → ℝ => Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) :=
    fun e => (contDiff_rrM_single ((W e : SU N) : Lib.SUChart.Mat N)).comp (Te At e).contDiff
  have hf : ContDiffAt ℝ m (fun s : Fin i → ℝ => ∑ e, Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) 0 :=
    (ContDiff.sum fun e _ => hsm e).contDiffAt.of_le (by exact_mod_cast le_top)
  have h1 : 1 ≤ γ * k * Bm := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hγ this) hBm
  have hD : ∀ j, 1 ≤ j → j ≤ m → γ * ‖iteratedFDeriv ℝ j
      (fun s : Fin i → ℝ => ∑ e, Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e s)) 0‖ ≤
        (γ * k * Bm * i) ^ j := by
    intro j hj1 hjm
    have hb := norm_iteratedFDeriv_slice_exponent_le (W := W) (n := n) (k := k)
      (by linarith) hB At hA Es hEs hA0 hj1 (hjm.trans hm)
    calc _ ≤ γ * (k * Bm * (i : ℝ) ^ j) := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = (γ * k * Bm) * (i : ℝ) ^ j := by ring
      _ ≤ (γ * k * Bm) ^ j * (i : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by omega)) (pow_nonneg (Nat.cast_nonneg i) _)
      _ = _ := by rw [← mul_pow]
  have key := norm_iteratedFDeriv_exp_comp_le hf (by linarith : 0 ≤ γ) hD
  have e1 : (fun s : Fin i → ℝ => gH N ι γ (Tmap At s, fun e => ((W e : SU N) : Lib.SUChart.Mat N))) =
      fun y : Fin i → ℝ => Real.exp (-(γ * ∑ e, Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) (Te At e y))) := rfl
  rw [e1]
  refine key.trans (le_of_eq ?_)
  rw [show gH N ι γ (0, fun e => ((W e : SU N) : Lib.SUChart.Mat N)) =
    Real.exp (-(γ * ∑ e, Lib.SUChart.rrM N ((W e : SU N) : Lib.SUChart.Mat N) 0)) from rfl]
  simp only [map_zero]

end YMFlow.M1.Pointwise
