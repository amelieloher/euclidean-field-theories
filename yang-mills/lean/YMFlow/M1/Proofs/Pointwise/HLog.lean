module

public import YMFlow.M1.Proofs.Pointwise.HSlice
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]

/-- The matrices `W x e` of `SU(N)` as a family of matrices. -/
def matOf (W : α → ι → SU N) : α → ι → Lib.SUChart.Mat N := fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)

omit [Fintype ι] [MeasurableSpace α] in
theorem isSU_matOf (W : α → ι → SU N) : IsSU (matOf W) := fun x e => ⟨W x e, rfl⟩

/-- The derivatives of `Φ ∘ T` at `0`. -/
theorem norm_iteratedFDeriv_PhiT_le (P : Measure α) [IsProbabilityMeasure P] {γ Bm : ℝ} {i n k : ℕ}
    (hγ : 1 ≤ γ) (hBm : 1 ≤ Bm) (hk : 1 ≤ k) {W : α → ι → SU N}
    (hW : AEStronglyMeasurable (matOf W) P)
    (hB : ∀ (V : SU N) (j : ℕ), j ≤ n → ‖iteratedFDeriv ℝ j (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (At : Fin i → (ι → Lie N)) (hA : ∀ l e, ‖At l e‖ ≤ 1) (Es : Finset ι) (hEs : Es.card ≤ k)
    (hA0 : ∀ l e, e ∉ Es → At l e = 0) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun s : Fin i → ℝ => Phi P γ (matOf W) (Tmap At s)) 0‖ ≤
      j.factorial * Phi P γ (matOf W) 0 * (γ * k * Bm * i) ^ j := by
  obtain ⟨hsm, hder⟩ := Phi_smooth P γ hW (isSU_matOf W) n
  have h0 : (0 : ι → Lie N) ∈ Metric.ball (0 : ι → Lie N) 1 := Metric.mem_ball_self one_pos
  have hPhi : ContDiffAt ℝ j (Phi P γ (matOf W)) (Tmap At 0) := by
    rw [map_zero]
    exact ((hsm.contDiffAt (Metric.isOpen_ball.mem_nhds h0)).of_le (by exact_mod_cast hj))
  rw [show (fun s : Fin i → ℝ => Phi P γ (matOf W) (Tmap At s)) =
    Phi P γ (matOf W) ∘ (Tmap At) from rfl, Lib.Taylor.iteratedFDeriv_comp_clm_at (Tmap At) hPhi le_rfl,
    map_zero, hder 0 h0 j hj]
  set v : α → ContinuousMultilinearMap ℝ (fun _ : Fin j => (ι → Lie N)) ℝ :=
    fun x => iteratedFDeriv ℝ j (fun b => gH N ι γ (b, matOf W x)) 0 with hv
  have hmeas : AEStronglyMeasurable v P :=
    aestronglyMeasurable_iteratedFDeriv_slice (contDiff_gH (N := N) (ι := ι) γ) (matOf W) hW j 0
  obtain ⟨B, hB'⟩ := exists_bound_gH (N := N) (ι := ι) γ j
  have hg : ∀ x, ‖(v x).compContinuousLinearMap (fun _ => Tmap At)‖ ≤
      j.factorial * gH N ι γ (0, matOf W x) * (γ * k * Bm * i) ^ j := by
    intro x
    have hgx : ContDiffAt ℝ j (fun b => gH N ι γ (b, matOf W x)) (Tmap At 0) :=
      ((contDiff_gH (N := N) (ι := ι) γ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le
        (by exact_mod_cast le_top)
    have := Lib.Taylor.iteratedFDeriv_comp_clm_at (Tmap At) hgx (i := j) (by simp)
    rw [map_zero] at this
    have e : (v x).compContinuousLinearMap (fun _ => Tmap At) =
        iteratedFDeriv ℝ j (fun s : Fin i → ℝ => gH N ι γ (Tmap At s, matOf W x)) 0 := this.symm
    rw [e]
    exact norm_iteratedFDeriv_gH_slice_le hγ hBm hk hB At hA Es hEs hA0 hj
  have hgi : Integrable (fun x => j.factorial * gH N ι γ (0, matOf W x) * (γ * k * Bm * i) ^ j) P := by
    have hmx : AEStronglyMeasurable (fun x => gH N ι γ (0, matOf W x)) P :=
      (contDiff_gH (N := N) (ι := ι) γ).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk hW)
    refine ((Integrable.of_bound hmx (Real.exp (|γ| * (2 * Fintype.card ι)))
      (Filter.Eventually.of_forall fun x => ?_)).const_mul _).mul_const _
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < gH N ι γ (0, matOf W x) from Real.exp_pos _)]
    exact (gH_bounds (isSU_matOf W x) γ 0).2
  refine (norm_integral_compCLM_le P (Tmap At) v hmeas (B := B) (fun x =>
    hB' (matOf W x) (isSU_matOf W x) 0 (by simp)) hgi hg).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul]
  rfl

theorem norm_single_le_one {i : ℕ} (l : Fin i) : ‖(Pi.single l (1 : ℝ) : Fin i → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l' => ?_
  by_cases h : l' = l
  · subst h; simp
  · simp [h]

/-- The `i`-th derivative of `log Φ` in the directions `At` supported on at most `k` links. -/
theorem abs_iteratedFDeriv_log_Phi_le (P : Measure α) [IsProbabilityMeasure P] {γ Bm : ℝ}
    {i n k : ℕ} (hγ : 1 ≤ γ) (hBm : 1 ≤ Bm) (hk : 1 ≤ k) {W : α → ι → SU N}
    (hW : AEStronglyMeasurable (matOf W) P)
    (hB : ∀ (V : SU N) (j : ℕ), j ≤ n → ‖iteratedFDeriv ℝ j (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (At : Fin i → (ι → Lie N)) (hA : ∀ l e, ‖At l e‖ ≤ 1) (Es : Finset ι) (hEs : Es.card ≤ k)
    (hA0 : ∀ l e, e ∉ Es → At l e = 0) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    |iteratedFDeriv ℝ i (fun a => Real.log (Phi P γ (matOf W) a)) 0 At| ≤
      i.factorial * (∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j Real.log 1‖) *
        (i * (γ * k * Bm * i)) ^ i := by
  obtain ⟨hsm, -⟩ := Phi_smooth P γ hW (isSU_matOf W) n
  have h0 : (0 : ι → Lie N) ∈ Metric.ball (0 : ι → Lie N) 1 := Metric.mem_ball_self one_pos
  have hPhi : ContDiffAt ℝ i (Phi P γ (matOf W)) 0 :=
    (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds h0)).of_le (by exact_mod_cast hin)
  have hpos : ∀ a, 0 < Phi P γ (matOf W) a := fun a => Phi_pos P γ hW (isSU_matOf W) a
  set Φ0 := Phi P γ (matOf W) 0 with hΦ0
  set T := Tmap At with hT
  set Ψ : (Fin i → ℝ) → ℝ := fun s => Φ0⁻¹ * Phi P γ (matOf W) (T s) with hΨ
  have hPhiT : ContDiffAt ℝ i (fun s : Fin i → ℝ => Phi P γ (matOf W) (T s)) 0 := by
    have : ContDiffAt ℝ i (Phi P γ (matOf W)) (T 0) := by rw [map_zero]; exact hPhi
    exact this.comp (0 : Fin i → ℝ) T.contDiff.contDiffAt
  have hΨc : ContDiffAt ℝ i Ψ 0 := hPhiT.const_smul Φ0⁻¹
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨ, map_zero]; exact inv_mul_cancel₀ (hpos 0).ne'
  have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j Ψ 0‖ ≤ (i * (γ * k * Bm * i)) ^ j := by
    intro j hj1 hji
    have e : Ψ = Φ0⁻¹ • (fun s : Fin i → ℝ => Phi P γ (matOf W) (T s)) := rfl
    rw [e, iteratedFDeriv_const_smul_apply (hPhiT.of_le (by exact_mod_cast hji)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos 0))]
    have hb := norm_iteratedFDeriv_PhiT_le P hγ hBm hk hW hB At hA Es hEs hA0 (j := j)
      (hji.trans hin)
    calc Φ0⁻¹ * ‖iteratedFDeriv ℝ j (fun s : Fin i → ℝ => Phi P γ (matOf W) (T s)) 0‖
        ≤ Φ0⁻¹ * (j.factorial * Φ0 * (γ * k * Bm * i) ^ j) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (hpos 0).le)
      _ = j.factorial * (γ * k * Bm * i) ^ j := by
          have hne : Φ0 ≠ 0 := (hpos 0).ne'
          rw [show Φ0⁻¹ * (j.factorial * Φ0 * (γ * k * Bm * i) ^ j) =
            (Φ0⁻¹ * Φ0) * (j.factorial * (γ * k * Bm * i) ^ j) by ring, inv_mul_cancel₀ hne, one_mul]
      _ ≤ (i : ℝ) ^ j * (γ * k * Bm * i) ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ?_ _)
          · calc (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
              _ ≤ (i : ℝ) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hji) j
          · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            have : 0 ≤ Bm := by linarith
            positivity
      _ = _ := (mul_pow _ _ _).symm
  have hlog := norm_iteratedFDeriv_log_comp_le hΨc hΨ0 hD
  have hG : ContDiffAt ℝ i (fun a => Real.log (Phi P γ (matOf W) a)) (T 0) := by
    rw [map_zero]
    exact (Real.contDiffAt_log.2 (hpos 0).ne').comp (0 : ι → Lie N) hPhi
  have hlogΨ : ContDiffAt ℝ i (fun s => Real.log (Ψ s)) 0 :=
    (Real.contDiffAt_log.2 (by rw [hΨ0]; exact one_ne_zero)).comp (0 : Fin i → ℝ) hΨc
  have e1 := Lib.Taylor.iteratedFDeriv_comp_clm_at (n := i) T hG le_rfl
  have e2 : (fun a => Real.log (Phi P γ (matOf W) a)) ∘ T = fun s => Real.log (Ψ s) + Real.log Φ0 := by
    funext s
    have hΨs : 0 < Ψ s := mul_pos (inv_pos.2 (hpos 0)) (hpos _)
    simp only [Function.comp, hΨ]
    rw [Real.log_mul (inv_pos.2 (hpos 0)).ne' (hpos _).ne', Real.log_inv]
    ring
  have e3 : iteratedFDeriv ℝ i (fun a => Real.log (Phi P γ (matOf W) a)) 0 At =
      iteratedFDeriv ℝ i (fun s => Real.log (Ψ s)) 0 (fun l => Pi.single l 1) := by
    have h := congrArg (fun F => F (fun l : Fin i => (Pi.single l (1 : ℝ) : Fin i → ℝ))) e1
    have hTu : ∀ l : Fin i, T (Pi.single l 1) = At l := Tmap_single At
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hTu] at h
    rw [← h, e2, Lib.Taylor.iteratedFDeriv_add_const_at (by omega) hlogΨ]
  rw [e3]
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ i (fun s => Real.log (Ψ s)) 0).le_opNorm _).trans ?_
  have hp : ∏ l : Fin i, ‖(Pi.single l (1 : ℝ) : Fin i → ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun l _ => norm_single_le_one l)
  calc _ ≤ ‖iteratedFDeriv ℝ i (fun s => Real.log (Ψ s)) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hlog

end YMFlow.M1.Pointwise
