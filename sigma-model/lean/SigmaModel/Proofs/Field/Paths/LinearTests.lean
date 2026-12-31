module

public import SigmaModel.Proofs.Field.Paths.LimitMoments

/-! Linearity of the tested field in `FieldCutoffPaths` (L8280, L8293, L8297). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

private theorem heat_add_smul {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (v c : ℝ) (x : E2) :
    planeHeat v (f + c • g) x = planeHeat v f x + c * planeHeat v g x := by
  by_cases hv : 0 < v
  · obtain ⟨_, _, H⟩ := Bg.PlaneHeat.proof
    have h1 := (H f hf).1 v hv x
    have h2 := ((H g hg).1 v hv x).const_mul c
    simp only [planeHeat, hv, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    change (∫ y, Bg.planeHeatKernel v (x - y) * (f y + c * g y)) =
      (∫ y, Bg.planeHeatKernel v (x - y) * f y) + ∫ y, c * (Bg.planeHeatKernel v (x - y) * g y)
    exact (show _ = _ from (integral_congr_ae (ae_of_all _ fun y => by ring))).trans
      (integral_add h1 h2)

  · simp [planeHeat, hv]

theorem kernel_add_smul {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : E2 → ℝ) (t c : ℝ) :
    limitKernel h t (f + c • g) = limitKernel h t f + c • limitKernel h t g := by
  funext z
  have hmass : (∫ x, (f + c • g) x) = (∫ x, f x) + c * (∫ x, g x) := by
    change (∫ x, f x + c * g x) = _
    rw [integral_add hf (hg.const_mul c), integral_const_mul]
  simp only [limitKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∫ x, f x + c * g x) = _ from hmass]
  split
  · rw [heat_add_smul hf hg]
    ring
  · ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}

theorem limitField_add_smul (hd : IsLimitData P E W) {h f g : E2 → ℝ} {t : ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (ha : MemLp (limitKernel h t f) 2 volume) (hb : MemLp (limitKernel h t g) 2 volume)
    (c : ℝ) :
    limitField E W h t (f + c • g) =ᵐ[P]
      fun o => limitField E W h t f o + c • limitField E W h t g o := by
  obtain ⟨-, -, -, -, hlin, -⟩ :=
    Bg.NoiseOfCharFun.proof P n E W hd.measurable_dir hd.measurable_noise hd.charFun
  have hw := hlin ⟨_, ha⟩ ⟨_, hb⟩ c
  change W (limitKernel h t f + c • limitKernel h t g) =ᵐ[P] _ at hw
  filter_upwards [hw] with o ho
  simp only [limitField, kernel_add_smul hf hg, ho, inner_add_right, real_inner_smul_right,
    add_smul, mul_smul, smul_sub, smul_add, smul_comm c (√2 : ℝ)]
  abel

private theorem kernel_zero (h : E2 → ℝ) (t : ℝ) : limitKernel h t 0 = 0 := by
  funext z
  simp [limitKernel, planeHeat]

theorem limitField_zero (hd : IsLimitData P E W) {h : E2 → ℝ} {t : ℝ} :
    limitField E W h t 0 =ᵐ[P] 0 := by
  obtain ⟨-, -, -, -, hlin, -⟩ :=
    Bg.NoiseOfCharFun.proof P n E W hd.measurable_dir hd.measurable_noise hd.charFun
  have hw : W 0 =ᵐ[P] fun o => W 0 o + W 0 o := by
    change W (fun _ => (0 : ℝ)) =ᵐ[P] _
    simpa using hlin ⟨0, MemLp.zero⟩ ⟨0, MemLp.zero⟩ 1
  filter_upwards [hw] with o ho
  have hz : W 0 o = 0 := by
    nth_rw 1 [← add_zero (W 0 o)] at ho
    exact (add_left_cancel ho).symm
  simp [limitField, kernel_zero, hz]

theorem limitField_smul (hd : IsLimitData P E W) {h f : E2 → ℝ} {t : ℝ}
    (hf : Integrable f) (ha : MemLp (limitKernel h t f) 2 volume) (c : ℝ) :
    limitField E W h t (c • f) =ᵐ[P] fun o => c • limitField E W h t f o := by
  have hz : MemLp (limitKernel h t 0) 2 volume := kernel_zero h t ▸ MemLp.zero
  filter_upwards [limitField_add_smul hd (integrable_zero E2 ℝ volume) hf hz ha c,
    limitField_zero (h := h) (t := t) hd] with o ho ho'
  simpa only [zero_add, Pi.zero_apply, ho'] using ho

theorem limitField_finset_smul {ι : Type*} (hd : IsLimitData P E W)
    {h : E2 → ℝ} (hh : IsAnchorWeight h) {t T ρ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hρ : 0 < ρ)
    (I : Finset ι) (f : ι → E2 → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ I, MemLp (f i) 2 volume) (hs : ∀ i ∈ I, ∀ x, ρ < ‖x‖ → f i x = 0) :
    limitField E W h t (∑ i ∈ I, c i • f i) =ᵐ[P]
      fun o => ∑ i ∈ I, c i • limitField E W h t (f i) o := by
  classical
  have hT := ht.1.trans ht.2
  obtain ⟨_, _, H⟩ := FieldPast.proof h hh T ρ hT hρ
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (show limitField E W h t 0 =ᵐ[P] (fun _ => 0) from limitField_zero hd)
  | insert i I hi ih =>
    have hf' j (hj : j ∈ I) := hf j (Finset.mem_insert_of_mem hj)
    have hs' j (hj : j ∈ I) := hs j (Finset.mem_insert_of_mem hj)
    have hsum : MemLp (∑ j ∈ I, c j • f j) 2 volume :=
      memLp_finsetSum' _ fun j hj => (hf' j hj).const_smul _
    have hsup x (hx : ρ < ‖x‖) : (∑ j ∈ I, c j • f j) x = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_eq_zero fun j hj => by rw [hs' j hj x hx, smul_zero]
    have hfi := hf i (Finset.mem_insert_self i I)
    have hsi := hs i (Finset.mem_insert_self i I)
    rw [Finset.sum_insert hi, add_comm]
    filter_upwards [ih hf' hs',
      limitField_add_smul hd (integrable_supported hsum hsup) (integrable_supported hfi hsi)
        (H _ hsum hsup t ht).1 (H _ hfi hsi t ht).1 (c i)] with o ho1 ho2
    rw [ho2, ho1, Finset.sum_insert hi, add_comm]

end SigmaModel.FieldPaths
