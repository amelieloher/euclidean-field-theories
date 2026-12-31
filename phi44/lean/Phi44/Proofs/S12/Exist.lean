module

public import Phi44.Proofs.S12.Exist.Sector
public import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Phi44.Proofs.S12.Exist.Symmetry

/-! Existence and uniqueness of the normalized wave response (e.ZR). The
full-space massive resolvent has a positive mean-gradient multiplier. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff

namespace Phi44.Proofs.S12Exist

variable {L : ℕ} [NeZero L]

private theorem gradPair_wave {μ : Measure (TorusField L)} [IsFiniteMeasure μ]
    {j : TorusSite L} {V : TorusField L → TorusSite L → ℂ}
    (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ) {b : ℂ}
    (hb : meanField μ V = fun i => b * waveCoeff j i) :
    l2InnerField μ (fun _ => waveCoeff j) V = b := by
  unfold l2InnerField
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    change (∑ i, conj (waveCoeff j i) * meanField μ V i) = b
    rw [hb]
    have he (i : TorusSite L) :
        conj (waveCoeff j i) * (b * waveCoeff j i) = b * (conj (waveCoeff j i) * waveCoeff j i) :=
      mul_left_comm _ _ _
    simp only [he, ← Finset.mul_sum, waveGrad_sum, mul_one]
  · exact fun i _ => ((hV i).integrable (by norm_num)).const_mul _

private theorem positive_mean_multiplier (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (j : TorusSite L)
    {s : ℝ} (hs : 0 < s) {U : TorusField L → ℂ} {V : TorusField L → TorusSite L → ℂ}
    (hU : IsFormResolvent (torusGibbs L mass g) Set.univ s (wave j) U V)
    {b : ℂ} (hb : meanField (torusGibbs L mass g) V = fun i => b * waveCoeff j i) :
    ∃ r : ℝ, 0 < r ∧ b = (r : ℂ) := by
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let x := hU.1.toLp (wave j)
  let u := hU.2.2.1.1.toLp U
  let v (i : TorusSite L) := (hU.2.2.1.2.1 i).toLp (fun φ => V φ i)
  let a := ∑ i, ‖v i‖ ^ 2
  let e := a + s * ‖u‖ ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : IsWeakGrad μ (wave j) (fun _ => waveCoeff j) := waveWeakGrad hU.1
  have hux : ⟪u, x⟫_ℂ = (e : ℂ) := by
    have hu := hU.2.2.2 U V (Set.mem_univ _) hU.2.2.1
    rw [l2InnerField_toLp hU.2.2.1.2.1 hU.2.2.1.2.1,
      l2Inner_toLp hU.2.2.1.1 hU.2.2.1.1, l2Inner_toLp hU.2.2.1.1 hU.1] at hu
    change (∑ i, ⟪v i, v i⟫_ℂ) + (s : ℂ) * ⟪u, u⟫_ℂ = ⟪u, x⟫_ℂ at hu
    rw [← hu]
    simp only [e, a, inner_self_eq_norm_sq_to_K, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_pow]
    rfl
  have hxu : ⟪x, u⟫_ℂ = (e : ℂ) := by
    rw [← inner_conj_symm x u, hux, Complex.conj_ofReal]
  have hb' : b = ((‖x‖ ^ 2 - s * e : ℝ) : ℂ) := by
    have hu := hU.2.2.2 (wave j) (fun _ => waveCoeff j) (Set.mem_univ _) hx
    rw [gradPair_wave hU.2.2.1.2.1 hb, l2Inner_toLp hU.1 hU.2.2.1.1,
      l2Inner_toLp hU.1 hU.1] at hu
    change b + (s : ℂ) * ⟪x, u⟫_ℂ = ⟪x, x⟫_ℂ at hu
    rw [hxu, inner_self_eq_norm_sq_to_K] at hu
    push_cast
    exact eq_sub_of_add_eq hu
  let r := ‖x‖ ^ 2 - s * e
  have hdefect : ‖x - (s : ℂ) • u‖ ^ 2 + s * a = r := by
    have hsquare : ‖x - (s : ℂ) • u‖ ^ 2 =
        ‖x‖ ^ 2 - s * e - s * e + s ^ 2 * ‖u‖ ^ 2 := by
      calc
        ‖x - (s : ℂ) • u‖ ^ 2 = (⟪x - (s : ℂ) • u, x - (s : ℂ) • u⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = _ := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            hxu, hux, Complex.conj_ofReal]
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
          change ((((‖x‖ : ℝ) : ℂ) ^ 2 - (s : ℂ) * (e : ℂ)) -
            (s : ℂ) * ((e : ℂ) - (s : ℂ) * ((‖u‖ : ℝ) : ℂ) ^ 2)).re = _
          simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
          ring
    rw [hsquare]
    dsimp only [r, e]
    ring
  have hr : 0 ≤ r := hdefect ▸ add_nonneg (sq_nonneg _) (mul_nonneg hs.le ha)
  refine ⟨r, hr.lt_of_ne ?_, hb'⟩
  intro hr0
  have hsq : ‖x - (s : ℂ) • u‖ ^ 2 = 0 := by
    have hh := mul_nonneg hs.le ha
    rw [← hr0] at hdefect
    linarith only [hdefect, hh, sq_nonneg ‖x - (s : ℂ) • u‖]
  have hxu' : x = (s : ℂ) • u :=
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq))
  have hb0 : b = 0 := by rw [hb', show ‖x‖ ^ 2 - s * e = r by rfl, ← hr0, Complex.ofReal_zero]
  let S (φ : TorusField L) : ℂ := sitePartial 0 (gibbsEnergy L mass g) φ
  have hS := score_memLp mass g hg hd (0 : TorusSite L)
  have hc : MemLp S 2 μ := Complex.ofRealCLM.comp_memLp' hS
  have hsu := meanGradient_eq_score (smoothEnergy mass g) hd hU.2.2.1 0 hS
  have hsx := meanGradient_eq_score (smoothEnergy mass g) hd hx 0 hS
  change meanField μ V 0 = l2Inner μ S U at hsu
  change meanField μ (fun _ => waveCoeff j) 0 = l2Inner μ S (wave j) at hsx
  rw [l2Inner_toLp hc hU.2.2.1.1] at hsu
  rw [l2Inner_toLp hc hU.1] at hsx
  change _ = ⟪hc.toLp S, u⟫_ℂ at hsu
  change _ = ⟪hc.toLp S, x⟫_ℂ at hsx
  rw [hb, hb0] at hsu
  have hz : (0 : ℂ) = ⟪hc.toLp S, u⟫_ℂ := (zero_mul (waveCoeff j 0)).symm.trans hsu
  rw [hxu', inner_smul_right, ← hz, mul_zero] at hsx
  exact waveCoeff_ne_zero j 0 (by
    simpa only [meanField, integral_const, probReal_univ, one_smul] using hsx)

private theorem full_resolvent (mass g : ℝ) (hd : HasGibbsDensity (gibbsEnergy L mass g))
    (j : TorusSite L) (hx : MemLp (wave j) 2 (torusGibbs L mass g))
    {s : ℝ} (hs : 0 < s) :
    ∃ U V, IsFormResolvent (torusGibbs L mass g) Set.univ s (wave j) U V ∧
      ∀ f G, IsFormResolvent (torusGibbs L mass g) Set.univ s (wave j) f G →
        U =ᵐ[torusGibbs L mass g] f ∧
          ∀ i, (fun φ => V φ i) =ᵐ[torusGibbs L mass g] fun φ => G φ i := by
  obtain ⟨U, V, hU, _, he, hu⟩ := solveForm (smoothEnergy mass g).continuous hd ⊤
    (by simpa only [Submodule.top_coe] using isClosed_univ) hs hx
  exact ⟨U, V, ⟨hx, Set.mem_univ _, hU, fun h K _ hh => he h K hh (Submodule.mem_top)⟩,
    fun f G hf => hu f G hf.2.2.1 (Submodule.mem_top)
      (fun h K hh _ => hf.2.2.2 h K (Set.mem_univ _) hh)⟩

private theorem responseAt (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (j : TorusSite L)
    (hx : MemLp (wave j) 2 (torusGibbs L mass g)) {R : ℝ} (hR : 0 < R) :
    ∃ A Z G, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G ∧
      ∀ A' Z' G', IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A' Z' G' →
        A = A' ∧ Z =ᵐ[torusGibbs L mass g] Z' ∧
          ∀ i, (fun φ => G φ i) =ᵐ[torusGibbs L mass g] fun φ => G' φ i := by
  let μ := torusGibbs L mass g
  let s := (R ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (pow_pos hR _)
  obtain ⟨U, V, hU, hu⟩ := full_resolvent mass g hd j hx hs
  obtain ⟨b, hb⟩ := meanField_wave_resolvent mass g j hU hu
  obtain ⟨r, hr, hbr⟩ := positive_mean_multiplier mass g hg hd j hs hU hb
  let A := r⁻¹
  have hA : 0 < A := inv_pos.mpr hr
  have hAr : (A : ℂ) * (r : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hr.ne'
  refine ⟨A, fun φ => (A : ℂ) * U φ, fun φ i => (A : ℂ) * V φ i, ⟨hA,
    weakGrad_const_mul hU.2.2.1 _, ?_, ?_⟩, ?_⟩
  · rw [meanField_const_mul, hb, hbr]
    funext i
    rw [← mul_assoc, hAr, one_mul]
  · intro f K hf
    rw [gradient_pairing_const_mul, pairing_const_mul]
    have he := hU.2.2.2 f K (Set.mem_univ _) hf
    change l2InnerField μ K V + (s : ℂ) * l2Inner μ f U = l2Inner μ f (wave j) at he
    linear_combination (A : ℂ) * he
  · intro A' Z' G' h'
    have hA' : (A' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h'.1.ne'
    let U' (φ : TorusField L) := (A' : ℂ)⁻¹ * Z' φ
    let V' (φ : TorusField L) (i : TorusSite L) := (A' : ℂ)⁻¹ * G' φ i
    have hU' : IsFormResolvent μ Set.univ s (wave j) U' V' := by
      refine ⟨hx, Set.mem_univ _, weakGrad_const_mul h'.2.1 _, fun f K _ hf => ?_⟩
      dsimp only [U', V']
      rw [gradient_pairing_const_mul, pairing_const_mul]
      have he := h'.2.2.2 f K hf
      change l2InnerField μ K G' + (s : ℂ) * l2Inner μ f Z' = (A' : ℂ) * l2Inner μ f (wave j) at he
      calc
        _ = (A' : ℂ)⁻¹ * (l2InnerField μ K G' + (s : ℂ) * l2Inner μ f Z') := by ring
        _ = _ := by rw [he, ← mul_assoc, inv_mul_cancel₀ hA', one_mul]
    obtain ⟨hUeq, hVeq⟩ := hu U' V' hU'
    have hm := congrFun (meanField_congr hVeq) (0 : TorusSite L)
    change meanField μ V 0 = meanField μ V' 0 at hm
    rw [hb, hbr] at hm
    dsimp only [V'] at hm
    rw [meanField_const_mul, h'.2.2.1, mul_left_inj' (waveCoeff_ne_zero j 0)] at hm
    have hAA' : (A : ℂ) = (A' : ℂ) := by
      have hh := congrArg Inv.inv hm
      simpa only [A, Complex.ofReal_inv, inv_inv] using hh
    have hreal : A = A' := Complex.ofReal_injective hAA'
    refine ⟨hreal, ?_, fun i => ?_⟩
    · filter_upwards [hUeq] with φ he
      rw [he, hAA']
      exact mul_inv_cancel_left₀ hA' _
    · filter_upwards [hVeq i] with φ he
      rw [he, hAA']
      exact mul_inv_cancel_left₀ hA' _

theorem _root_.Phi44.Proofs.responseFamilyExistsUnique_of (h : FlowDomain.Stmt) :
    ResponseFamily.ExistsUnique.Stmt := by
  intro L _ mass g hg j
  have hd := torusDensity h mass g hg (L := L)
  have hX : MemLp (wave j) 2 (torusGibbs L mass g) :=
    wave_memLp (fun i => by simpa only [pow_one] using torusPower_memLp mass g hg hd i 1) j
  refine ⟨hX, wave_sqNorm_pos hd j, ?_, ?_⟩
  · classical
    choose A Z G hresp _ using fun R : {R : ℝ // 0 < R} => responseAt mass g hg hd j hX R.2
    exact ⟨fun R => if hR : 0 < R then A ⟨R, hR⟩ else 0,
      fun R => if hR : 0 < R then Z ⟨R, hR⟩ else 0,
      fun R => if hR : 0 < R then G ⟨R, hR⟩ else 0,
      fun R hR => by simpa only [dite_eq_left hR] using hresp ⟨R, hR⟩⟩
  · intro A A' Z Z' G G' hA hA' R hR
    obtain ⟨a, z, v, _, hu⟩ := responseAt mass g hg hd j hX hR
    obtain ⟨e, ez, ev⟩ := hu _ _ _ (hA R hR)
    obtain ⟨e', ez', ev'⟩ := hu _ _ _ (hA' R hR)
    exact ⟨e.symm.trans e', ez.symm.trans ez', fun i => (ev i).symm.trans (ev' i)⟩

end Phi44.Proofs.S12Exist
