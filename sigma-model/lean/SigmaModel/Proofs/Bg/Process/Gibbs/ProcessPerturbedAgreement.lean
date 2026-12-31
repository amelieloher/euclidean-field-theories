module
public import SigmaModel.Statements.Bg.Process.Gibbs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Floor
/-!
# ProcessPerturbedAgreement

Intertwining by free-orbit interpolation and a factorial estimate.
This identifies the two realizations of the generator in Paper 1, L218–L226.
-/
public section
open Filter Set
open scoped NNReal Topology

namespace SigmaModel.Bg

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace
    ℝ Y]

private theorem c0_joint {A : ℝ≥0 → Y →L[ℝ] Y} (hA : IsProcessC0 Y A) {w : ℝ}
    (hb : ∀ t : ℝ≥0, ‖A t‖ ≤ Real.exp (w * t)) : Continuous fun p : ℝ≥0 × Y => A p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ≥0 × Y => Real.exp (w * p.1) * ‖p.2 - z‖ + ‖A p.1 z - A t z‖) (𝓝 (t,
      z)) (𝓝 0) := by
    have c1 : Continuous fun p : ℝ≥0 × Y => Real.exp (w * p.1) * ‖p.2 - z‖ + ‖A p.1 z - A t z‖ := by
      have := (hA.continuous z).comp (continuous_fst (X := ℝ≥0) (Y := Y))
      have := (this.sub (continuous_const (y := A t z))).norm
      refine Continuous.add ?_ this
      fun_prop
    simpa using c1.tendsto (t, z)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h1
  calc ‖A p.1 p.2 - A t z‖ = ‖A p.1 (p.2 - z) + (A p.1 z - A t z)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((A p.1).le_of_opNorm_le (hb _) _) le_rfl)

/-- right derivative of the interpolation -/
private theorem interp_deriv {A : ℝ≥0 → Y →L[ℝ] Y} (hA : IsProcessC0 Y A) {w : ℝ}
    (hb : ∀ t : ℝ≥0, ‖A t‖ ≤ Real.exp (w * t)) {P : ℝ≥0 → E →L[ℝ] E} (hP : IsProcessC0 E P)
    (K : E →L[ℝ] Y) (f : E) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t) {g h : E}
    (h1 : HasProcessGenerator P (P s.toNNReal f) g) (h2 : HasProcessGenerator A (K (P s.toNNReal f))
        (K (g + h))) :
    HasDerivWithinAt (fun r : ℝ => A (t - r).toNNReal (K (P r.toNNReal f))) (-A (t - s).toNNReal (K
        h)) (Ici s) s := by
  set z := P s.toNNReal f with hz
  have q1 : Tendsto (fun r : ℝ => r⁻¹ • (P r.toNNReal z - z)) (𝓝[>] 0) (𝓝 g) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (h1.mono Ioi_subset_Ici_self)
    refine this.congr fun r => ?_
    simp only [slope_def_module, sub_zero, Real.toNNReal_zero, hP.zero]; rfl
  have q2 : Tendsto (fun r : ℝ => r⁻¹ • (A r.toNNReal (K z) - K z)) (𝓝[>] 0) (𝓝 (K (g + h))) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (h2.mono Ioi_subset_Ici_self)
    refine this.congr fun r => ?_
    simp only [slope_def_module, sub_zero, Real.toNNReal_zero, hA.zero]; rfl
  have q3 : Tendsto (fun r : ℝ => K (r⁻¹ • (P r.toNNReal z - z)) - r⁻¹ • (A r.toNNReal (K z) - K z))
      (𝓝[>] 0) (𝓝 (-K h)) := by
    have := ((K.continuous.tendsto _).comp q1).sub q2
    simpa [map_add] using this
  have hshift : Tendsto (fun y : ℝ => y - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℝ => y - s) (𝓝 s) (𝓝 (s - s)) := (continuous_id.sub
        continuous_const).tendsto s
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_pos.mpr hy
  have q4 := q3.comp hshift
  have q5 : Tendsto (fun y : ℝ => (t - y).toNNReal) (𝓝[>] s) (𝓝 (t - s).toNNReal) :=
    ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).tendsto s).mono_left
        nhdsWithin_le_nhds
  have q6 := ((c0_joint hA hb).tendsto ((t - s).toNNReal, -K h)).comp (q5.prodMk_nhds q4)
  rw [← map_neg]
  refine HasDerivWithinAt.Ici_of_Ioi ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr ?_)
  refine q6.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with y hy
  have hy0 : 0 ≤ y := hs.trans hy.1.le
  have e1 : y.toNNReal = (y - s).toNNReal + s.toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hy.1.le) hs]; congr 1; ring
  have e2 : (t - s).toNNReal = (t - y).toNNReal + (y - s).toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hy.1.le)]; congr 1; ring
  have e3 : P y.toNNReal f = P (y - s).toNNReal z := by rw [e1, hP.add]; rfl
  have e4 : A (t - s).toNNReal (K z) = A (t - y).toNNReal (A (y - s).toNNReal (K z)) := by
    rw [e2, hA.add]
    rfl
  simp only [slope_def_module, Function.comp_apply]
  rw [e3, ← hz, e4, ← map_sub, ← map_smul, map_smul K, map_sub K, ← smul_sub]
  congr 2; abel

theorem ProcessPerturbedAgreement.proof : ProcessPerturbedAgreement.Stmt := by
  intro E Y _ _ _ _ P Q H J W w D hw hP hQ hH hP1 hb hD hinv hgen
  have hQb := fun t => (hb t).1
  have hHb := fun t => (hb t).2
  -- Volterra iteration on [0,T]
  have key : ∀ (T : ℝ≥0) (k : ℕ) (t : ℝ≥0), t ≤ T → ∀ f : E,
      ‖H t (J f) - J (Q t f)‖ ≤ 2 * Real.exp (w * T) * ‖J‖ * ‖f‖ * ((‖W‖ * t) ^ k /
          k.factorial) := by
    intro T k
    induction k with
    | zero =>
      intro t ht f
      have hexp : Real.exp (w * t) ≤ Real.exp (w * T) := by gcongr
      have a1 : ‖H t (J f)‖ ≤ Real.exp (w * T) * (‖J‖ * ‖f‖) :=
        ((H t).le_opNorm _).trans (mul_le_mul ((hHb t).trans hexp) (J.le_opNorm f) (norm_nonneg _)
            (Real.exp_pos _).le)
      have a2 : ‖J (Q t f)‖ ≤ ‖J‖ * (Real.exp (w * T) * ‖f‖) :=
        (J.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((Q t).le_of_opNorm_le ((hQb t).trans hexp) f) (norm_nonneg _))
      refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
      simp; ring
    | succ k ih =>
      intro t ht f
      refine hD.induction (P := fun f => ‖H t (J f) - J (Q t f)‖ ≤ 2 * Real.exp (w * T) * ‖J‖ *
          ‖f‖ * ((‖W‖ * t) ^ (k + 1) / (k + 1).factorial)) ?_ ?_ f
      · intro f hf
        set C := 2 * Real.exp (w * T) * ‖J‖ * ‖f‖ with hC
        have hC0 : 0 ≤ C := by positivity
        let F : ℝ → Y := fun r => H (t - r).toNNReal (J (P r.toNNReal f)) - J (Q (t - r).toNNReal (P
            r.toNNReal f))
        have hd : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt F
            (-(H (t - s).toNNReal (J (W (P s.toNNReal f))) - J (Q (t - s).toNNReal (W (P s.toNNReal
                f))))) (Ici s) s := by
          intro s hs
          obtain ⟨g, g1, g2, g3⟩ := hgen _ (hinv s.toNNReal f hf)
          have d1 := interp_deriv hH hHb hP J f hs.1 hs.2 g1 g3
          have d2 := J.hasFDerivAt.comp_hasDerivWithinAt s
            (interp_deriv hQ hQb hP (ContinuousLinearMap.id ℝ E) f hs.1 hs.2 g1 g2)
          refine (d1.sub d2).congr_deriv ?_
          rw [map_neg]
          show _ = -(_ - J (Q (t - s).toNNReal (W (P s.toNNReal f))))
          simp only [ContinuousLinearMap.id_apply]
          abel
        have hcF : Continuous F := by
          have c1 : Continuous fun r : ℝ => (t - r).toNNReal := continuous_real_toNNReal.comp
              (continuous_const.sub continuous_id)
          have c2 : Continuous fun r : ℝ => P r.toNNReal f := (hP.continuous f).comp
              continuous_real_toNNReal
          exact ((c0_joint hH hHb).comp (c1.prodMk (J.continuous.comp c2))).sub
            (J.continuous.comp ((c0_joint hQ hQb).comp (c1.prodMk c2)))
        have h0 : F 0 = H t (J f) - J (Q t f) := by simp [F, hP.zero]
        have h1 : F t = 0 := by simp [F, hH.zero, hQ.zero]
        have hB : ∀ x : ℝ, HasDerivAt (fun r : ℝ => C * ((‖W‖ * t) ^ (k + 1) / (k + 1).factorial) -
            C * ((‖W‖ * (t - r)) ^ (k + 1) / (k + 1).factorial))
            (C * ‖W‖ * ((‖W‖ * (t - x)) ^ k / k.factorial)) x := by
          intro x
          have a : HasDerivAt (fun r : ℝ => ‖W‖ * (t - r)) (‖W‖ * (0 - 1)) x := ((hasDerivAt_const x
              (t : ℝ)).sub (hasDerivAt_id x)).const_mul _
          have b := (((a.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).const_mul C).const_sub (C *
              ((‖W‖ * t) ^ (k + 1) / (k + 1).factorial))
          refine b.congr_deriv ?_
          rw [Nat.factorial_succ]; push_cast
          have : ((k : ℝ) + 1) ≠ 0 := by positivity
          have : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp; ring
        have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := (t : ℝ))
          (f := fun r => F r - F 0) (hcF.sub continuous_const).continuousOn
          (fun s hs => (hd s hs).sub_const _) (by simp) hB (fun s hs => ?_) (x := t) ⟨t.2, le_rfl⟩
        · rw [h1, zero_sub, norm_neg, h0] at hfin
          refine hfin.trans (le_of_eq ?_)
          simp
        · have hsn : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)
          have hle : (t - s).toNNReal ≤ T := by
            refine le_trans ?_ ht
            rw [Real.toNNReal_le_iff_le_coe]; linarith [hs.1]
          have := ih (t - s).toNNReal hle (W (P s.toNNReal f))
          rw [norm_neg]
          refine this.trans ?_
          rw [hsn]
          have hWP : ‖W (P s.toNNReal f)‖ ≤ ‖W‖ * ‖f‖ :=
            (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (by simpa using (P _).le_of_opNorm_le (hP1 _) f) (norm_nonneg _))
          have hpos : 0 ≤ (‖W‖ * (t - s)) ^ k / k.factorial :=
            div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hs.2.le)) _) (by
                positivity)
          calc 2 * Real.exp (w * T) * ‖J‖ * ‖W (P s.toNNReal f)‖ * ((‖W‖ * (t - s)) ^ k /
              k.factorial)
              ≤ 2 * Real.exp (w * T) * ‖J‖ * (‖W‖ * ‖f‖) * ((‖W‖ * (t - s)) ^ k / k.factorial) := by
                  gcongr
            _ = _ := by rw [hC]; ring
      · refine isClosed_le ?_ ?_ <;> fun_prop
  intro t f
  have hlim : Tendsto (fun k : ℕ => 2 * Real.exp (w * t) * ‖J‖ * ‖f‖ * ((‖W‖ * t) ^ k /
      k.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (‖W‖ * (t : ℝ))).const_mul (2 *
        Real.exp (w * t) * ‖J‖ * ‖f‖)
  have := ge_of_tendsto hlim (Eventually.of_forall fun k => key t k t le_rfl f)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end SigmaModel.Bg
