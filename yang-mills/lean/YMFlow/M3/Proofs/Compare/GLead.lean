module

public import YMFlow.Lib.Resolvent.PK2
public import YMFlow.M3.Proofs.Compare.Lead
public import YMFlow.M3.Proofs.Compare.Loc3

/-!
# l.compare: the lead of the field line (B:724)

The line of `𝒢 = 𝕊G̊_R𝕊* + O₀` minus its lead `gL` has the size `R⁻²R⁻¹` (`hs_glead`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent
open scoped ContDiff

variable {N : ℕ} {b : ℕ} {X : Lie N}

theorem gL_glob (hb : 0 < b) (X : Lie N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R → ∀ o (j : Fin 3) τ α β (x : Dir → ℝ),
    |gL b X o R j τ α β x| ≤ K * (R + enorm4 x) ^ 2 := by
  choose P hP using fun (j : Fin 3) (i i' : Dir) => (isCompact_closedBall (0 : Dir → ℝ) 5).exists_bound_of_continuousOn
    (contDiff_gsP j i i').continuous.continuousOn
  set K₁ : ℝ := ∑ j : Fin 3, ∑ i : Dir, ∑ i' : Dir, |P j i i'|
  have hK₁ : ∀ j i i', |P j i i'| ≤ K₁ := fun j i i' => by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i : Dir, ∑ i' : Dir, |P j i i'|) (fun _ _ => by positivity) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ i' : Dir, |P j i i'|) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun i' => |P j i i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i')
  have hK : 0 ≤ gsKM X * K₁ := mul_nonneg (gsKM_nonneg X) (by positivity)
  refine ⟨gsKM X * K₁, hK, fun R hR o j τ α β x => ?_⟩
  have hR0 : 0 < R := by linarith
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  have hz : (0 : ℝ) ≤ gsKM X * K₁ * (R + enorm4 x) ^ 2 := mul_nonneg hK (sq_nonneg _)
  by_cases hx : enorm4 x < 5 * R
  · rcases o with _ | i
    · rw [gL_none, abs_zero]; exact hz
    · rcases τ with τ | τ
      · unfold gL
        rw [if_pos hx]
        show |gsTl b τ * (gsM X j α β * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) * gsP j i τ.2.2 (R⁻¹ • x)| ≤ _
        obtain ⟨t0, t1⟩ := gsTl_bd hb τ
        have h1 : |gsP j i τ.2.2 (R⁻¹ • x)| ≤ K₁ := by
          refine le_trans ?_ ((le_abs_self _).trans (hK₁ j i τ.2.2))
          refine hP j i τ.2.2 _ (mem_closedBall_zero_iff.2 ((Lib.Poly.norm_le_enorm4 _).trans ?_))
          rw [YMFlow.Lib.Misc.enorm4_smul (inv_nonneg.2 hR0.le), inv_mul_le_iff₀ hR0]
          linarith
        have h2 : R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹ ≤ (R + enorm4 x) ^ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have h3 : R ^ (2 * (j : ℕ)) ≤ R ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
          have h4 : R ^ 2 ≤ (R + enorm4 x) ^ 2 := pow_le_pow_left₀ hR0.le (by linarith) 2
          have h5 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
          rw [h5] at h3
          exact h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (show 0 ≤ R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹ by positivity)]
        calc _ ≤ 1 * (gsKM X * (R + enorm4 x) ^ 2) * K₁ := by
              refine mul_le_mul (mul_le_mul t1 (mul_le_mul (gsM_le X j α β) h2 (by positivity) (gsKM_nonneg X)) (by positivity) zero_le_one) h1
                (abs_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (gsKM_nonneg X) (sq_nonneg _)))
          _ = _ := by ring
      · unfold gL
        rw [if_pos hx]
        exact (abs_zero (α := ℝ)).le.trans hz
  · unfold gL
    rw [if_neg hx, abs_zero]; exact hz

/-- The line of `𝕊G̊_R𝕊*` is its lead in the annulus. -/
theorem hs_gsl (hb : 0 < b) (X : Lie N) {Sz : ℝ → ℝ} {p : ℝ} (hS : ∀ R, 2 ≤ R → R ^ (-p) ≤ Sz R) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => sG (sGsKer b X R) - TwoVertices.lineLead b X (gL b X) R) Sz := by
  have hS0 : ∀ R, 2 ≤ R → 0 ≤ Sz R := fun R hR => (Real.rpow_nonneg (by linarith) _).trans (hS R hR)
  obtain ⟨hs2, ⟨Fn, hFn, -⟩, C, hC⟩ := hasSize_sGs hb X
  obtain ⟨K, hK, hL⟩ := gL_glob hb X
  refine ⟨hS0, ⟨fun _ _ _ _ _ _ _ => 0, fun R hR j s s' α β h1 h2 => ?_, fun _ _ _ _ =>
    ⟨hS0, 0, fun _ => 0, fun R _ j x _ _ => ⟨contDiffAt_const, fun q => ?_⟩⟩⟩, |C| + K + |p| + 2 + |C|, fun R hR j s s' α β => ?_⟩
  · rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_sub, lead_fc, gL_eq (τ := sType b s) _ j α β (by linarith)]
    rcases s with e | x <;> rcases s' with e' | x'
    · exact sub_eq_zero.2 (gs_coef_eq hb hR j e e' α β h1)
    · refine sub_eq_zero.2 ((sz_frame_zero (fun _ => rfl) j α β).trans rfl)
    · refine sub_eq_zero.2 ((sz_frame_zero (fun _ => rfl) j α β).trans rfl)
    · refine sub_eq_zero.2 ((sz_frame_zero (fun _ => rfl) j α β).trans rfl)
  · rw [show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; simp
  · rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_sub, lead_fc]
    set x := (jointSiteSites b).pos s - (jointSiteSites b).pos s'
    have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
    set Y := R + enorm4 x
    have hR0 : 0 < R := by linarith
    have hY : 1 ≤ Y := by simp only [Y]; linarith
    have hY0 : 0 < Y := by linarith
    set E := |C| + K + |p| + 2 + |C|
    have h1 : 1 ≤ Sz R * Y ^ |p| := by
      have a1 : 1 = R ^ (-p) * R ^ p := by rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
      have a2 : R ^ p ≤ Y ^ |p| := (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self p)).trans
        (Real.rpow_le_rpow hR0.le (by simp only [Y]; linarith) (abs_nonneg p))
      calc (1 : ℝ) = R ^ (-p) * R ^ p := a1
        _ ≤ Sz R * Y ^ |p| := mul_le_mul (hS R hR) a2 (Real.rpow_nonneg hR0.le _) (hS0 R hR)
    have h2 := hC R hR j s s' α β
    have hR2 : R ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h3 : C * R ^ (-2 : ℝ) * Y ^ C ≤ |C| * Y ^ (2 + |C|) := by
      have b1 : C * R ^ (-2 : ℝ) ≤ |C| := by
        have := mul_le_mul (le_abs_self C) hR2 (Real.rpow_nonneg hR0.le _) (abs_nonneg C)
        linarith
      exact mul_le_mul b1 (Real.rpow_le_rpow_of_exponent_le hY (by linarith [le_abs_self C])) (Real.rpow_nonneg hY0.le _) (abs_nonneg C)
    have h4 : |stl b (sType b s) * gL b X (sdr (sType b s)) R j (sType b s') α β x| ≤ K * Y ^ (2 + |C|) := by
      rw [abs_mul]
      refine ((mul_le_of_le_one_left (abs_nonneg _) (stl_bd hb _)).trans (hL R hR _ j _ α β x)).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hY (by linarith [abs_nonneg C])
    have h5 : (|C| + K) * Y ^ (2 + |C|) ≤ E * Sz R * Y ^ E := by
      have c1 : Y ^ (2 + |C|) ≤ Sz R * Y ^ |p| * Y ^ (2 + |C|) := le_mul_of_one_le_left (Real.rpow_nonneg hY0.le _) h1
      have c2 : Y ^ |p| * Y ^ (2 + |C|) ≤ Y ^ E := by
        rw [← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY (by simp only [E]; linarith [abs_nonneg C])
      have c3 : |C| + K ≤ E := by simp only [E]; linarith [abs_nonneg C, abs_nonneg p]
      have hE : 0 ≤ E := by simp only [E]; positivity
      calc (|C| + K) * Y ^ (2 + |C|) ≤ E * (Sz R * Y ^ |p| * Y ^ (2 + |C|)) := mul_le_mul c3 c1 (Real.rpow_nonneg hY0.le _) hE
        _ = E * Sz R * (Y ^ |p| * Y ^ (2 + |C|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c2 (mul_nonneg hE (hS0 R hR))
    have h6 := abs_sub (taylorCoeff j (fun t => (sG (sGsKer b X R)).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β))
      (stl b (sType b s) * gL b X (sdr (sType b s)) R j (sType b s') α β x)
    have h7 : C * R ^ (-2 : ℝ) * Y ^ C + K * Y ^ (2 + |C|) ≤ (|C| + K) * Y ^ (2 + |C|) := by rw [add_mul]; linarith
    linarith

/-- **The field line minus its lead.** -/
theorem hs_glead (hb : 0 < b) {G : ℝ → TKer N JLink JLink}
    (hG : IsClassO X (JSpace.joint.sites b) (JSpace.joint.sites b) (JSpace.joint.typ b) (JSpace.joint.typ b) 0 fun R => G R - sGsKer b X R) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => sG (G R) - TwoVertices.lineLead b X (gL b X) R) fun R => R ^ (-2 : ℝ) * R⁻¹ := by
  have e3 : ∀ R : ℝ, 2 ≤ R → R ^ (-2 : ℝ) * R⁻¹ = R ^ (-3 : ℝ) := fun R hR => by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add (by linarith)]; norm_num
  have h1 := hasSize_sG hb hG
  have h2 := hs_mono h1 (Sz' := fun R => R ^ (-2 : ℝ) * R⁻¹) (fun R hR => by rw [e3 R hR]; exact Real.rpow_nonneg (by linarith) _)
    zero_le_one fun R hR => by
      rw [e3 R hR, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 := hs_add h2 (hs_gsl hb X (p := 3) fun R hR => (e3 R hR).ge)
  refine Eq.mp (congrArg (fun F => TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) F _) (funext fun R => ?_)) h3
  rw [sG_sub]; abel

end YMFlow.M3.Proofs.Compare
