module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Stiff.ClockRatios.Parts
import SigmaModel.Proofs.Stiff.RatioEstimate.Proof
import SigmaModel.Proofs.Stiff.JetStep.Closed
import SigmaModel.Proofs.Drift.Schur.Proof

/-!
# `ClockRatios`

P2:L2995–3032. The common ratio is the fixed point of the affine normalization, which exists by
`ReferenceRatioEstimate` and the intermediate value theorem. `ReferenceJetStep` at this ratio
gives the next reference kernel, `CompactJetRecurrence` the next jet errors, and the rate of the
trajectory the increment of the strength.

The two sources ask a bound of the incoming kernel with a constant fixed before the weights of
the jets; it is taken from the jets and the trajectory with the constant `max Creg (2B+1)`.
-/

public section

namespace SigmaModel

open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact SigmaModel.ReferenceJetStep
  SigmaModel.ClockRatios
open scoped ENNReal Matrix

theorem ClockRatios.proof : ClockRatios.Stmt := by
  intro d hd φ hφ F rate hrate
  obtain ⟨hR, hR0, hRlt, HR⟩ := ReferenceRatioEstimate.proof φ hφ F d hd rate hrate
  obtain ⟨hJ, hJ0, _, HJ⟩ := ReferenceJetStep.proof φ hφ F d hd rate hrate
  obtain ⟨cS, hS, hcS, hhS, HS⟩ := DriftSchurBounds.proof φ hφ F
  obtain ⟨h₀, hh₀, le_R, le_J, le_S, le_c⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ hR ∧ h₀ ≤ hJ ∧
      h₀ ≤ hS ∧ h₀ ≤ cS := by
    refine ⟨min hR (min hJ (min hS cS)), lt_min hR0 (lt_min hJ0 (lt_min hhS hcS)), ?_, ?_,
      ?_, ?_⟩ <;> simp
  refine ⟨h₀, hh₀, le_R.trans_lt hRlt, fun h hh hhh₀ => ?_⟩
  obtain ⟨LR, _, HRL⟩ := HR h h hh (hhh₀.trans le_R) hh (hhh₀.trans le_R)
  obtain ⟨LJ, _, HJL⟩ := HJ h h hh (hhh₀.trans le_J) hh (hhh₀.trans le_J)
  obtain ⟨εS, _, hεS, _, LS, HSL⟩ := HS h hh (hhh₀.trans le_S)
  obtain ⟨L₀, h10, hLR, hLJ, hLS⟩ : ∃ L₀ : ℕ, 10 ≤ L₀ ∧ LR ≤ L₀ ∧ LJ ≤ L₀ ∧ LS ≤ L₀ :=
    ⟨max 10 (max LR (max LJ LS)), by omega, by omega, by omega, by omega⟩
  refine ⟨L₀, by omega, fun L _ hL κ₀ polys T Mp α ζ B ρ htraj Creg hCreg => ?_⟩
  have hB : 0 < B := zero_lt_one.trans_le htraj.constants.1
  have hρ : 0 < ρ := htraj.constants.2.1
  obtain ⟨Creg', hCr, hCB, hC0⟩ : ∃ C : ℝ, Creg ≤ C ∧ 2 * B + 1 ≤ C ∧ 0 < C :=
    ⟨max Creg (2 * B + 1), le_max_left _ _, le_max_right _ _, lt_max_of_lt_left hCreg⟩
  obtain ⟨CLr, cr, tr, hCLr, hcr, htr, _, Hr⟩ := HRL L (hLR.trans hL) B Creg' hB hC0
  obtain ⟨CLj, cj, tj, hCLj, hcj, htj, _, Hj⟩ := HJL L (hLJ.trans hL) B Creg' hB hC0
  have hbounds : ∀ i, IsForm F (κ₀ i) ∧ IsDriftJetLocal (max h h) (T i) ∧
      driftSeriesNorm (max h h) (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧ |α i| + |ζ i| ≤ B := by
    rw [max_self]
    exact fun i => ⟨htraj.forms i, htraj.jets i⟩
  obtain ⟨C, hCj, hCr4, hCpos⟩ : ∃ C : ℝ, CLj ≤ C ∧ 2 * B + 4 * CLr ≤ C ∧ 0 < C :=
    ⟨max CLj (2 * B + 4 * CLr), le_max_left _ _, le_max_right _ _, lt_max_of_lt_left hCLj⟩
  obtain ⟨e, tR, he1, htR, Hrec⟩ := jet_weights C hCpos
  obtain ⟨E, hE, hE2, hE4, hE6⟩ : ∃ E : ℝ, 1 ≤ E ∧ e 2 ≤ E ∧ e 4 ≤ E ∧ e 6 ≤ E := by
    have := he1 2
    have := he1 4
    have := he1 6
    exact ⟨e 2 + e 4 + e 6, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨e, B + CLr * (3 * E + 1), max (2 * B + 1) CLj, he1,
    add_pos hB (mul_pos hCLr (by linarith)), ?_⟩
  intro r hrφ hrF hrh hrh₁ hrL hrκ hrT hre hCL _
  subst φ F h L κ₀ T e
  obtain ⟨hCLB, hCLj'⟩ := max_le_iff.1 hCL
  obtain ⟨τ, hτ, Hsmall⟩ := exists_smallness (B := B) (E := E) (CLr := CLr) (CLj := CLj)
    htr htj htR hεS
  refine ⟨max 1 τ⁻¹, min cr cj, le_max_left _ _, lt_min hcr hcj, ?_⟩
  intro g' hg hgL hrem b hb hexp k I' κ hstep hsymU href hK haff hjets hfirst W K₁ hW hcont
  have hb0 : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = b⁻¹ := ⟨_, rfl⟩
  have ht : 0 < t := htdef ▸ inv_pos.2 hb0
  have hbt : b * t = 1 := by rw [htdef, mul_inv_cancel₀ hb0.ne']
  obtain ⟨ttr, ttj, ttR, thalf, sE, sε, sr, sj⟩ := Hsmall t ht (by
    rw [htdef]
    exact inv_le_of_inv_le₀ hτ ((le_max_right _ _).trans hb))
  have ht1 : t ≤ 1 := by linarith
  have habs : |t| ≤ 1 := by rwa [abs_of_pos ht]
  -- the incoming kernel
  unfold ClockRules.Jets at hjets
  rw [hrh₁, ← htdef] at hjets
  obtain ⟨j2, j4, j6⟩ := hjets
  obtain ⟨_, _, hsκ, hz, hsym, _⟩ := href
  have hform : IsForm r.F (r.κ₀ k) := htraj.forms k
  obtain ⟨S⟩ := scalarSeries_exists hB.le (htraj.jets k).1 (htraj.jets k).2.1
    (htraj.trajectory k).2.2.1 (htraj.trajectory k).2.2.2.1 (htraj.trajectory k).2.2.2.2.1
  obtain ⟨S'⟩ := scalarSeries_exists hB.le (htraj.jets (k + 1)).1 (htraj.jets (k + 1)).2.1
    (htraj.trajectory (k + 1)).2.2.1 (htraj.trajectory (k + 1)).2.2.2.1
    (htraj.trajectory (k + 1)).2.2.2.2.1
  have series_zero {i : ℕ} (V : ScalarSeries (r.T i) r.h B) : V.k 0 = r.κ₀ i := by
    have h1 := (htraj.trajectory i).2.1
    rw [V.eq 0] at h1
    funext y
    simpa [convKer] using congrFun (congrFun h1 0) y
  obtain ⟨u₂, hu₂0, hu₂E, hu₂e, hu₂k, hu₂n⟩ := incoming_error S ht htraj.constants.1 hE
    (he1 2) hE2 haff
    (fun hk y => by
      rw [hk]
      exact (htraj.zero t).1 y)
    (fun hk => by
      have h1 := hfirst hk
      rwa [Real.rpow_neg hb0.le, ← Real.inv_rpow hb0.le, ← htdef] at h1)
    j2
  have h40 : 0 ≤ r.e 4 * t ^ (3 / 2 : ℝ) :=
    mul_nonneg (zero_le_one.trans (he1 4)) (Real.rpow_nonneg ht.le _)
  have h60 : 0 ≤ r.e 6 * t ^ (1 / 2 : ℝ) :=
    mul_nonneg (zero_le_one.trans (he1 6)) (Real.rpow_nonneg ht.le _)
  obtain ⟨hu₂t, hu₂1, h41, h61, herr4, herr⟩ := error_sizes ht ht1 hE sE hu₂0 hu₂E hE4 hE6
  obtain ⟨err, herrdef⟩ : ∃ x, x = t * u₂ + t * (r.e 4 * t ^ (3 / 2 : ℝ)) +
      t ^ 2 * (r.e 6 * t ^ (1 / 2 : ℝ)) + t ^ (5 / 2 : ℝ) := ⟨_, rfl⟩
  have herr0 : 0 ≤ err := by
    rw [herrdef]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ht.le hu₂0) (mul_nonneg ht.le h40))
      (mul_nonneg (sq_nonneg _) h60)) (Real.rpow_nonneg ht.le _)
  have hbound : ReferenceBound r.F r.h Creg' b κ (r.κ₀ k) := by
    refine reference_bound S habs (series_zero S) hform hsκ hz hsym hu₂0 hu₂n ?_
    rw [abs_of_pos ht, div_eq_mul_inv, ← htdef]
    have := mul_le_mul_of_nonneg_right hCB ht.le
    linarith
  have hscalar : IsDriftScalar r.F r.h εS κ := by
    have h1 : ReferenceBound r.F r.h (2 * B + 1) b κ (r.κ₀ k) := by
      refine reference_bound S habs (series_zero S) hform hsκ hz hsym hu₂0 hu₂n ?_
      rw [abs_of_pos ht, div_eq_mul_inv, ← htdef]
      linarith
    refine scalar_of_bound h1 ?_
    rwa [div_eq_mul_inv, ← htdef]
  have hscalarS : IsDriftScalar r.F r.h εS (S.at_ t) := by
    refine S.isScalar (series_zero S ▸ hform) hh.le le_rfl habs ?_
    have := mul_nonneg hB.le ht.le
    rw [abs_of_pos ht]
    linarith
  obtain ⟨Hpred, _⟩ := HSL r.L (hLS.trans hL)
  obtain ⟨Cv, hCv, _, hsumN, _, hsymN, _⟩ := Hpred κ hscalar
  obtain ⟨Cs, hCs, _, hsumS, _, hsymS, _⟩ := Hpred (S.at_ t) hscalarS
  -- the reference trial
  obtain ⟨ρc, hρc⟩ : ∃ x, x = driftCoupling (α k) (ζ k) t := ⟨_, rfl⟩
  have hρ1 : |ρc - 1| ≤ B * t := hρc ▸ abs_driftCoupling_sub_one ht ht1 (htraj.jets k).2.2
  have hBt : B * t ≤ 1 / 2 := by
    have h1 := mul_nonneg hCLr.le ht.le
    have h2 := mul_nonneg hB.le ht.le
    linarith
  have hρhalf : 1 / 2 ≤ ρc := by
    have := (abs_le.1 hρ1).1
    linarith
  have hρpos : 0 < ρc := by linarith
  have hur : |t / ρc| ≤ 1 := by
    rw [abs_of_pos (div_pos ht hρpos), div_le_one hρpos]
    linarith
  obtain ⟨Wl, hWl⟩ : ∃ f : Lattice → ℝ, f = fun y => driftCoupling (α k) (ζ k) t *
      ((r.T (k + 1)).eval (t / driftCoupling (α k) (ζ k) t)).K 0 y +
        (ordinaryGrid r.φ r.L).nextForm Cv y - (ordinaryGrid r.φ r.L).nextForm Cs y := ⟨_, rfl⟩
  obtain ⟨hWsum, hWsym⟩ := trial_form S' hh.le (hhh₀.trans le_c) hur hsumN hsumS hsymN hsymS
    (W := Wl) (by
      rw [hWl, ← hρc]
      funext y
      rw [S'.eval_origin])
  have htens (U : Config (Site g'.fine g'.fine) (d + 1) → ℝ) (hU : U = I'.U)
      (K : Matrix (Site g'.fine g'.fine) (Site g'.fine g'.fine) ℝ) (m : ℕ)
      (hm : m = 4 ∨ m = 6) :
      driftTensorNorm (fun x y => siteDist x y) r.h
        ((⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site g'.fine g'.fine)).entry m -
          (((r.T k).eval t).fold (Periods.square g'.fine g'.fine)).entry m) ≤
        ENNReal.ofReal
          (if m = 4 then r.e 4 * t ^ (3 / 2 : ℝ) else r.e 6 * t ^ (1 / 2 : ℝ)) := by
    subst U
    rcases hm with rfl | rfl
    · exact j4
    · exact j6
  have hsymd (D : ConditionalData g' d) (hDt : D.tests = r.t) :
      ReferenceSymmetry D.tests.τ I'.U := by rw [hDt]; exact hsymU
  have hexpE (c : ℝ) (hc : min cr cj ≤ c) : Real.exp (-c * g'.coarse) ≤ t ^ 2 := by
    rw [htdef]
    refine le_trans (Real.exp_le_exp.2 ?_) hexp
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)
  -- the estimate of the ratio at every trial
  have hratio : ∀ θ ∈ Hist.trialRange,
      |driftAffine (referenceLift g'.coarse Wl (θ • K₁ θ)) - ρc| ≤ CLr * err := by
    intro θ hθ
    obtain ⟨hDφ, hDt, hDb, hDI, _, hOsym, hOstep, htr', hrow, hje⟩ := hW θ hθ
    have hDt' : (W θ).tests.τ = r.t.τ := by rw [hDt]
    have hinv : (W θ).b⁻¹ = t := by rw [hDb, htdef]
    have H := Hr r.κ₀ polys r.T Mp α ζ htraj.trajectory hbounds k g' hg hgL hrem (W θ)
      hDφ (hDb ▸ hb0) (hinv.trans_le ttr) κ (hDb ▸ hbound)
      (by rw [hDI]; exact hK) (by rw [hDI]; exact hsymd _ hDt)
      (by rw [hDI, hDt']; exact hstep.1) (by rw [hDI]; exact hstep.2.2.1)
      u₂ (r.e 4 * t ^ (3 / 2 : ℝ)) (r.e 6 * t ^ (1 / 2 : ℝ)) hu₂0 h40 h60 h41 h61
      (by rw [hinv, S.eval_origin]; exact hu₂n) (by rw [hinv]; exact hu₂k)
      (fun m hm => by
        rw [hinv]
        exact htens _ (congrArg Incoming.U hDI) _ m hm)
      (by rw [hinv]; exact hexpE cr (min_le_left _ _)) Cv Cs hCv
      (by rw [hinv, S.eval_origin]; exact hCs) θ hθ.1 hθ.2 (K₁ θ)
      (by rw [hDt']; exact hOsym) hOstep.2.2.1 htr' hrow (jetErrors_mono hje hCr (hDb ▸ hb0.le))
    rw [hinv, ← hWl, ← hρc, ← herrdef] at H
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCLr.le herr0)).1 (le_add_self.trans H)
  -- the common ratio
  have hcontf : ContinuousOn
      (fun θ => driftAffine (referenceLift g'.coarse Wl (θ • K₁ θ))) Hist.trialRange :=
    continuousOn_affine (summable_sq_mul hh hWsum) fun z => hcont 0 z
  have herrt : err ≤ 4 * t := herrdef ▸ herr4
  obtain ⟨θ, hθ, hfix, hθρ⟩ := fixed_ratio hcontf hratio (by
    have h1 := mul_le_mul_of_nonneg_left herrt hCLr.le
    have h2 := mul_nonneg hB.le ht.le
    linarith)
  have hθ0 : 0 < θ := by
    have := hθ.1
    linarith
  obtain ⟨hDφ, hDt, hDb, hDI, hout, hOsym, hOstep, htr', hrow, hje⟩ := hW θ hθ
  have hDt' : (W θ).tests.τ = r.t.τ := by rw [hDt]
  have hinv : (W θ).b⁻¹ = t := by rw [hDb, htdef]
  -- the jet step at the common ratio
  have H := Hj r.κ₀ polys r.T Mp α ζ htraj.trajectory hbounds k g' hg hgL hrem (W θ)
    hDφ (hDb ▸ hb0) (hinv.trans_le ttj) κ (hDb ▸ hbound)
    (by rw [hDI]; exact hK)
    u₂ (r.e 4 * t ^ (3 / 2 : ℝ)) (r.e 6 * t ^ (1 / 2 : ℝ)) hu₂0 h40 h60 hu₂1 h41 h61
    (by rw [hinv, S.eval_origin]; exact hu₂n) (by rw [hinv]; exact hu₂k)
    (fun m hm => by
      rw [hinv]
      exact htens _ (congrArg Incoming.U hDI) _ m hm)
    (by rw [hinv]; exact hexpE cj (min_le_right _ _)) Cv Cs hCv
    (by rw [hinv, S.eval_origin]; exact hCs) θ hθ.1 hθ.2 (K₁ θ)
    (by rw [hDI, hDt']; exact hstep.1) (by rw [hDI]; exact hsymd _ hDt)
    (by rw [hDI, hDt']; exact hstep.2.1) hout (by rw [hDt']; exact hOsym)
    (by rw [hDt']; exact hOstep.2.1) (by rw [hDI]; exact hstep.2.2.1) hOstep.2.2.1 htr' hrow
    (jetErrors_mono hje hCr (hDb ▸ hb0.le))
  rw [hinv, ← hWl] at H
  obtain ⟨haffine, hKfold, h3, h4, h5, h6⟩ := H hfix.symm
  obtain ⟨κ', hκ'⟩ : ∃ f : Lattice → ℝ,
      ∀ y, referenceLift g'.coarse Wl (θ • K₁ θ) y / θ = f y := ⟨_, fun _ => rfl⟩
  simp only [hκ'] at haffine hKfold h3 h4
  have hu : t / θ = (θ * b)⁻¹ := by rw [htdef, mul_inv, div_eq_inv_mul]
  have hulow : t / 2 ≤ t / θ := div_le_div_of_nonneg_left ht.le hθ0 hθ.2
  have huhigh : t / θ ≤ 1 := by
    rw [div_le_one hθ0]
    exact thalf.trans hθ.1
  obtain ⟨hsum', hz', hsym'⟩ := lifted_kernel (by omega : 0 < d) hg (W θ) hh.le hθ0
    (by rw [hDt']; exact hOsym) hOstep.2.2.1 hrow hWsum hWsym hκ' hKfold
  have hθ1 : |θ - 1| ≤ C * t := by
    have h1 : |θ - 1| ≤ |θ - ρc| + |ρc - 1| := abs_sub_le _ _ _
    have h2 := mul_le_mul_of_nonneg_left herrt hCLr.le
    have h3 := mul_le_mul_of_nonneg_right hCr4 ht.le
    have h4 := mul_nonneg hB.le ht.le
    linarith
  obtain ⟨r2, r4, r6⟩ := Hrec t θ u₂ ht ttR hθ hθ1 hu₂0 hu₂e
  obtain ⟨hnew, hnewJets⟩ := next_level r S' (series_zero S') (htraj.forms (k + 1)) hrh₁ he1
    ht hθ0 hu hulow huhigh hu₂0 hCLj.le hCj hCLB
    (second_small ht ht1 hE hCLj.le sj hu₂E herr (mul_nonneg ht.le hu₂0))
    r2 r4 r6 hsum' hz' hsym' h4 h5 h6
  refine ⟨θ, hθ, κ', hnew, hKfold, haffine, hnewJets, ?_, ?_⟩
  · refine schurClose_of r hφ hh hg hrem (by omega) hgL hsκ hCv
      (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_eq_mul_inv, ← htdef]
    exact mul_le_mul_of_nonneg_right hCLj' ht.le
  · have hX : |θ - driftCoupling (α k) (ζ k) t| ≤ CLr * (3 * E + 1) * t ^ (5 / 2 : ℝ) := by
      rw [← hρc, mul_assoc]
      exact hθρ.trans (mul_le_mul_of_nonneg_left (herrdef ▸ herr) hCLr.le)
    refine (increment_bound ht ht1 hbt hb0.le (htraj.rate k) hX).trans ?_
    rw [Real.rpow_neg hb0.le, ← Real.inv_rpow hb0.le, ← htdef]
    have h1 : 0 ≤ CLr * (3 * E + 1) := mul_nonneg hCLr.le (by linarith)
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1) (pow_nonneg hρ.le _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (Real.rpow_nonneg ht.le _))) ?_
    exact (mul_add _ _ _).ge

end SigmaModel
