module

public import YMFlow.M1.Proofs.Covariance.Tilde3

/-!
# Covariance: the variance bound for the limit field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Field ℤ (Lie N)} {Y : Kern}

theorem var_le [IsProbabilityMeasure P] (S : Setup P W Y) {L : Link ℤ → LieIdx N → Ω → ℝ}
    (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0)) (g : Link ℤ →₀ ℝ) (a : LieIdx N) :
    ∫ ω, gcomb (tfield L) g a ω ^ 2 ∂P ≤ fourierPair Y.transInv ⇑g ⇑g := by
  have hlim := approx_lim S hm ht g a
  have hv := memLp_gcomb (gaussian_tfield S hm ht) (P := P) g a
  have hB : 0 ≤ fourierPair Y.transInv ⇑g ⇑g := fourierPair_nonneg S.hκ S.hG S.hLap _
  set B := fourierPair Y.transInv ⇑g ⇑g with hBdef
  have hu : ∀ n, MemLp (appr W g a n) 2 P := fun n => memLp_gcomb S.hW _ a
  have hun : ∀ n, (eLpNorm (appr W g a n) 2 P).toReal ≤ Real.sqrt B := by
    intro n
    refine Real.le_sqrt_of_sq_le ?_
    rw [eLpNorm_toReal_sq (hu n)]
    exact (S.hQ _ (isTestField_actY S.hL _) a).trans
      (fn_pair_le S.hL S.hLap S.hκ S.hG S.hY g n)
  have hx : Tendsto (fun n => (eLpNorm (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P).toReal)
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    exact this
  have hle : ∀ n, (eLpNorm (gcomb (tfield L) g a) 2 P).toReal ≤ Real.sqrt B +
      (eLpNorm (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P).toReal := by
    intro n
    have hd : MemLp (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P := (hu n).sub hv
    have h1 : eLpNorm (gcomb (tfield L) g a) 2 P ≤ eLpNorm (appr W g a n) 2 P +
        eLpNorm (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) 2 P := by
      have h2 : gcomb (tfield L) g a = (appr W g a n) - (fun ω => appr W g a n ω - gcomb (tfield L) g a ω) := by
        funext ω
        simp
      have h4 := eLpNorm_sub_le (hu n).1 hd.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [← h2] at h4
      exact h4
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hu n).2.ne, hd.2.ne⟩) h1
    rw [ENNReal.toReal_add (hu n).2.ne hd.2.ne] at h3
    linarith [hun n]
  have hfin : (eLpNorm (gcomb (tfield L) g a) 2 P).toReal ≤ Real.sqrt B := by
    have := le_of_tendsto_of_tendsto' tendsto_const_nhds ((tendsto_const_nhds (x := Real.sqrt B)).add hx)
      hle
    simpa using this
  rw [← eLpNorm_toReal_sq hv]
  calc (eLpNorm (gcomb (tfield L) g a) 2 P).toReal ^ 2 ≤ Real.sqrt B ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hfin 2
    _ = B := Real.sq_sqrt hB

end YMFlow.M1.Covariance
