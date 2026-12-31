module

public import YMFlow.M1.Proofs.Covariance.Close
public import YMFlow.M1.Proofs.Covariance.Tilde5

/-!
# Covariance: the limit field has the same plaquette sums
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal Matrix

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Field ℤ (Lie N)} {Y : Kern}

theorem resid_L2 [IsProbabilityMeasure P] (S : Setup P W Y) (q : Plaq ℤ) (a : LieIdx N) :
    Tendsto (fun n => eLpNorm (fun ω => gcomb W (cq q) a ω - appr W (cq q) a n ω) 2 P) atTop (𝓝 0) := by
  have hs := resid_small S.hL S.hLap S.hκ S.hG S.hY (cq q) (dot_cq q)
  have hs' : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (fourierPair Y.transInv
      ⇑(cq q - actF ycK (Sn (cq q) n)) ⇑(cq q - actF ycK (Sn (cq q) n))))) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hs))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs' (fun n => bot_le) fun n => ?_
  have hfun : (fun ω => gcomb W (cq q) a ω - appr W (cq q) a n ω) =
      gcomb W (cq q - actF ycK (Sn (cq q) n)) a := by
    funext ω
    simp only [appr, gcomb_sub]
  rw [hfun]
  have hm := memLp_gcomb S.hW (P := P) (cq q - actF ycK (Sn (cq q) n)) a
  have h1 := eLpNorm_toReal_sq hm
  have h2 := S.hQ _ (isTestField_sub (isTestField_cq q) (isTestField_actY S.hL (Sn (cq q) n))) a
  rw [← ENNReal.ofReal_toReal hm.2.ne]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [h1]
  exact h2

theorem ae_cq [IsProbabilityMeasure P] (S : Setup P W Y) {L : Link ℤ → LieIdx N → Ω → ℝ}
    (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0)) (q : Plaq ℤ) (a : LieIdx N) :
    ∀ᵐ ω ∂P, gcomb W (cq q) a ω = gcomb (tfield L) (cq q) a ω := by
  have h1 := resid_L2 S q a
  have h2 := approx_lim S hm ht (cq q) a
  have hT := measurable_tfield hm
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hb : ∀ n, eLpNorm (fun ω => gcomb W (cq q) a ω - gcomb (tfield L) (cq q) a ω) 2 P ≤
      eLpNorm (fun ω => gcomb W (cq q) a ω - appr W (cq q) a n ω) 2 P +
        eLpNorm (fun ω => appr W (cq q) a n ω - gcomb (tfield L) (cq q) a ω) 2 P := by
    intro n
    have h3 : (fun ω => gcomb W (cq q) a ω - gcomb (tfield L) (cq q) a ω) =
        (fun ω => gcomb W (cq q) a ω - appr W (cq q) a n ω) +
          (fun ω => appr W (cq q) a n ω - gcomb (tfield L) (cq q) a ω) := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [h3]
    exact eLpNorm_add_le (((measurable_gcomb S.hW.1 _ _).sub (measurable_appr S.hW.1 _ _ _)).aestronglyMeasurable)
      (((measurable_appr S.hW.1 _ _ _).sub (measurable_gcomb hT _ _)).aestronglyMeasurable) (by norm_num)
  have h0 : eLpNorm (fun ω => gcomb W (cq q) a ω - gcomb (tfield L) (cq q) a ω) 2 P = 0 :=
    le_antisymm (ge_of_tendsto' hsum hb) bot_le
  have hmeas : AEStronglyMeasurable (fun ω => gcomb W (cq q) a ω - gcomb (tfield L) (cq q) a ω) P :=
    ((measurable_gcomb S.hW.1 _ _).sub (measurable_gcomb hT _ _)).aestronglyMeasurable
  have := (eLpNorm_eq_zero_iff hmeas (by norm_num)).1 h0
  filter_upwards [this] with ω hω
  exact sub_eq_zero.1 hω

end YMFlow.M1.Covariance
