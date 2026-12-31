module

public import YMFlow.M1.Proofs.Covariance.Tilde

/-!
# Covariance: Gaussianity of the limit field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Field ℤ (Lie N)} {Y : Kern}

theorem measurable_tfield {L : Link ℤ → LieIdx N → Ω → ℝ} (hm : ∀ e a, Measurable (L e a)) :
    Measurable (tfield L) := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold tfield
  exact Finset.measurable_sum _ fun a _ => (hm e a).smul_const _

/-- The covariance of the limit field. -/
def tcov (P : Measure Ω) (L : Link ℤ → LieIdx N → Ω → ℝ) :
    Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ :=
  fun p q => ∫ ω, L p.1 p.2 ω * L q.1 q.2 ω ∂P

theorem gaussian_tfield [IsProbabilityMeasure P] (S : Setup P W Y) {L : Link ℤ → LieIdx N → Ω → ℝ}
    (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0)) :
    IsCentredGaussianField P (tfield L) (tcov P L) := by
  refine ⟨measurable_tfield hm, fun l es => ?_⟩
  choose Γn hpsd hlaw using fun n : ℕ =>
    gauss_combo S.hW (fun i : Fin l => actF ycK (Sn (Finsupp.single (es i) 1) n))
  set Zn : ℕ → Ω → EuclideanSpace ℝ (Fin l × LieIdx N) := fun n ω =>
    WithLp.toLp 2 (fun p : Fin l × LieIdx N => appr W (Finsupp.single (es p.1) 1) p.2 n ω) with hZn
  set Z' : Ω → EuclideanSpace ℝ (Fin l × LieIdx N) := fun ω => coordVec (tfield L ω) es with hZ'
  have hcomp : ∀ ω (p : Fin l × LieIdx N), Z' ω p = L (es p.1) p.2 ω := fun ω p => yc_tfield L _ _ ω
  have hmeasZ : ∀ n, Measurable (Zn n) := fun n => by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun p => ?_)
    exact measurable_gcomb S.hW.1 _ _
  have hmeasZ' : Measurable Z' := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun p => ?_)
    have : (fun ω => (inner ℝ (lieBasis N p.2) (tfield L ω (es p.1)) : ℝ)) = L (es p.1) p.2 := by
      funext ω
      exact yc_tfield L _ _ ω
    exact this ▸ hm _ _
  have hconv : Tendsto (fun n => eLpNorm (fun ω => Zn n ω - Z' ω) 2 P) atTop (𝓝 0) := by
    have hb : ∀ n, eLpNorm (fun ω => Zn n ω - Z' ω) 2 P ≤
        ∑ p : Fin l × LieIdx N, eLpNorm (fun ω =>
          appr W (Finsupp.single (es p.1) 1) p.2 n ω - L (es p.1) p.2 ω) 2 P := by
      intro n
      refine (eLpNorm_euclid_le (fun ω => Zn n ω - Z' ω) fun p => ?_).trans (le_of_eq ?_)
      · have : (fun ω => (Zn n ω - Z' ω) p) = fun ω =>
            appr W (Finsupp.single (es p.1) 1) p.2 n ω - L (es p.1) p.2 ω := by
          funext ω
          simp only [PiLp.sub_apply, hZn, hcomp]
        rw [this]
        exact ((measurable_gcomb S.hW.1 _ _).sub (hm _ _)).aestronglyMeasurable
      · refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        funext ω
        simp only [PiLp.sub_apply, hZn, hcomp]
    have hs : Tendsto (fun n => ∑ p : Fin l × LieIdx N, eLpNorm (fun ω =>
          appr W (Finsupp.single (es p.1) 1) p.2 n ω - L (es p.1) p.2 ω) 2 P) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin l × LieIdx N))
        (fun p _ => ht (es p.1) p.2)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => bot_le) hb
  have key := S.hLim (Fin l × LieIdx N) Ω P Zn Z' Γn (fun n => ⟨hpsd n, hmeasZ n, hlaw n⟩)
    hmeasZ' hconv
  obtain ⟨-, hpsd', hlaw'⟩ := key
  have hΓ : (fun i j : Fin l × LieIdx N => ∫ ω, Z' ω i * Z' ω j ∂P) = covMatGen (tcov P L) es := by
    funext i j
    simp only [hcomp, covMatGen, tcov]
  simp only [hΓ] at hpsd' hlaw'
  exact ⟨hpsd', hlaw'⟩

end YMFlow.M1.Covariance
