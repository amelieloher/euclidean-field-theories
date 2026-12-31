module

public import YMFlow.M1.Proofs.Marginal.Preserve
public import YMFlow.M1.Proofs.Marginal.Disint
public import YMFlow.M1.Proofs.Marginal.Limit

/-!
# Marginal: `p_k` is a continuous density of the marginal of Wilson's law
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

theorem continuous_periodic' (L : ℕ+) :
    Continuous fun U : Field (Torus L) (SU N) => (periodic L U : Field ℤ (SU N)) :=
  continuous_pi fun _ => continuous_apply _

theorem pk_eq_pint {L : ℕ+} {Y : Finset (Link ℤ)} (hinj : Set.InjOn (proj L) (plaqPoints Y))
    (β : ℝ) (u : ↥Y → SU N) :
    pk N β L Y u = pint N β Y (periodicWilson N β L : Measure (Field ℤ (SU N))) u := by
  unfold pk pint
  simp only [qk_eq hinj]
  change _ = ∫ V, Q N β Y u V ∂((wilsonLaw L β).map fun U => periodic L U)
  rw [integral_map (measurable_periodic L).aemeasurable
    (continuous_Q_right β Y u).aestronglyMeasurable]

theorem integral_wilson (L : ℕ+) (β : ℝ) (G : Field (Torus L) (SU N) → ℝ) :
    ∫ U, G U ∂wilsonLaw L β = (∫ U, Real.exp (-(β * wilsonAction U)) ∂haarField (N := N) L)⁻¹ *
      ∫ U, G U * Real.exp (-(β * wilsonAction U)) ∂haarField (N := N) L := by
  unfold wilsonLaw
  rw [integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul]
  ring

theorem integral_withDensity_ofReal {X : Type*} [MeasurableSpace X] {κ : Measure X}
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (g : X → ℝ) :
    ∫ u, g u ∂κ.withDensity (fun u => ENNReal.ofReal (p u)) = ∫ u, p u * g u ∂κ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (p u))
    hp.ennreal_ofReal (Filter.Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [ENNReal.toReal_ofReal (hp0 u)]

/-- Statement 9.3, first clause, for one `k`. -/
theorem marginal_density {L : ℕ+} {Y : Finset (Link ℤ)} (hinj : Set.InjOn (proj L) (plaqPoints Y))
    (β : ℝ) :
    Continuous (pk N β L Y) ∧
      (periodicWilson N β L : Measure (Field ℤ (SU N))).map (restr Y) =
        (haarY N Y).withDensity fun u => ENNReal.ofReal (pk N β L Y u) := by
  haveI := isProbabilityMeasure_haarSU N
  haveI := isProbabilityMeasure_haarField N L
  haveI := isProbabilityMeasure_wilsonLaw N L β
  haveI : IsProbabilityMeasure (periodicWilson N β L : Measure (Field ℤ (SU N))) :=
    (periodicWilson N β L).prop
  have hpk : pk N β L Y = pint N β Y (periodicWilson N β L : Measure (Field ℤ (SU N))) :=
    funext (pk_eq_pint hinj β)
  have hcont : Continuous (pk N β L Y) := by
    rw [hpk]; exact continuous_pint β Y _
  refine ⟨hcont, ?_⟩
  have hpk0 : ∀ u, 0 ≤ pk N β L Y u := fun u => by
    rw [hpk]; exact ((Real.exp_pos _).trans_le (pint_bounds β Y _ u).1).le
  haveI : IsFiniteMeasure ((haarY N Y).withDensity fun u => ENNReal.ofReal (pk N β L Y u)) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (integrable_cont hcont).2
  haveI : IsProbabilityMeasure ((periodicWilson N β L : Measure (Field ℤ (SU N))).map (restr Y)) :=
    Measure.isProbabilityMeasure_map (by
      exact (continuous_pi fun f => (continuous_apply _)).measurable.aemeasurable)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hrc : Continuous (restr Y : Field ℤ (SU N) → ↥Y → SU N) :=
    continuous_pi fun f => continuous_apply f.1
  have hmc : Continuous fun U : Field (Torus L) (SU N) => restr Y (periodic L U) :=
    continuous_pi fun f => continuous_apply (projLink L f.1)
  have hLHS : ∫ x, g x ∂((periodicWilson N β L : Measure (Field ℤ (SU N))).map (restr Y)) =
      ∫ U, g (restr Y (periodic L U)) ∂wilsonLaw L β := by
    rw [integral_map hrc.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    change ∫ V, g (restr Y V) ∂((wilsonLaw L β).map fun U => periodic L U) = _
    exact integral_map (measurable_periodic L).aemeasurable
      (f := fun V : Field ℤ (SU N) => g (restr Y V)) (g.continuous.comp hrc).aestronglyMeasurable
  rw [hLHS, integral_withDensity_ofReal hcont.measurable hpk0, integral_wilson]
  -- the disintegration
  set w : (↥Y → SU N) → Field (Torus L) (SU N) → ℝ := fun u U => Real.exp (-β * sigma L Y u U)
    with hw
  have hwc : Continuous fun x : (↥Y → SU N) × Field (Torus L) (SU N) => w x.1 x.2 := by
    have : (fun x : (↥Y → SU N) × Field (Torus L) (SU N) => w x.1 x.2) =
        fun x => wgt β Y x.1 (periodic L x.2) := by
      funext x; simp only [hw, wgt, sigma_eq hinj]
    rw [this]
    exact Continuous.comp (g := fun x : (↥Y → SU N) × Field ℤ (SU N) => wgt β Y x.1 x.2)
      (f := fun x : (↥Y → SU N) × Field (Torus L) (SU N) => (x.1, periodic L x.2))
      (continuous_wgt β Y) (continuous_fst.prodMk ((continuous_periodic' L).comp continuous_snd))
  have hD : ∀ U, ∫ u, w u U ∂haarY N Y = Zt N β Y (periodic L U) := fun U => by
    simp only [hw, Zt, wgt, sigma_eq hinj]
  have hDc : Continuous fun U : Field (Torus L) (SU N) => ∫ u, w u U ∂haarY N Y := by
    simp only [hD]; exact (continuous_Zt β Y).comp (continuous_periodic' L)
  have hdis := disint_abs (κ := haarY N Y) (lam := haarField L) (replace L Y)
    (continuous_replace L Y) (measurePreserving_replace hinj) w hwc
    (fun U => Real.exp (-β * restPart L Y U))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_restPart L Y)))
    (fun U => Real.exp (-(β * wilsonAction U)))
    (Real.continuous_exp.comp (continuous_neg.comp
      (continuous_const.mul (continuous_wilsonAction N L))))
    (fun u U => by
      simp only [hw]
      rw [wilsonAction_replace hinj, ← Real.exp_add]
      congr 1; ring)
    (fun u u' U => by simp only [hw, sigma_replace])
    (fun U => by rw [hD]; exact Zt_pos β Y _) hDc
    (fun U => restr Y (periodic L U)) hmc (fun u U => restr_periodic_replace hinj u U)
    g.continuous
  simp only [hw] at hdis
  rw [hdis, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [pk, qk, integral_wilson]
  ring

end YMFlow.M1.Marginal
