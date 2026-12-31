module

public import YMFlow.M2.Proofs.OnEvent.Exact
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.M2.Statements.OneStep

/-!
# OnEvent: the derivatives of `H_{m+1}` at the field `g(V)V` (09:325-343)

For a coarse field `V₀` and the set of the links of `Y`, `wB B` is `exp(sB)` on `Y` and `V₀` outside. The
derivatives of `B ↦ H_{m+1}(wB B)` of the orders one, two, three are the combinations `kapL` of the averages of
`D_{b_l}⋯D_{b_1}1` for the conditional law at `wB B`; at `B = B(V)`, `V₀ = g(V)V`, the averages are those at `V` of the
functions of `g(V)Q`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The entries of the fields. -/
abbrev Ent (Lc : ℕ+) (N : ℕ) : Type := Link (Torus Lc) → Fin N → Fin N → ℂ

/-- The entries of an element of the group. -/
def ent1 (V : SU N) : Fin N → Fin N → ℂ := fun s t => (V : Matrix (Fin N) (Fin N) ℂ) s t

/-- The entries of a coarse field. -/
def jmS {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) : Ent Lc N := fun f => ent1 (V f)

theorem continuous_ent1 : Continuous (ent1 (N := N)) :=
  continuous_pi fun s => continuous_pi fun t =>
    (continuous_apply t).comp ((continuous_apply s).comp continuous_subtype_val)

theorem continuous_jmS {Lc : ℕ+} : Continuous (jmS (N := N) (Lc := Lc)) :=
  continuous_pi fun f => continuous_ent1.comp (continuous_apply f)

/-- `ρ(W q⁻¹)` in the entries. -/
def rhoE (x : (Fin N → Fin N → ℂ) × (Fin N → Fin N → ℂ)) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ s, ∑ t, ‖x.1 s t - x.2 s t‖ ^ 2

theorem rhoE_eq (hN : N ≠ 0) (W q : SU N) : rhoE (ent1 W, ent1 q) = rho (W * q⁻¹) :=
  (YMFlow.Lib.Series.rho_mul_inv hN W q).symm

theorem contDiff_rhoE {n : WithTop ℕ∞} : ContDiff ℝ n (rhoE (N := N)) := by
  unfold rhoE
  refine contDiff_const.mul (ContDiff.sum fun s _ => ContDiff.sum fun t _ => ContDiff.norm_sq ℝ ?_)
  exact (contDiff_apply_apply ℝ ℂ s t |>.comp contDiff_fst).sub
    (contDiff_apply_apply ℝ ℂ s t |>.comp contDiff_snd)

section Field

variable {Lc : ℕ+}

open Classical in
/-- The field `exp(sB)` on the links of `Y`, `V₀` on the others. -/
def wB (Y : Link (Torus Lc) → Prop) (s : ℝ) (V₀ : Field (Torus Lc) (SU N)) (B : Field (Torus Lc) (Lie N)) :
    Field (Torus Lc) (SU N) := fun f => if Y f then expSU (s • B f) else V₀ f

/-- The energy `β Σ_f ρ(W_f z_f⁻¹)` of the field `wB B`. -/
def ellB (Y : Link (Torus Lc) → Prop) (s β : ℝ) (V₀ : Field (Torus Lc) (SU N))
    (x : Field (Torus Lc) (Lie N) × Ent Lc N) : ℝ := β * ∑ f, rhoE (ent1 (wB Y s V₀ x.1 f), x.2 f)

theorem contDiff_ent1_wB {n : ℕ∞} (Y : Link (Torus Lc) → Prop) (s : ℝ) (V₀ : Field (Torus Lc) (SU N))
    (f : Link (Torus Lc)) : ContDiff ℝ (n : WithTop ℕ∞) fun B : Field (Torus Lc) (Lie N) => ent1 (wB Y s V₀ B f) := by
  unfold wB
  split_ifs with h
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun X : Lie N => ent1 (expSU X) :=
      YMFlow.Lib.Taylor.contDiff_expEntries
    exact (h1.of_le (by exact_mod_cast le_top)).comp
      ((contDiff_apply ℝ (Lie N) f).const_smul s)
  · exact contDiff_const

theorem cInf_ellB (Y : Link (Torus Lc) → Prop) (s β : ℝ) (V₀ : Field (Torus Lc) (SU N)) :
    CInf (ellB Y s β V₀) := by
  unfold ellB
  refine contDiff_const.mul (ContDiff.sum fun f _ => contDiff_rhoE.comp (ContDiff.prodMk ?_ ?_))
  · exact (contDiff_ent1_wB Y s V₀ f).comp contDiff_fst
  · exact (contDiff_apply ℝ (Fin N → Fin N → ℂ) f).comp contDiff_snd

theorem ellB_jmS (hN : N ≠ 0) (Y : Link (Torus Lc) → Prop) (s β : ℝ) (V₀ : Field (Torus Lc) (SU N))
    (B : Field (Torus Lc) (Lie N)) (Q : Field (Torus Lc) (SU N)) :
    ellB Y s β V₀ (B, jmS Q) = β * ∑ f, rho (wB Y s V₀ B f * (Q f)⁻¹) := by
  unfold ellB
  congr 1
  exact Finset.sum_congr rfl fun f _ => rhoE_eq hN _ _

/-- The unit coordinate fields. -/
def vC (b : Link (Torus Lc) × LieIdx N) : Field (Torus Lc) (Lie N) := atLink b.1 (lieBasis N b.2)

end Field

/-! ## The conditional law as a normalised average -/

section Law

variable (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

/-- The fine measure `e^{-H_m(U)} dU P(dω)`. -/
def mu0 : Measure (F.Fine m × Ω (F.side (m + 1))) :=
  (YMFlow.Lib.Misc.nu F m).withDensity fun p => ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev p.1))

/-- The block average. -/
def Qp (p : F.Fine m × Ω (F.side (m + 1))) : F.Coarse m := K.Q (F.side_succ hm1) p.1 p.2

theorem measurable_Qp : Measurable (Qp F m hm1) := K.Q_meas (F.side_succ hm1)

theorem measurable_expEnergy : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
    ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev p.1)) :=
  (((YMFlow.Lib.Misc.isEnergy_energyAt F m hm1.prev).1.measurable.comp measurable_fst).neg.exp).ennreal_ofReal

instance : IsFiniteMeasure (mu0 F m hm1) := by
  have hc := (YMFlow.Lib.Misc.isEnergy_energyAt F m hm1.prev).1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Real.continuous_exp.comp hc.neg).continuousOn
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal C * YMFlow.Lib.Misc.nu F m Set.univ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
  rw [← lintegral_const]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC p.1 trivial))

theorem mu0_ne_zero : mu0 F m hm1 ≠ 0 := by
  intro h
  have h1 := (withDensity_eq_zero_iff (measurable_expEnergy F m hm1).aemeasurable).1 h
  have h2 : YMFlow.Lib.Misc.nu F m = 0 := by
    rw [← ae_eq_bot]
    refine Filter.eventually_false_iff_eq_bot.1 ?_
    filter_upwards [h1] with p hp
    exact absurd hp (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have : IsProbabilityMeasure (YMFlow.Lib.Misc.nu F m) := inferInstance
  exact (IsProbabilityMeasure.ne_zero (YMFlow.Lib.Misc.nu F m)) h2

/-- The weight `exp(-β Σ_f ρ(W_f Q_f⁻¹))`. -/
def wt (W : F.Coarse m) (p : F.Fine m × Ω (F.side (m + 1))) : ℝ :=
  Real.exp (-(F.βs m * ∑ f, rho (W f * (Qp F m hm1 p f)⁻¹)))

theorem measurable_wt (W : F.Coarse m) : Measurable (wt F m hm1 W) := by
  refine ((Finset.measurable_sum _ fun f _ => ?_).const_mul _).neg.exp
  exact (YMFlow.Lib.Taylor.continuous_rho (N := N)).measurable.comp
    (measurable_const.mul ((measurable_pi_apply f).comp (measurable_Qp F m hm1)).inv)

theorem condDensity_eq (W : F.Coarse m) (p : F.Fine m × Ω (F.side (m + 1))) : F.condDensity m hm1 W p =
    ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev p.1)) * ENNReal.ofReal (wt F m hm1 W p) := by
  rw [wt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rfl

theorem withDensity_cond (W : F.Coarse m) : (YMFlow.Lib.Misc.nu F m).withDensity (F.condDensity m hm1 W) =
    (mu0 F m hm1).withDensity fun p => ENNReal.ofReal (wt F m hm1 W p) := by
  rw [mu0, ← withDensity_mul _ (measurable_expEnergy F m hm1) (measurable_wt F m hm1 W).ennreal_ofReal]
  exact congrArg _ (funext fun p => condDensity_eq F m hm1 W p)

theorem integral_cond (W : F.Coarse m) (g : F.Fine m × Ω (F.side (m + 1)) → ℝ) :
    ∫ p, g p ∂(F.condLaw m hm1 W) =
      (∫ p, g p * wt F m hm1 W p ∂(mu0 F m hm1)) / ∫ p, wt F m hm1 W p ∂(mu0 F m hm1) := by
  have h0 : ∀ p, 0 ≤ wt F m hm1 W p := fun p => (Real.exp_pos _).le
  have hm := measurable_wt F m hm1 W
  have e : F.condLaw m hm1 W = ((mu0 F m hm1).withDensity (fun p => ENNReal.ofReal (wt F m hm1 W p)) Set.univ)⁻¹ •
      (mu0 F m hm1).withDensity fun p => ENNReal.ofReal (wt F m hm1 W p) := by
    unfold Flow.condLaw
    rw [← withDensity_cond F m hm1 W]
  rw [e, integral_smul_measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_ofReal (h0 p), smul_eq_mul]
  ring

end Law

/-! ## The derivatives of the energy -/

section Energy

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}

theorem Mx_eq (hN : N ≠ 0) (Y : Link (Torus (F.side (m + 1))) → Prop) (s : ℝ) (V₀ : F.Coarse m)
    (φ : Field (Torus (F.side (m + 1))) (Lie N) × Ent (F.side (m + 1)) N → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    Mx (mu0 F m hm1) jmS (Qp F m hm1) (ellB Y s (F.βs m) V₀) φ B =
      ∫ p, φ (B, jmS (Qp F m hm1 p)) ∂(F.condLaw m hm1 (wB Y s V₀ B)) := by
  rw [integral_cond, Mx, Wx, Wx]
  simp only [ellB_jmS hN, one_mul]
  rfl

theorem energy_eq (hA : CondLaw.PartA N ε K) (hN : N ≠ 0) (Y : Link (Torus (F.side (m + 1))) → Prop) (s : ℝ)
    (V₀ : F.Coarse m) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.energyAt (m + 1) hm1 (wB Y s V₀ B) = -Real.log (CondLaw.normFactor F m).toReal -
      Real.log (Wx (mu0 F m hm1) jmS (Qp F m hm1) (ellB Y s (F.βs m) V₀) (fun _ => 1) B) := by
  have h := ((hA F m hm1).2.1 (wB Y s V₀ B)).2
  have hp := Wx_pos (mu0_ne_zero F m hm1) (continuous_jmS (N := N)) (measurable_Qp F m hm1)
    (cInf_ellB Y s (F.βs m) V₀) B
  have e1 : ∫⁻ p, F.condDensity m hm1 (wB Y s V₀ B) p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) =
      ENNReal.ofReal (Wx (mu0 F m hm1) jmS (Qp F m hm1) (ellB Y s (F.βs m) V₀) (fun _ => 1) B) := by
    have hm := measurable_wt F m hm1 (wB Y s V₀ B)
    have h1 := congrArg (fun μ => μ Set.univ) (withDensity_cond F m hm1 (wB Y s V₀ B))
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    refine h1.trans ?_
    have hw : ∀ p, wt F m hm1 (wB Y s V₀ B) p ≤ 1 := fun p => Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev])
        (Finset.sum_nonneg fun f _ => (YMFlow.Lib.Misc.rho_mem_Icc' _).1)))
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs, wt, abs_of_pos (Real.exp_pos _)]; exact hw p))
      (ae_of_all _ fun p => (Real.exp_pos _).le), Wx]
    simp only [ellB_jmS hN, one_mul]
    rfl
  rw [e1] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at h2
  have h3 : (CondLaw.normFactor F m).toReal ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h2; exact (Real.exp_pos _).ne' h2
  have h4 := congrArg Real.log h2
  rw [Real.log_exp, Real.log_mul h3 hp.ne'] at h4
  linarith

/-- **The derivatives of the energy of the coarse field.** -/
theorem itD_energy (hA : CondLaw.PartA N ε K) (hN : N ≠ 0) (Y : Link (Torus (F.side (m + 1))) → Prop) (s : ℝ)
    (V₀ : F.Coarse m) (L : List (Link (Torus (F.side (m + 1))) × LieIdx N)) (hL : L ≠ []) (hL3 : L.length ≤ 3)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    itD vC (fun B => F.energyAt (m + 1) hm1 (wB Y s V₀ B)) L B = kapL L fun L' =>
      ∫ p, DLx (ellB Y s (F.βs m) V₀) vC L' (B, jmS (Qp F m hm1 p)) ∂(F.condLaw m hm1 (wB Y s V₀ B)) := by
  rw [itD_neglog (mu0_ne_zero F m hm1) (continuous_jmS (N := N)) (measurable_Qp F m hm1)
    (cInf_ellB Y s (F.βs m) V₀) (fun B => energy_eq (hm1 := hm1) hA hN Y s V₀ B) vC L hL hL3 B]
  congr 1
  funext L'
  exact Mx_eq hN Y s V₀ _ B

end Energy

end YMFlow.M2.Proofs.OnEvent
