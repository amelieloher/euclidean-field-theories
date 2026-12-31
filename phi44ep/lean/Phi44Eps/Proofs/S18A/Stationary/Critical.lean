module

public import Phi44Eps.Proofs.S18A.Stationary.Source
public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1112.Limit.Cutoff
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# Large lengths and tori close to criticality, for all couplings together

Paper `paper/phi44eps.tex`, lines 7730–7747. `crit ε` is the filter on the data `(g, r, λ, n)`: `r → ∞`, then `λ ↓ λ_c`, then `n → ∞`, for every coupling `0 < g ≤ ∞`. A quantity that converges along `crit ε` has a limit that does not depend
on `g` (`eventually_crit`). Along `crit ε` the functionals `W_r` and `W_{rℓ}` of the tori converge to those of the fixed point (e.exist.W, `tendsto_logLaplace`): the critical field by Proposition 10.1, first part, and the torus by
Lemma 15.1.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- The coupling, the length, the mass and the side of the torus. -/
abbrev Data : Type := ℝ≥0∞ × ℝ × ℝ × ℕ+

/-- Large lengths, and then tori close to criticality, for every coupling. -/
@[expose] noncomputable def crit (ε : ℝ) : Filter Data := ⨆ g : {g : ℝ≥0∞ // 0 < g}, map (fun p : ℝ × ℝ × ℕ+ => (g.1, p)) (atTop.curry (criticalLimit ε g))

theorem eventually_crit {ε : ℝ} {P : Data → Prop} : (∀ᶠ i in crit ε, P i) ↔ ∀ g : ℝ≥0∞, 0 < g → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => P (g, r, lam, n) := by
  simp only [crit, eventually_iSup, eventually_map, eventually_curry_iff, Subtype.forall]
  rfl

instance neBot_crit (ε : ℝ) : (crit ε).NeBot := by
  refine ⟨fun h => ?_⟩
  have h' : ∀ᶠ _ in crit ε, False := by simp [h]
  obtain ⟨r, hr⟩ := (eventually_crit.1 h' 1 one_pos).exists
  exact (Eventually.exists hr).elim fun _ h => h

/-- A statement on the length and the side. -/
theorem eventually_crit_of_side {ε : ℝ} {P : ℝ → ℕ+ → Prop} (h : ∀ᶠ r in atTop, ∀ᶠ n in atTop, P r n) : ∀ᶠ i in crit ε, P i.2.1 i.2.2.2 := by
  refine eventually_crit.2 fun g _ => h.mono fun r hr => ?_
  change ∀ᶠ q in criticalLimit ε g, P r q.2
  rw [criticalLimit, eventually_curry_iff]
  exact Eventually.of_forall fun _ => hr

/-- A statement on the length. -/
theorem eventually_crit_of_length {ε : ℝ} {P : ℝ → Prop} (h : ∀ᶠ r in atTop, P r) : ∀ᶠ i in crit ε, P i.2.1 :=
  eventually_crit_of_side (P := fun r _ => P r) (h.mono fun _ hr => Eventually.of_forall fun _ => hr)

/-- The source on the torus that belongs to a function on `ℝ³` at the length `r`. -/
@[expose] noncomputable def src (ε r : ℝ) (n : ℕ) (q : Space → ℝ) : TorusField n := fun x => unitSource ε r q (torusRep x)

/-- The pairing with a field on the torus. -/
private theorem fieldPairing_torusToField {n : ℕ} [NeZero n] {h : Field} (φ : TorusField n) : fieldPairing h (torusToField n φ) = ∑ x, h (torusRep x) * φ x := by
  have hrep (x : TorusSite n) : torusProj n (torusRep x) = x := by
    funext i
    simp [torusProj, torusRep]
  rw [fieldPairing, tsum_eq_sum (s := Finset.univ.map ⟨torusRep (N := n), FiniteSet.torusRep_injective⟩) fun x hx => ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [torusToField, InTorusCube, hrep]
  · have h1 : ¬InTorusCube n x := fun h2 => hx (Finset.mem_map.2 ⟨torusProj n x, Finset.mem_univ _, h2⟩)
    simp [torusToField, h1]

private theorem laplace_torusFieldLaw {ε r lam : ℝ} {g : ℝ≥0∞} {n : ℕ} [NeZero n] (hr : 0 < r) (h : Field) (hm : AEStronglyMeasurable (fun φ => Real.exp (fieldPairing h φ)) (torusFieldLaw n ε g lam (.ofReal r) 0)) :
    ∫ φ, Real.exp (fieldPairing h φ) ∂torusFieldLaw n ε g lam (.ofReal r) 0 = ∫ φ, Real.exp (∑ x, h (torusRep x) * φ x) ∂torusCutLaw n ε g lam r 0 := by
  have h0 : restrictToTorus n 0 = 0 := rfl
  have hmeas : Measurable (torusToField n) := by
    refine Measurable.of_eval fun x => ?_
    unfold torusToField
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  rw [torusFieldLaw] at hm ⊢
  rw [integral_map hmeas.aemeasurable hm, h0, ObsLaws.cutLawTop_ofReal hr]
  simp only [fieldPairing_torusToField]

/-- `W_R(q)` converges for the critical field with any coupling. -/
private theorem exists_tendsto_runningW (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ q : Space → ℝ, IsCc q →
    Tendsto (fun R : ℝ => runningW ε g (criticalMass ε g) R q) atTop (𝓝 (fixedW ε q)) := by
  obtain ⟨Cw, h1, C, h2⟩ := (h.and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt g hg q hq => tendsto_of_seq_tendsto fun N hN => ?_⟩
  obtain ⟨-, hgb, hw, -⟩ := h2 ε h0.le (hlt.trans_le (min_le_right _ _)) g hg
  have hlate : 0 < lateLength K.Rstar ε g := mul_pos (one_pos.trans_le hK) (Real.exp_pos _)
  refine (h1 ε h0 (hlt.trans_le (min_le_left _ _)) (fun _ => g) (fun _ => criticalMass ε g) (fun _ => ⊤) N
    ⟨fun _ => hgb, fun _ => hw.mono fun R hR => hR.1, hN.atTop_div_const hlate, ?_⟩).2.1 q hq
  simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  exact tendsto_const_nhds

/-- **The functionals of the tori converge** (e.exist.W): `W_{rℓ}`, at sources in units of `r`, along `crit ε`. The case `ℓ = 1` is `W_r`. -/
theorem tendsto_logLaplace (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ q : Space → ℝ, IsCc q →
    ∃ w : ℝ, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (src ε i.2.1 i.2.2.2 q)) (crit ε) (𝓝 w) := by
  obtain ⟨ε₁, hε₁, hW⟩ := exists_tendsto_runningW h
  refine ⟨min ε₁ (1 / 5), by positivity, fun ε h0 hlt ℓ hℓ q hq => ⟨fixedW ε (dilateTest ε ℓ⁻¹ q), ?_⟩⟩
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  rw [Metric.tendsto_nhds]
  intro η hη
  refine eventually_crit.2 fun g hg => ?_
  have h1 := (hW ε h0 (hlt.trans_le (min_le_left _ _)) g hg _ (ScalingLimit.isCc_dilate ε hq (inv_pos.2 hℓ0))).comp (tendsto_id.const_mul_atTop hℓ0)
  filter_upwards [Metric.tendsto_nhds.1 h1 (η / 2) (half_pos hη), eventually_ge_atTop 1] with r h2 hr
  have hr0 : 0 < r := one_pos.trans_le hr
  have hR : 0 < r * ℓ := mul_pos hr0 hℓ0
  simp only [Function.comp, id, runningW, ScalingLimit.unitSource_dilate ε q hr0 hℓ0] at h2
  rw [mul_comm ℓ r] at h2
  obtain ⟨M, hM⟩ := hq.2.exists_bound_of_continuous hq.1
  have hfin := Transfer.finite_unitSource (ε := ε) hr0 hq.2
  have hmem : unitSource ε r q ∈ {h : Field | (∀ x, |h x| ≤ r ^ (-((3 + alphaExp ε) / 2)) * M) ∧ ∀ x, x ∉ hfin.toFinset → h x = 0} := by
    refine ⟨fun x => ?_, fun x hx => by simpa using hx⟩
    rw [unitSource, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg hr0.le _)
  obtain ⟨g1, g2⟩ := localLimitsWithSource ε ⟨h0, (hlt.trans_le (min_le_right _ _)).le⟩ g hg (r * ℓ) (r * ℓ) hfin.toFinset 1 _ hR le_rfl
  have g3 := (g1 _ (Set.left_mem_Icc.2 le_rfl) _ hmem).2.2
  have hpos : 0 < ∫ φ, Real.exp (fieldPairing (unitSource ε r q) φ) ∂criticalCutLaw ε g (r * ℓ) 0 := by
    have hP : IsProbabilityMeasure (criticalCutLaw ε g (r * ℓ) 0) := by
      refine ((g1 _ (Set.left_mem_Icc.2 le_rfl) 0 ⟨fun x => ?_, fun _ _ => rfl⟩).1).1
      rw [Pi.zero_apply, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hr0.le _) ((norm_nonneg _).trans (hM 0))
    exact integral_exp_pos g3
  have hlim : Tendsto (fun p : ℝ × ℕ+ => ∫ φ, Real.exp (∑ x, src ε r p.2 q x * φ x) ∂torusCutLaw p.2 ε g p.1 (r * ℓ) 0) (criticalLimit ε g)
      (𝓝 (∫ φ, Real.exp (fieldPairing (unitSource ε r q) φ) ∂criticalCutLaw ε g (r * ℓ) 0)) := by
    rw [Metric.tendsto_nhds]
    intro τ hτ
    refine Eventually.mono (g2 (τ / 2) (half_pos hτ)) fun p hp => ?_
    obtain ⟨-, -, h5, h6⟩ := hp.2 _ (Set.left_mem_Icc.2 le_rfl) _ hmem
    rw [laplace_torusFieldLaw hR _ h5.aestronglyMeasurable] at h6
    exact h6.trans_lt (half_lt_self hτ)
  refine Eventually.mono (Metric.tendsto_nhds.1 ((Real.continuousAt_log hpos.ne').tendsto.comp hlim) (η / 2) (half_pos hη)) fun p hp => ?_
  refine (dist_triangle _ (Real.log (∫ φ, Real.exp (fieldPairing (unitSource ε r q) φ) ∂criticalCutLaw ε g (r * ℓ) 0)) _).trans_lt ?_
  have h7 := add_lt_add hp h2
  rwa [add_halves] at h7

end Phi44Eps.Proofs.FrozenLimit
