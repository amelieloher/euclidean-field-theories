module

public import Phi44.Statements.S9.TwoMassesAtStop
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S9.TwoMasses.GHS
public import Phi44.Proofs.S9.TwoMasses.Below
public import Phi44.Proofs.S9.TwoMasses.Susceptibility
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith

/-! The two masses at a stop, Proposition 9.3, paper lines 2802–2853. -/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs

private theorem zeroSymbol {N : ℕ} [NeZero N] (S : Matrix (TorusSite N) (TorusSite N) ℝ) :
    convSymbol S 0 = (matrixTotal S : ℂ) := by
  simp only [convSymbol, wavePhase, Pi.zero_apply, ZMod.val_zero, zero_mul,
    Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, matrixTotal, Complex.ofReal_sum]

private theorem sqNorm_toReal_pos_of_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : MemLp F 2 μ) (hp : 0 < sqNorm μ F) :
    0 < (sqNorm μ F).toReal := by
  have hf := (hF.integrable_norm_pow (p := 2) (by decide)).lintegral_lt_top
  apply ENNReal.toReal_pos hp.ne'
  refine ne_of_lt (lt_of_eq_of_lt ?_ hf)
  unfold sqNorm
  apply lintegral_congr
  intro φ
  simp only [enorm_eq_nnnorm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem ref_zeroSymbol_inv (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (n : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hC : (refCov b n N ν t).PosDef) :
    (convSymbol (refCov b n N ν t) 0)⁻¹ = (matrixTotal (refCov b n N ν t)⁻¹ : ℂ) := by
  let C := refCov b n N ν t
  let u := matrixTotal C
  let ones : TorusField N := fun _ => 1
  have hc : C *ᵥ ones = u • ones := by
    ext x
    have hrow (x : TorusSite N) := congrArg Complex.re (ha b hb ho N hN n ν hν t ht 0 x)
    simp only [wavePhase, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero,
      Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      Complex.re_sum, Complex.ofReal_re] at hrow
    simpa only [C, u, ones, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, matrixTotal, mul_one] using (hrow x).trans (hrow 0).symm
  have hi := congrArg (fun v => C⁻¹ *ᵥ v) hc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mulVec, Matrix.mulVec_smul] at hi
  have hrow : 1 = u * matrixTotal C⁻¹ := by
    simpa only [ones, Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
      matrixTotal] using congrFun hi (0 : TorusSite N)
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hrow
    exact one_ne_zero hrow
  rw [zeroSymbol, ← Complex.ofReal_inv]
  congr 1
  change u⁻¹ = matrixTotal C⁻¹
  symm
  calc
    _ = 1 / u := (eq_div_iff hu).mpr (by rw [mul_comm, ← hrow])
    _ = _ := one_div u

private theorem inverse_wave_bound {v d a E : ℝ} (_hv : 0 < v) (hd : 0 < d)
    (hda : d ≤ a) (hE : E ≤ d / 2) (h : ‖(v⁻¹ : ℂ) - (a : ℂ)‖ ≤ E) :
    v ≤ 2 / d := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hi : d / 2 ≤ v⁻¹ := by linarith only [neg_le_of_abs_le h, hda, hE]
  have hi' := inv_anti₀ (show 0 < d / 2 by positivity) hi
  rwa [inv_inv, inv_div] at hi'

private theorem scheduled_precision_bound (hr : ReferenceTotals.partRef.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {θ : ℝ} (s : Stop b θ M)
    (hQ : IsDepthRatio b θ Q) (hθ : θ ≤ 1) {ν : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
    θ / (3 * (b : ℝ) ^ 2) ≤ matrixTotal (refCov b s.n (levelSide Q b M s.n) ν (s.sched s.n))⁻¹ := by
  obtain ⟨_, _, _, _, hr⟩ := hr
  have hs : s.sched s.n ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨s.sched_pos s.n, s.sched_n.trans_le (s.upper.trans hθ)⟩
  have hN : Even (levelSide Q b M s.n) := hQ.2.2.1.mul_right _
  have ht := (hr b s.three_le_b s.odd_b _ hN s.n ν hν (s.sched s.n) hs
    (s.one_le_sched_mul_sq hQ s.n_le)).2.2.2.1
  have hτ := tau_mem_Icc s.three_le_b s.n
  rw [ht, s.sched_n, ← div_eq_mul_inv]
  calc
    θ / (3 * (b : ℝ) ^ 2) = (θ / (b : ℝ) ^ 2) / 3 := by ring
    _ ≤ s.θ' / 3 := div_le_div_of_nonneg_right s.lower (by norm_num)
    _ ≤ s.θ' / (1 + s.θ' * tau b s.n) := by
      have hden : 0 < 1 + s.θ' * tau b s.n := by linarith [mul_nonneg s.θ'_pos.le hτ.1]
      apply div_le_div_of_nonneg_left s.θ'_pos.le hden
      linarith only [mul_le_mul (s.upper.trans hθ) hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1)]

/-- The positive-mass clause of Proposition 9.3. The lower-mass parameter
and depth threshold play no role in these bounds. -/
public theorem twoMassesAtStop_plus_of
    (hExports : FlowExports.Stmt) (hTune : TunedMass.Stmt) (hRef : ReferenceTotals.partRef.Stmt)
    (hAlias : GaussianReference.alias.Stmt)
    (hSum : SumOfLevelField.Stmt) (hGHS : GHSInequality.Stmt) (hDensity : DataGibbsIsProbability.Stmt) :
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ᶠ Cbar : ℝ in atTop, ∀ᶠ K' : ℝ in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (M : ℕ) (s : Stop b θ M), ∀ h : ℝ, 0 ≤ h →
    ∀ lam : ℝ, IsStopMass b Q M θ g s.n s.θ' Cbar K' lam →
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g h) ∧
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g 0) ∧
      HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) lam g) ∧
      (∀ x, Integrable (fun φ : TorusField (levelSide Q b M 0) => φ 0 * φ x)
        (torusGibbs (levelSide Q b M 0) lam g)) ∧
      torusPressure (levelSide Q b M 0) lam g h - torusPressure (levelSide Q b M 0) lam g 0 ≤
        C * ((b : ℝ) ^ s.n) ^ 2 * h ^ 2 ∧
      ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (levelSide Q b M 0) lam g ≤ C * ((b : ℝ) ^ s.n) ^ 2 := by
  obtain ⟨_, _, hExports⟩ := hExports
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hExports, hTune⟩ := (hExports.and hTune).exists
  filter_upwards [hExports, hTune, eventually_ge_atTop (3 : ℕ)] with b he ht hb
  intro _ ho
  filter_upwards [he ho, ht ho, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ he ht hθ
  obtain ⟨_, ht⟩ := ht.exists
  obtain ⟨_, ht⟩ := ht.exists
  intro Q _ hQ
  obtain ⟨_, _, _, Ct, hCt, ht⟩ := (ht Q hQ).exists
  filter_upwards [he Q hQ, ht] with Cbar he ht
  filter_upwards [he, ht] with K' he ht
  obtain ⟨Ce, hCe, he⟩ := he
  let d := θ / (3 * (b : ℝ) ^ 2)
  have hd : 0 < d := div_pos hQ.1 (by positivity)
  have hsmall : 0 < min 1 (d / (2 * Ce * Ct ^ 2)) := lt_min (by norm_num) (div_pos hd (by positivity))
  refine ⟨2 / d, by positivity, ?_⟩
  filter_upwards [he, ht, Ioo_mem_nhdsGT hsmall] with g he ht hg
  intro M s h hh lam hstop
  obtain ⟨α, β, hα, hβ, hcoords, hbounds⟩ := (ht M s).2 lam hstop
  obtain ⟨ν, r, gm, hc⟩ := hcoords.exists_isFlowCoords
  have hc' : IsFlowCoords b Q M θ g s.sched s.n {lam} ν r gm := by
    intro m hm l hl
    have hl' : l = lam := Set.mem_singleton_iff.mp hl
    subst l
    exact hc m hm lam ⟨hα, hβ⟩
  have hν := (hc s.n le_rfl lam ⟨hα, hβ⟩).2.1
  have hwin := ((hbounds ν r gm hc).1 s.n le_rfl).2.2.2 lam ⟨hα, hβ⟩
  have hgm0 := hwin.2.2.2.2.1
  have hgm := ((hbounds ν r gm hc).2.2.2.2 s.n le_rfl).2.2.2.2.1
  have hgm' : gm s.n lam ≤ Ct * g := by
    apply hgm.trans
    have hpos : 0 < g⁻¹ := inv_pos.mpr hg.1
    rw [div_eq_mul_inv]
    nth_rw 2 [← inv_inv g]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (le_add_of_nonneg_right (by positivity))) hCt.le
  have hE : Ce * gm s.n lam ^ 2 ≤ d / 2 := by
    have hg₁ : g ≤ 1 := (hg.2.trans_le (min_le_left _ _)).le
    have hgs : g ≤ d / (2 * Ce * Ct ^ 2) := (hg.2.trans_le (min_le_right _ _)).le
    have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_left hg₁ hg.1.le]
    have hh' := (le_div_iff₀ (show 0 < 2 * Ce * Ct ^ 2 by positivity)).mp hgs
    calc
      _ ≤ Ce * (Ct * g) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgm0.le hgm' 2) hCe.le
      _ = Ce * Ct ^ 2 * g ^ 2 := by ring
      _ ≤ Ce * Ct ^ 2 * g := mul_le_mul_of_nonneg_left hg₂ (by positivity)
      _ ≤ _ := by linarith only [show g * (2 * Ce * Ct ^ 2) = 2 * (Ce * Ct ^ 2 * g) by ring, hh']
  obtain ⟨hw, hwpos, _, herr, _⟩ := (he M s lam hstop ν r gm hc' s.n le_rfl).2.2.2.1 0
  have hN : Even (levelSide Q b M s.n) := hQ.2.2.1.mul_right _
  have hs : s.sched s.n ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨s.sched_pos s.n, s.sched_n.trans_le (s.upper.trans hθ.2.le)⟩
  have hC : (refCov b s.n (levelSide Q b M s.n) (ν s.n lam) (s.sched s.n)).PosDef := by
    obtain ⟨_, _, _, _, href⟩ := hRef
    exact (href b hb ho _ hN s.n _ hν _ hs (s.one_le_sched_mul_sq hQ s.n_le)).1
  rw [ref_zeroSymbol_inv hAlias hb ho hN s.n hν hs.1 hC] at herr
  have hwbd := inverse_wave_bound (sqNorm_toReal_pos_of_memLp hw hwpos) hd
    (scheduled_precision_bound hRef s hQ hθ.2.le hν) hE herr
  have hχ := (twoMasses_susceptibility_le hSum hDensity ho s.n_le hg.1 hw).trans
    (mul_le_mul_of_nonneg_left hwbd (sq_nonneg _))
  have hχ' : (∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (levelSide Q b M 0) lam g) ≤
      2 / d * ((b : ℝ) ^ s.n) ^ 2 := by simpa only [mul_comm] using hχ
  have hD := (hDensity g hg.1).2.2 (levelSide Q b M 0) lam
  refine ⟨(hD h).1, (hD 0).1, (hD 0).2, twoMasses_spinPair_integrable hDensity hg.1 lam 0,
    ?_, hχ'⟩
  refine (twoMasses_pressure_upper hDensity hGHS hg.1 hh).trans ?_
  rw [twoMasses_spinSum_second hDensity hg.1 lam]
  have hL : 0 < (levelSide Q b M 0 : ℝ) ^ 4 :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  apply (div_le_iff₀ hL).mpr
  have hmul := mul_le_mul_of_nonneg_right hχ' (sq_nonneg h)
  have hprod := mul_le_mul_of_nonneg_left hmul hL.le
  have hn : 0 ≤ (2 / d * ((b : ℝ) ^ s.n) ^ 2 * h ^ 2) * (levelSide Q b M 0 : ℝ) ^ 4 := by positivity
  calc
    _ = ((levelSide Q b M 0 : ℝ) ^ 4 *
        ((∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (levelSide Q b M 0) lam g) * h ^ 2)) / 2 := by ring
    _ ≤ ((levelSide Q b M 0 : ℝ) ^ 4 * (2 / d * ((b : ℝ) ^ s.n) ^ 2 * h ^ 2)) / 2 :=
      div_le_div_of_nonneg_right hprod (by norm_num)
    _ ≤ _ := by
      rw [mul_comm ((levelSide Q b M 0 : ℝ) ^ 4)]
      linarith only [hn]

/-- Proposition 9.3, paper lines 2802–2813. -/
public theorem twoMassesAtStop_of
    (h1 : Phi44.FlowExports.Stmt)
    (h2 : Phi44.TunedMass.Stmt)
    (h3 : Phi44.BelowTunedMass.Stmt)
    (h4 : Phi44.BoundsAtEveryField.Stmt)
    (h5 : Phi44.GaussianReference.Stmt)
    (h6 : Phi44.GaussianReference.alias.Stmt)
    (h7 : Phi44.ReferenceTotals.partRef.Stmt)
    (h8 : Phi44.ReferenceChain.Stmt)
    (h9 : Phi44.SumOfLevelField.Stmt)
    (h10 : Phi44.LevelLawChain.Stmt)
    (h11 : Phi44.GHSInequality.Stmt)
    (h12 : Phi44.InfraredBound.Stmt)
    (h13 : Phi44.DataGibbsIsProbability.Stmt)
    (h14 : Phi44.FlowDomain.Stmt)
    (h15 : Phi44.TorusFourier.Stmt) :
    Phi44.TwoMassesAtStop.Stmt := by
  have hp := twoMassesAtStop_plus_of h1 h2 h7 h6 h9 h11 h13
  have hm := twoMassesAtStop_minus_of h2 h3 h4 h5 h6 h7 h8 h9 h10 h12 h13 h14 h15
  unfold TwoMassesAtStop.Stmt
  filter_upwards [hp, hm, eventually_ge_atTop (3 : ℕ)] with b hp hm hb
  intro _ ho
  filter_upwards [hp ho, hm ho] with θ hp hm
  intro Q _ hQ
  obtain ⟨A, hA, hm⟩ := hm Q hQ
  refine ⟨A, hA, ?_⟩
  filter_upwards [hp Q hQ, hm] with Cbar hp hm
  filter_upwards [hp, hm] with K' hp hm
  obtain ⟨C, hC, hp⟩ := hp
  obtain ⟨c, hc, hm⟩ := hm
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hp, hm] with g hp hm
  intro n hn
  obtain ⟨M₀, hm⟩ := hm n hn
  refine ⟨M₀, fun M hnM θ' hθ' h hh => ?_⟩
  let s : Stop b θ M := ⟨n, θ', hb, ho, hQ.1, hn, hnM, hθ'.1, hθ'.2⟩
  exact ⟨hp M s h hh, fun hM => hm M hnM hM h hh⟩

end Phi44.Proofs
