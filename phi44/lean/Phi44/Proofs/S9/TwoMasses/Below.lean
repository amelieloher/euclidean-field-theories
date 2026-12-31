module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S9.TwoMasses.Balance
public import Phi44.Proofs.S9.TwoMasses.Depth
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith

/-! The below-tuned mass in Proposition 9.3, paper lines 2824–2851. -/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs

private theorem ref_curvature_upper {ν t τ a u q : ℝ} (hν : 1 / 2 ≤ ν)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hm : t * τ ≤ 1) (htq : t ≤ q ^ 2)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    t * (1 + t * τ)⁻¹ + ν * (-(a * u)) * ((1 + t * τ)⁻¹) ^ 2 ≤ q ^ 2 - a * u / 8 := by
  let D := (1 + t * τ)⁻¹
  have hD₀ : 0 < 1 + t * τ := by positivity
  have hD₁ : D ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht hτ))
  have hD₂ : 1 / 2 ≤ D := by
    change 1 / 2 ≤ (1 + t * τ)⁻¹
    rw [← one_div (1 + t * τ)]
    exact (le_div_iff₀ hD₀).mpr (by linarith only [hm])
  have hνD : (1 / 8 : ℝ) ≤ ν * D ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hD₂ 2
    have hh' := mul_le_mul hν hh (by positivity) (by linarith only [hν])
    norm_num at hh'
    exact hh'
  have hn := mul_le_mul_of_nonpos_right hνD (neg_nonpos.mpr (mul_nonneg ha hu))
  have hhq := (mul_le_of_le_one_right ht hD₁).trans htq
  change t * D + ν * (-(a * u)) * D ^ 2 ≤ _
  rw [mul_right_comm ν (-(a * u))]
  linarith only [hhq, hn, show (1 / 8 : ℝ) * (-(a * u)) = -(a * u / 8) by ring]

private theorem mean_lower_of_balance {q u C A J P Z : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (_hC : 0 < C) (hJ : 0 < J) (hP : 0 ≤ P) (hu : 0 ≤ u)
    (hqC : q ≤ C * u) (hA : 8 * C * (1 + P + J) ≤ A)
    (h : 0 ≤ q ^ 2 - A * u / 8 + (q * P + J * Real.sqrt q * Z)) :
    Real.sqrt q ≤ Z := by
  have hA' : (1 + P + J) * q ≤ A * u / 8 := by
    calc
      _ ≤ (1 + P + J) * (C * u) := mul_le_mul_of_nonneg_left hqC (by positivity)
      _ = (8 * C * (1 + P + J)) * u / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hu) (by norm_num)
  have hq₂ : q ^ 2 ≤ q := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hq₁ hq.le
  have hfin : (J * Real.sqrt q) * Real.sqrt q ≤ (J * Real.sqrt q) * Z := by
    rw [mul_assoc, Real.mul_self_sqrt hq.le]
    linarith only [h, hA', hq₂]
  exact le_of_mul_le_mul_left hfin (mul_pos hJ (Real.sqrt_pos.mpr hq))

private theorem below_coarse_mean
    (hGauss : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hFourier : TorusFourier.Stmt) (hTot : ReferenceTotals.partRef.Stmt)
    {b Q M n : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) (_hn : n ≤ M)
    {mass g : ℝ} (hD : HasGibbsDensity (flowEnergy b Q M mass g n))
    (hL₂ : MemLp id 2 (levelLaw b Q M mass g n))
    {ν t θ gm K A u Cb Cminus B D r : ℝ}
    (hRef : ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ), ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
        ∀ x y, |refCov b m N ν t x y| ≤ D / (1 + torusDist x y) ^ 2)
    (hθ : θ ≤ 1) (hr : 0 < r) (hK : 0 < K) (hCb : 0 < Cb)
    (hCminus : 0 < Cminus) (hB : 0 < B) (hD₀ : 0 < D)
    (hA₀ : 0 ≤ A) (hu : 0 ≤ u) (hgm : 0 < gm) (hgm₁ : gm ≤ 1)
    (hgm₂ : gm ≤ Cminus * u) (ht₂ : t ≤ gm ^ 2) (htτ : t * tau b n ≤ 1)
    (hA : 8 * Cminus * (1 + Cb * K ^ 2 * convexExpMass r ^ 4 * (B + D) +
      K * convexExpMass r ^ 3) ≤ A)
    (hReg : IsRegularEnergy (flowEnergy b Q M mass g n))
    (hCoord : IsCoords b n (levelSide Q b M n) θ t (flowEnergy b Q M mass g n) ν (-(A * u)) gm)
    (h3 : ∀ z xs, |derivEntry 3 (flowEnergy b Q M mass g n) z xs| ≤
      K * Real.sqrt gm * env r 1 xs)
    (h4 : ∀ z xs, |derivEntry 4 (flowEnergy b Q M mass g n) z xs| ≤
      Cb * (K * Real.sqrt gm) ^ 2 * env r 1 xs)
    (hvar : ∀ x, Integrable (fun φ => (φ x - twoMassesFieldMean φ) ^ 2) (levelLaw b Q M mass g n) ∧
      ∫ φ, (φ x - twoMassesFieldMean φ) ^ 2 ∂levelLaw b Q M mass g n ≤ B) :
    Real.sqrt gm ≤ ∫ φ, |twoMassesFieldMean φ| ∂levelLaw b Q M mass g n := by
  let N := levelSide Q b M n
  let H := flowEnergy b Q M mass g n
  let ρ := refLaw b n N ν t
  let : IsProbabilityMeasure ρ := by
    unfold ρ refLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_ofLp 2 (fun _ : TorusSite N => ℝ)).measurable.aemeasurable).2 inferInstance
  have hN : Even N := hQ.mul_right _
  have ht := hCoord.1.1.1
  have hν := hCoord.2.1
  have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hCoord.1.1.2.trans hθ⟩
  have hC : (refCov b n N ν t).PosDef := by
    obtain ⟨_, _, _, _, hG⟩ := hGauss
    exact ((hG b hb ho).1 N hN n ν hν t ht').1
  have hR : ∀ x, Integrable (fun φ => φ x ^ 2) ρ ∧ ∫ φ, φ x ^ 2 ∂ρ ≤ D := by
    intro x
    obtain ⟨hi, hI⟩ := twoMasses_ref_square_integral hC x
    refine ⟨hi, hI.le.trans ((le_abs_self _).trans ?_)⟩
    simpa only [torusDist, cdist, sub_self, ZMod.val_zero, min_self, Finset.sum_const_zero,
      Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sqrt_zero, add_zero, one_pow, div_one] using
      hRef N hN n ν hν t ht' hCoord.1.2.1 0 0
  have hbal := twoMasses_curvature_balance hReg hD hL₂ hr
    (show 0 ≤ K * Real.sqrt gm by positivity) (show 0 ≤ Cb * (K * Real.sqrt gm) ^ 2 by positivity)
    h3 h4 hvar hR
  rw [twoMasses_ref_curvature hAlias hFourier hTot hb ho hN hθ hCoord, ← mul_add] at hbal
  have hbal' := nonneg_of_mul_nonneg_right hbal
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _)
  have hneg := ref_curvature_upper hν.1 ht.le (tau_mem_Icc hb n).1 htτ ht₂ hA₀ hu
  have hfinal := hbal'.trans (add_le_add_left hneg _)
  have he : Cb * (K * Real.sqrt gm) ^ 2 * convexExpMass r ^ 4 * (B + D) =
      gm * (Cb * K ^ 2 * convexExpMass r ^ 4 * (B + D)) := by
    rw [mul_pow, Real.sq_sqrt hgm.le]
    ring
  rw [he, mul_right_comm K (Real.sqrt gm)] at hfinal
  exact mean_lower_of_balance hgm hgm₁ hCminus (mul_pos hK (pow_pos (convexExpMass_pos hr) _))
    (by positivity) hu hgm₂ hA hfinal

/-- The negative-mass clause of Proposition 9.3. -/
public theorem twoMassesAtStop_minus_of
    (hTune : TunedMass.Stmt) (hBelow : BelowTunedMass.Stmt) (hBounds : BoundsAtEveryField.Stmt)
    (hGauss : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hTotal : ReferenceTotals.partRef.Stmt) (hRefChain : ReferenceChain.Stmt)
    (hSum : SumOfLevelField.Stmt) (hChain : LevelLawChain.Stmt) (hIR : InfraredBound.Stmt)
    (hDensity : DataGibbsIsProbability.Stmt) (hDom : FlowDomain.Stmt) (hFourier : TorusFourier.Stmt) :
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Cbar : ℝ in atTop, ∀ᶠ K' : ℝ in atTop,
    ∃ c > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∃ M₀ : ℕ, ∀ M : ℕ, n ≤ M → M₀ ≤ M →
    ∀ h : ℝ, 0 ≤ h → ∀ lam : ℝ, IsBelowMass b Q M θ g n A Cbar K' lam →
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g h) ∧
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g 0) ∧
      c * ((b : ℝ) ^ n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) * h -
        Real.log 2 / ((levelSide Q b M 0 : ℕ) : ℝ) ^ 4 ≤
        torusPressure (levelSide Q b M 0) lam g h - torusPressure (levelSide Q b M 0) lam g 0 := by
  obtain ⟨_, _, hBounds⟩ := hBounds
  obtain ⟨_, hTune, hBelow, hBounds⟩ := (hTune.and (hBelow.and hBounds)).exists
  obtain ⟨_, hTune, hBelow, hBounds⟩ := (hTune.and (hBelow.and hBounds)).exists
  obtain ⟨_, hTune, hBelow, hBounds⟩ := (hTune.and (hBelow.and hBounds)).exists
  obtain ⟨_, hTune, hBelow, hBounds⟩ := (hTune.and (hBelow.and hBounds)).exists
  have hRate : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hr, hTune, hBelow, _, _, hBounds⟩ :=
    (hRate.and (hTune.and (hBelow.and hBounds))).exists
  obtain ⟨B, hB, hFluc⟩ := twoMasses_centered_L2_bound hChain hDensity hIR hAlias hFourier hRefChain hGauss
  have hGauss' := hGauss
  obtain ⟨_, _, D, hD₀, hReference⟩ := hGauss
  filter_upwards [hTune, hBelow, eventually_ge_atTop (3 : ℕ)] with b he hl hb
  intro _ ho
  have hRef (N : ℕ) [NeZero N] (hN : Even N) (m : ℕ) (ν : ℝ)
      (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
      (hIR : 1 ≤ t * (N : ℝ) ^ 2) :
      ∀ x y, |refCov b m N ν t x y| ≤ D / (1 + torusDist x y) ^ 2 :=
    ((hReference b hb ho).1 N hN m ν hν t ht).2.2.2.2.2.2.2.1 hIR
  filter_upwards [he ho, hl ho, hBounds b hb ho, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ he hl hBound hθ
  obtain ⟨_, he, hl, hBound⟩ := (he.and (hl.and hBound)).exists
  obtain ⟨_, he, hl, Cb, hCb, hBound, _⟩ := (he.and (hl.and hBound)).exists
  intro Q _ hQ
  obtain ⟨K, hK, ⟨_, _, _, _, he⟩, ⟨cminus, hcminus, Cminus, hCminus, hl⟩⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((he Q hQ).and (hl Q hQ))).exists
  let A := 1 + 8 * Cminus * (1 + Cb * K ^ 2 * convexExpMass r ^ 4 * (B + D) +
    K * convexExpMass r ^ 3)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hkr := convexExpMass_pos (show 0 < r from hr)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A, hA, ?_⟩
  filter_upwards [he, hl A hA] with Cbar he hl
  filter_upwards [he, hl] with K' he hl
  refine ⟨Real.sqrt cminus / 2, by positivity, ?_⟩
  filter_upwards [he, hl, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g he hl hg
  intro n hn
  let u := (g⁻¹ + (n : ℝ))⁻¹
  have hden : 0 < g⁻¹ + (n : ℝ) := by have hh := hg.1; positivity
  have hu : 0 < u := inv_pos.mpr hden
  let d := cminus * u
  have hd : 0 < d := mul_pos hcminus hu
  obtain ⟨M₀, hM₀⟩ := twoMasses_depth_cutoff (Q := Q) (n := n) hb hQ.1 hd
  refine ⟨M₀, fun M hnM hcut h hh lam hlam => ?_⟩
  let N := levelSide Q b M n
  let H := flowEnergy b Q M lam g n
  let t := schedAt b M θ n
  let s := Stop.last b θ M (hn.trans hnM) hb ho hQ.1
  obtain ⟨lamM, hlamM, _⟩ := (he M s).1
  obtain ⟨_, _, hcoords, hbelow⟩ := (hl M n hn hnM).2 lam hlam lamM hlamM
  obtain ⟨ν, rco, gm, hco⟩ := hcoords.exists_isFlowCoords
  obtain ⟨hWin, hrco, hgml, hgmu⟩ := hbelow ν rco gm hco
  have hw := hWin n le_rfl
  have hgm := hw.2.2.2.2.1
  have hgm₁ : gm n lam ≤ 1 := hw.2.2.2.2.2.1.trans (by linarith only [hg.2])
  have hAdm := hw.2.1
  obtain ⟨ν₀, t₀, hBase⟩ := hAdm.2.2.1
  have hThirdFourth (z : TorusField N) :=
    (hBound N (hQ.2.2.1.mul_right _) n (K * Real.sqrt (gm n lam)) H hAdm ν₀ hBase.1
      t₀ hBase.2.1 _ hAdm.1.1.le hBase.2.2.1 z).2.2.2.2
  have hCoord : IsCoords b n N θ t H (ν n lam) (-(A * u)) (gm n lam) := by
    simpa only [hrco, t, u, div_eq_mul_inv] using hw.2.2.1
  have hdBelow : d ≤ gm n lam := by simpa only [d, u, div_eq_mul_inv] using hgml
  obtain ⟨ht, htτ, hnoise⟩ := hM₀ M hcut hnM
  have hmean := below_coarse_mean hGauss' hAlias hFourier hTotal hb ho hQ.2.2.1 hnM
    ((hDom b Q M lam g hg.1).2.2.1 n hnM) (twoMasses_level_L2 hChain hDensity hg.1 n hnM)
    hRef hθ.2.le hr hK₀ hCb hCminus hB hD₀ (by linarith only [hA]) hu.le hgm hgm₁
    (by simpa only [u, div_eq_mul_inv] using hgmu)
    (ht.trans (pow_le_pow_left₀ hd.le hdBelow 2)) htτ (by dsimp [A]; linarith)
    hAdm.2.1 hCoord (fun z => (hThirdFourth z).1) (fun z => (hThirdFourth z).2.1)
    (hFluc b Q M hb ho hQ.2.2.1 lam g hg.1 n hnM)
  have hpress := twoMasses_pressure_from_coarse_mean hSum hDensity (Q := Q) ho hnM hg.1 hh
    ((Real.sqrt_le_sqrt hdBelow).trans hmean) hnoise
  have hDens := (hDensity g hg.1).2.2 (levelSide Q b M 0) lam
  refine ⟨(hDens h).1, (hDens 0).1, ?_⟩
  have hdEq : Real.sqrt d = Real.sqrt cminus * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) := by
    rw [show d = cminus * (g⁻¹ + (n : ℝ))⁻¹ from rfl, Real.sqrt_mul hcminus.le,
      Real.sqrt_eq_rpow ((g⁻¹ + (n : ℝ))⁻¹), Real.rpow_neg_eq_inv_rpow]
  convert hpress using 1
  rw [hdEq]
  ring

end Phi44.Proofs
