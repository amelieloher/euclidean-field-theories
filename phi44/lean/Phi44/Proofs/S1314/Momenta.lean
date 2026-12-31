module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S1314.Analytic.TorusSolutions
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.Periodic
import Phi44.Proofs.S1314.Mobility.TunedExtract
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Momenta.Variational
import Phi44.Proofs.S1314.Momenta.Scales

/-!
# Lemma 13.9, small momenta

The torus comparison at lines 4745–4751 uses a secant at zero momentum
to bound the norm of the minimizer. The finite-increment bound of Lemma 13.7
then sums the growth over the last logarithmically many scale bands.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

open SmallMomentumAux MobilityAux

private theorem zero_mem_brillouin : (0 : Fin 4 → ℝ) ∈ brillouinZone := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]

private theorem continuous_smallMomentum_symbol : Continuous latticeSymbol := by
  unfold latticeSymbol
  fun_prop

private theorem latticeSymbol_period (q : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    latticeSymbol (fun k => q k + (2 * Real.pi) * n k) = latticeSymbol q := by
  unfold latticeSymbol
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change 1 - Real.cos (q k + (2 * Real.pi) * n k) = _
  rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]

private theorem latticeSymbol_torusBZ {L : ℕ} [NeZero L] (k : TorusSite L) :
    latticeSymbol (torusMomentum k) = latticeSymbol (torusMomentumBZ k) := by
  unfold latticeSymbol
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg Complex.re (exp_I_torusMomentumBZ_eq k i)
  simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add,
    Real.exp_zero] at h
  rw [h]

private theorem alphaSymbol_period {Ω : Type} [MeasurableSpace Ω] (φ : ℝ → Ω → Field)
    (P : Measure Ω) (R : ℝ) (q : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    alphaSymbol φ P R (fun k => q k + (2 * Real.pi) * n k) = alphaSymbol φ P R q := by
  simp only [alphaSymbol, symbolAtInfinity, dynSymbol_add_period]

private theorem rate_comparison {r : ℝ} (hr : 0 < r) :
    ((2 * r) ^ 2)⁻¹ < (r ^ 2)⁻¹ ∧ 2 * ((r ^ 2)⁻¹ - ((2 * r) ^ 2)⁻¹) ≥ (r ^ 2)⁻¹ := by
  have he : ((2 * r) ^ 2)⁻¹ = (r ^ 2)⁻¹ / 4 := by field_simp; ring
  rw [he]
  have hp : 0 < (r ^ 2)⁻¹ := by positivity
  constructor <;> linarith only [hp]

private theorem abs_alpha_of_symbol_comparison {r a b u w : ℝ}
    (ha : 0 ≤ a - b) (ha' : a - b ≤ 4 * w) (hu : 0 ≤ u) (hu' : u ≤ 4 * w) :
    |r ^ 2 * (a - u) - r ^ 2 * b| ≤ 4 * r ^ 2 * w := by
  rw [show r ^ 2 * (a - u) - r ^ 2 * b = r ^ 2 * (a - b - u) by ring, abs_mul,
    abs_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ r ^ 2 * (4 * w) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg r)
    _ = _ := by ring

/-- Lemma 13.9, paper lines 4732–4756. -/
public theorem smallMomenta_of (h1 : Phi44.KernelTorus.Stmt) (h2 : Phi44.InfiniteVolume.partLimits.Stmt)
    (h3 : Phi44.InfiniteVolume.partBounds.Stmt) (_h4 : Phi44.ResponseAllMomenta.Stmt)
    (_h5 : Phi44.ResponseUpToWavelength.Stmt) (_h6 : Phi44.ResponseComparison.Stmt)
    (_h7 : Phi44.ResponseIdentities.Stmt) (_h8 : Phi44.ResponseFamily.ExistsUnique.Stmt)
    (_h9 : Phi44.FlowExports.Stmt) (h10 : Phi44.TunedMass.Stmt) (h11 : Phi44.TorusLangevinExists.Stmt)
    (_h12 : Phi44.ChainConsistency.Stmt) (_h13 : Phi44.ChainDomination.Stmt) : Phi44.SmallMomenta.Stmt := by
  classical
  unfold SmallMomenta.Stmt
  refine tunedEventually_mono ?_ (tunedEventually_and h2 (tunedEventually_and h3 (tunedMass_extract h10)))
  rintro D ⟨hLimits, ⟨C, hC, hBounds⟩, ⟨c, hc, u, hu, hTune⟩, hb₃⟩
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  obtain ⟨X, hX, hcount⟩ := exists_scale_count (u := u) hb
  let J := 2 + (1 + |Real.log u|) / Real.log (D.b : ℝ)
  let K := ((D.b : ℝ) ^ 2 - 1) * (C * (2 * u / c)) ^ 2
  have hK : 0 ≤ K := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hb.le)) (sq_nonneg _)
  have hJ : 0 < J := by dsimp [J]; positivity [Real.log_pos hb]
  let B := (4 + 8 * C) / c ^ 2
  refine ⟨B + 2 * J * K, by positivity, ?_⟩
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g < min (1 / C) X⁻¹ :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by positivity) (inv_pos.mpr (by linarith))))
  filter_upwards [hLimits, hBounds, hTune, self_mem_nhdsWithin, hsmall] with g hL hB hT hg hgs
  have hg : 0 < g := hg
  have hCg : C * g ≤ 1 := by
    have := (lt_min_iff.mp hgs).1.le
    simpa only [mul_comm g C] using (le_div_iff₀ hC).mp this
  have hXg : X ≤ g⁻¹ := by
    have hX₀ : 0 < X := by linarith
    have hs := (lt_min_iff.mp hgs).2
    exact (le_inv_comm₀ hX₀ hg).mpr hs.le
  intro T Ω _ P _ ξ φ hφ
  have hcr (m : ℕ) : c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ u / (g⁻¹ + m) := by
    refine ⟨ge_of_tendsto (T.tendsto_coup m) ?_, le_of_tendsto (T.tendsto_coup m) ?_⟩ <;>
      filter_upwards [eventually_ge_atTop (max 1 m)] with M hM <;>
      have h := hT T M (le_trans (le_max_left _ _) hM) m (le_trans (le_max_right _ _) hM)
    · exact h.1
    · exact h.2.1
  obtain ⟨hgrid, hA, hInf, -, -, -, hInf0⟩ := hL T Ω P ξ φ hφ
  have hw p hp := hB T Ω P ξ φ hφ p hp
  have hlow (j : ℕ) : 0 < D.ell j := pow_pos (zero_lt_one.trans hb) j
  have hell (j : ℕ) : D.ell j ≤ D.ell (j + 1) := pow_le_pow_right₀ hb.le (Nat.le_succ j)
  have hz (j : ℕ) : (dynSymbol φ P (D.ell j) 0).re ≤ 2 * ((D.ell j) ^ 2)⁻¹ := by
    have h := ((hw 0 zero_mem_brillouin).2.1 j (D.ell j) ⟨le_rfl, hell j⟩).2
      (by simpa [latticeSymbol] using (inv_nonneg.mpr (sq_nonneg (D.ell j))))
    rw [alphaSymbol, hInf0, sub_zero] at h
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos (hlow j))).mpr
    nlinarith only [h, hCg]
  let Ωs M := Ω × TorusField (D.side M)
  let Ps (M : ℕ) : Measure (Ωs M) := P.prod (T.gibbs M)
  let (M : ℕ) : IsProbabilityMeasure (T.gibbs M) :=
    analytic_torusGibbs_probability (D.side M) (T.lam M) g hg
  let (M : ℕ) : IsProbabilityMeasure (Ps M) := by dsimp [Ps]; infer_instance
  choose ξs φs hsol using fun M : ℕ =>
    exists_torus_solution_from_lattice_noise h11 P hφ.noise (D.side M) (T.lam M) g hg
  have hker M := h1 (D.side M) (T.lam M) g hg (Ωs M) (Ps M) (ξs M) (φs M) (hsol M)
  have hA0 (r : ℝ) (hr : 0 < r) :
      Tendsto (fun M => (torusDynSymbol (φs M) (Ps M) r 0).re) atTop
        (𝓝 (dynSymbol φ P r 0).re) := by
    have h0 : Tendsto (fun M => torusMomentumBZ (0 : TorusSite (D.side M))) atTop (𝓝 0) := by
      have hzero (M : ℕ) : torusMomentumBZ (0 : TorusSite (D.side M)) = 0 := by
        ext i
        simp [torusMomentumBZ, ZMod.valMinAbs_def_pos]
      simp only [hzero, tendsto_const_nhds]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((hgrid 0 zero_mem_brillouin _ h0 r hr).1 Ωs Ps ξs φs (fun M _ => hsol M))
  have hshort (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) (j : ℕ) :
      0 ≤ (dynSymbol φ P (D.ell j) p).re - (dynSymbol φ P (D.ell j) 0).re ∧
        (dynSymbol φ P (D.ell j) p).re - (dynSymbol φ P (D.ell j) 0).re ≤ 4 * latticeSymbol p := by
    obtain ⟨ks, hks⟩ := exists_torusMomentumBZ_tendsto D.side
      (tendsto_tunedSide_atTop D (by omega)) hp
    let r := D.ell j
    have hr : 0 < r := hlow j
    let s := (r ^ 2)⁻¹
    let t := ((2 * r) ^ 2)⁻¹
    let a (M : ℕ) := (torusDynSymbol (φs M) (Ps M) r 0).re
    let b (M : ℕ) := (torusDynSymbol (φs M) (Ps M) r (ks M)).re
    let d (M : ℕ) := (torusDynSymbol (φs M) (Ps M) (2 * r) 0).re
    have ha := hA0 r hr
    have hd := hA0 (2 * r) (by positivity)
    have hq := Complex.continuous_re.continuousAt.tendsto.comp
      ((hgrid p hp ks hks r hr).1 Ωs Ps ξs φs (fun M _ => hsol M))
    have hdisp : Tendsto (fun M => latticeSymbol (torusMomentum (ks M))) atTop (𝓝 (latticeSymbol p)) := by
      simpa only [latticeSymbol_torusBZ, Function.comp_def] using continuous_smallMomentum_symbol.continuousAt.tendsto.comp hks
    have hnon M : a M ≤ b M := ((hker M).2.2.2.2.2 r hr (ks M)).2.2.2.2.2.1
    have hst : t < s := (rate_comparison hr).1
    have hv M : b M - a M ≤ latticeSymbol (torusMomentum (ks M)) * ((a M - d M) / (s - t)) := by
      have ha' := ((hker M).2.2.2.2.2 r hr 0).2.2.1
      have hb' := ((hker M).2.2.2.2.2 r hr (ks M)).2.2.1
      have hd' := ((hker M).2.2.2.2.2 (2 * r) (by positivity) 0).2.2.1
      have hzero : torusMomentum (0 : TorusSite (D.side M)) = 0 := by ext i; simp [torusMomentum]
      rw [hzero] at ha' hd'
      exact variational_comparison (T.lam M) g _ hst ha' hb' hd'
    have hpass := le_of_tendsto_of_tendsto (hq.sub ha)
      (hdisp.mul ((ha.sub hd).div_const (s - t))) (Eventually.of_forall hv)
    have hdpos : 0 ≤ (dynSymbol φ P (2 * r) 0).re :=
      (inv_nonneg.mpr (sq_nonneg _)).trans (hA 0 (2 * r) (by positivity)).2.2.2.2.1
    have hratio : ((dynSymbol φ P r 0).re - (dynSymbol φ P (2 * r) 0).re) / (s - t) ≤ 4 := by
      apply (div_le_iff₀ (sub_pos.mpr hst)).mpr
      have hz' : (dynSymbol φ P r 0).re ≤ 2 * s := hz j
      have hgap : s ≤ 2 * (s - t) := (rate_comparison hr).2
      linarith only [hz', hdpos, hgap]
    have hω : 0 ≤ latticeSymbol p :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (p k)))
    refine ⟨sub_nonneg.mpr (le_of_tendsto_of_tendsto ha hq (Eventually.of_forall hnon)), ?_⟩
    exact hpass.trans ((mul_le_mul_of_nonneg_left hratio hω).trans_eq (mul_comm _ _))
  have hInfshort (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      0 ≤ symbolAtInfinity φ P p ∧ symbolAtInfinity φ P p ≤ 4 * latticeSymbol p := by
    have he : Tendsto D.ell atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
    have he' := ((hInf p).comp he).sub ((hInf 0).comp he)
    rw [hInf0, sub_zero] at he'
    exact ⟨ge_of_tendsto he' (Eventually.of_forall fun j => (hshort p hp j).1),
      le_of_tendsto he' (Eventually.of_forall fun j => (hshort p hp j).2)⟩
  have hαshort (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) (j : ℕ) :
      |alphaSymbol φ P (D.ell j) p - alphaSymbol φ P (D.ell j) 0| ≤
        4 * D.ell j ^ 2 * latticeSymbol p := by
    simp only [alphaSymbol, hInf0, sub_zero]
    exact abs_alpha_of_symbol_comparison (hshort p hp j).1 (hshort p hp j).2
      (hInfshort p hp).1 (hInfshort p hp).2
  intro m R hR p hp
  obtain ⟨q, hq, v, hv⟩ := exists_brillouin_representative p
  have hpq : p = fun k => q k + (2 * Real.pi) * v k := funext hv
  rw [hpq, alphaSymbol_period]
  rw [hpq, latticeSymbol_period] at hp
  let x := g⁻¹ + (m : ℝ)
  let z := T.critG m
  have hx : X ≤ x := hXg.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hx₀ : 0 < x := by linarith
  have hz₀ : 0 < z := (div_pos hc hx₀).trans_le (hcr m).1
  have hxz : c ≤ z * x := (div_le_iff₀ hx₀).mp (hcr m).1
  obtain ⟨k, hkpow, hkx, hklog⟩ := hcount x hx z (hcr m).2 hz₀
  let n := m - k
  have hnm : n ≤ m := Nat.sub_le _ _
  have hR₀ : 0 < R := (hlow m).trans_le hR.1
  have hshort₀ : |alphaSymbol φ P (D.ell n) q - alphaSymbol φ P (D.ell n) 0| ≤ B * z ^ 2 := by
    by_cases hkm : k ≤ m
    · have hnx : D.ell n * x ≤ R := by
        calc
          _ ≤ D.ell n * (D.b : ℝ) ^ k := mul_le_mul_of_nonneg_left hkpow (hlow n).le
          _ = D.ell m := by
            change (D.b : ℝ) ^ n * (D.b : ℝ) ^ k = (D.b : ℝ) ^ m
            rw [← pow_add, show n + k = m by dsimp [n]; omega]
          _ ≤ R := hR.1
      have hnr : D.ell n / R ≤ z / c := by
        apply (div_le_div_iff₀ hR₀ hc).mpr
        have h1' := mul_le_mul_of_nonneg_left hxz (hlow n).le
        have h2' := mul_le_mul_of_nonneg_left hnx hz₀.le
        nlinarith only [h1', h2']
      calc
        _ ≤ 4 * D.ell n ^ 2 * latticeSymbol q := hαshort q hq n
        _ ≤ 4 * D.ell n ^ 2 * (R ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 4 * (D.ell n / R) ^ 2 := by rw [div_pow, div_eq_mul_inv]; ring
        _ ≤ 4 * (z / c) ^ 2 := by gcongr; exact div_nonneg (hlow n).le hR₀.le
        _ ≤ B * z ^ 2 := by
          dsimp [B]
          rw [div_pow]
          have he : 4 * (z ^ 2 / c ^ 2) = 4 / c ^ 2 * z ^ 2 := by ring
          rw [he]
          gcongr
          linarith
    · have hn : n = 0 := by dsimp [n]; omega
      have hn' : D.ell n = 1 := by rw [hn]; rfl
      have hmx : (m : ℝ) ≤ x / 2 := (by exact_mod_cast (show m ≤ k by omega) : (m : ℝ) ≤ k).trans hkx
      have hgx : x ≤ 2 * g⁻¹ := by dsimp [x] at hmx ⊢; linarith
      have hgz : g ≤ 2 * z / c := by
        apply (le_div_iff₀ hc).mpr
        have h := mul_le_mul_of_nonneg_left (hxz.trans (mul_le_mul_of_nonneg_left hgx hz₀.le)) hg.le
        rwa [show g * (z * (2 * g⁻¹)) = 2 * z by field_simp] at h
      rw [hn']
      have hq₁ := ((hw q hq).1 1 1 zero_lt_one le_rfl).2.2.2.2
      have h0₁ := ((hw 0 zero_mem_brillouin).1 1 1 zero_lt_one le_rfl).2.2.2.2
      have hh : |alphaSymbol φ P 1 q - alphaSymbol φ P 1 0| ≤ 2 * C * g ^ 2 := by
        apply abs_le.mpr
        simp only [one_pow, mul_one] at hq₁ h0₁
        have hCg₂ : 0 ≤ C * g ^ 2 := mul_nonneg hC.le (sq_nonneg _)
        exact ⟨by linarith only [hq₁.1, h0₁.2, hCg₂],
          by linarith only [hq₁.2, h0₁.1, hCg₂]⟩
      refine hh.trans ((show 2 * C * g ^ 2 ≤ 2 * C * (2 * z / c) ^ 2 from by gcongr).trans ?_)
      dsimp [B]
      rw [div_pow]
      have he : 2 * C * ((2 * z) ^ 2 / c ^ 2) = (8 * C / c ^ 2) * z ^ 2 := by ring
      rw [he]
      gcongr
      linarith
  have hstep (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) (j : ℕ) (hj : j ∈ Set.Icc n m)
      (r : ℝ) (hr : r ∈ Set.Icc (D.ell j) (D.ell (j + 1))) :
      0 ≤ alphaSymbol φ P r p - alphaSymbol φ P (D.ell j) p ∧
        alphaSymbol φ P r p - alphaSymbol φ P (D.ell j) p ≤ K * z ^ 2 := by
    have hy : x / 2 ≤ g⁻¹ + (j : ℝ) := by
      have hj' : (m : ℝ) ≤ (j : ℝ) + k := by exact_mod_cast (show m ≤ j + k by have := hj.1; dsimp [n] at this; omega)
      dsimp [x] at hkx ⊢
      linarith only [hj', hkx]
    have hcz : T.critG j ≤ (2 * u / c) * z := by
      refine (hcr j).2.trans ?_
      calc
        _ ≤ u / (x / 2) := div_le_div_of_nonneg_left hu.le (by positivity) hy
        _ = (2 * u / c) * (c / x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcr m).1 (by positivity)
    have hgj : 0 ≤ T.critG j := (div_nonneg hc.le (by positivity)).trans (hcr j).1
    have hinc := (hw p hp).1 r (D.ell j) (hlow j) hr.1
    have hW := ((hw p hp).2.1 j (D.ell j) ⟨le_rfl, hell j⟩).1
    have hratio : r / D.ell j ≤ D.b := by
      apply (div_le_iff₀ (hlow j)).mpr
      exact hr.2.trans_eq (by change (D.b : ℝ) ^ (j + 1) = _; rw [pow_succ, mul_comm]; rfl)
    have hratio₀ : 1 ≤ r / D.ell j := (one_le_div (hlow j)).mpr hr.1
    refine ⟨sub_nonneg.mpr hinc.2.2.1, hinc.2.2.2.1.trans ?_⟩
    calc
      _ ≤ ((r / D.ell j) ^ 2 - 1) * (C * T.critG j * D.ell j) ^ 2 / D.ell j ^ 2 := by
        gcongr
        nlinarith only [hratio₀]
      _ = ((r / D.ell j) ^ 2 - 1) * (C * T.critG j) ^ 2 := by
        field_simp [(hlow j).ne']
      _ ≤ ((D.b : ℝ) ^ 2 - 1) * (C * ((2 * u / c) * z)) ^ 2 := by
        gcongr
        exact sub_nonneg.mpr (one_le_pow₀ hb.le)
      _ = K * z ^ 2 := by dsimp [K]; ring
  have hband (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      0 ≤ alphaSymbol φ P R p - alphaSymbol φ P (D.ell n) p ∧
        alphaSymbol φ P R p - alphaSymbol φ P (D.ell n) p ≤
          (((m - n : ℕ) : ℝ) + 1) * (K * z ^ 2) :=
    band_increment hb hnm hR (hstep p hp)
  have hqinc := hband q hq
  have h0inc := hband 0 zero_mem_brillouin
  have hkn : (m - n : ℕ) ≤ k := by dsimp [n]; omega
  have hKL : (((m - n : ℕ) : ℝ) + 1) * (K * z ^ 2) ≤ J * (1 + |Real.log z|) * (K * z ^ 2) :=
    mul_le_mul_of_nonneg_right
      ((add_le_add (show ((m - n : ℕ) : ℝ) ≤ k by exact_mod_cast hkn) (le_refl (1 : ℝ))).trans hklog)
      (mul_nonneg hK (sq_nonneg z))
  change |alphaSymbol φ P R q - alphaSymbol φ P R 0| ≤ (B + 2 * J * K) * z ^ 2 * (1 + |Real.log z|)
  rw [show alphaSymbol φ P R q - alphaSymbol φ P R 0 =
    (alphaSymbol φ P R q - alphaSymbol φ P (D.ell n) q) +
      (alphaSymbol φ P (D.ell n) q - alphaSymbol φ P (D.ell n) 0) +
      -(alphaSymbol φ P R 0 - alphaSymbol φ P (D.ell n) 0) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg, abs_of_nonneg hqinc.1, abs_of_nonneg h0inc.1]
  have hBz : B * z ^ 2 ≤ B * z ^ 2 * (1 + |Real.log z|) :=
    le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log z)])
  nlinarith only [hshort₀, hqinc.2.trans hKL, h0inc.2.trans hKL, hBz]

end Phi44.Proofs
