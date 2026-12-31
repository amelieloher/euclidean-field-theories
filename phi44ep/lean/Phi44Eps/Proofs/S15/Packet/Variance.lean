module

public import Phi44Eps.Statements.S15.ResponseStatements
import Mathlib.Analysis.SpecialFunctions.Exponential
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.S15.Fluctuations.Variance
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.Packet.Limit
import Phi44Eps.Proofs.S15.Packet.Shift
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S18A.ToSpins.Packet
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The variance of a wave packet

Paper `paper/phi44eps.tex`, `l.vol.packet` (line 5937), e.vol.packet, with its proof (lines 5947–5957). Let `v` be the periodisation of `v_L` on a torus that is good up to `L`.
* `torus_upper`: Lemma 15.5 at `r = L`, with `⟨v, G_L v⟩ ≤ χ_L |v|²`.
* `torus_lower`: Lemma 15.5 at `r = θL`. The Fourier transform of `v` is supported in `{|p| ≤ 1.1/L}`, so `⟨v, G_r v⟩ ≥ (χ_r - ½(1.1/L)² ∑ |x|² G_r(x)) |v|² ≥ (c - Cθ²) r^α |v|²`.
* `exists_small_coupling`: `C g_r ≤ c/4` for `r ≥ R_* e^T`, with an absolute `T`, if `ε` is small (e.crit.ginv).
The number `θ`, the threshold `L₀` and `ε_*` are fixed before `ψ`; the profile enters only through `‖v_L‖_{ℓ¹} ≤ C_ψ L^{3/2}` in the upper bound. In the critical limit `|v|² → 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace PacketVariance

section Torus

variable {N : ℕ} [NeZero N] {ε lam r : ℝ} {g : ℝ≥0∞}

private theorem fieldCov_eq_twoPoint (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
  rw [SourceTangent.fieldCov_zero_eq_pairMoment hgb]
  have h1 := FiniteSet.torus_pairMoment_eq (N := N) (ε := ε) (g := g) (lam := lam) (R := .ofReal r) x y
  rwa [ObsLaws.cutLawTop_ofReal hr] at h1

/-- `‖per v‖_{ℓ¹} ≤ ‖v‖_{ℓ¹}`. -/
private theorem sum_abs_periodize_le {v : Field} (hv : Summable fun x => |v x|) : ∑ z, |periodize N v z| ≤ ∑' x, |v x| := by
  let s : TorusField N := fun z => SignType.sign (periodize N v z)
  have hs (z : TorusSite N) : |s z| ≤ 1 := by
    rcases lt_trichotomy (periodize N v z) 0 with h | h | h <;> simp [s, h]
  have h1 := LocalLimits.fieldPairing_periodize N hv s
  have h2 : ∑ z, |periodize N v z| = fieldPairing v fun x => s (torusProj N x) := by
    rw [← h1, fieldPairing, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => (self_mul_sign _).symm
  rw [h2, fieldPairing]
  refine (Real.le_norm_self _).trans (tsum_of_norm_bounded hv.hasSum fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs _)

/-- The Fourier transform of `v_L` on the torus is supported in `{|p| ≤ 1.1/L}` (paper, line 5935). -/
private theorem momentum_le (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) (k : TorusSite N) (hk : Phi44Eps.torusFourier (periodize N (packetWave ψ L)) k ≠ 0) :
    ‖cubeMomentum k‖ ≤ 1.1 / L := by
  have hL0 : 0 < L := by linarith
  rw [(packetWaveFourier ψ L hL).2.2 N k] at hk
  have h1 : ψ.toFun (L • cubeMomentum k) ≠ 0 := fun h => hk (by rw [show (2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k) = cubeMomentum k from rfl, h, mul_zero, Complex.ofReal_zero])
  have h2 : ‖L • cubeMomentum k‖ ≤ 1.1 := (ψ.support_subset h1).2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL0] at h2
  exact (le_div_iff₀' hL0).2 h2

/-- `∑ |x|² G(x) ≤ (2/c²) r² ∑ e^{c|x|/r} G(x)`. -/
private theorem second_moment_le {G : TorusField N} (hG : ∀ z, 0 ≤ G z) {c B : ℝ} (hc : 0 < c) (hr : 0 < r) (h : ∑ x, Real.exp (c * torusNorm x / r) * G x ≤ B) :
    ∑ x, torusNorm x ^ 2 * G x ≤ 2 / c ^ 2 * r ^ 2 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hG x)
  have hn : 0 ≤ torusNorm x := norm_nonneg _
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c * torusNorm x / r) (by positivity)
  have h2 : (c * torusNorm x / r) ^ 2 / 2 ≤ Real.exp (c * torusNorm x / r) := by
    have : 0 ≤ c * torusNorm x / r := by positivity
    linarith
  calc torusNorm x ^ 2 = 2 / c ^ 2 * r ^ 2 * ((c * torusNorm x / r) ^ 2 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end Torus

/-! ### The coupling -/

/-- `C₁ g_r ≤ η` if `ε` is small and `r ≥ R_* e^{D/η}`, from `g_r ≤ C₂ max(ε, 1/(1+log(r/R_*)))` (e.crit.ginv; paper, line 5956). -/
private theorem small_coupling {C₁ C₂ D η ε gr r Rs : ℝ} (hC₁ : 0 < C₁) (hD : D = C₁ * (|C₂| + 1)) (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / D) (hRs : 0 < Rs) (hr : Rs * Real.exp (D / η) ≤ r)
    (hg : gr ≤ C₂ * max ε (1 / (1 + Real.log (r / Rs)))) : C₁ * gr ≤ η := by
  have hD0 : 0 < D := by rw [hD]; positivity
  have h1 : D / η ≤ Real.log (r / Rs) := by
    rw [Real.le_log_iff_exp_le (div_pos ((by positivity : 0 < Rs * Real.exp (D / η)).trans_le hr) hRs), le_div_iff₀' hRs]
    exact hr
  have h2 : 1 / (1 + Real.log (r / Rs)) ≤ η / D := by
    have h3 : 0 < D / η := by positivity
    rw [← one_div_div D η]
    exact one_div_le_one_div_of_le h3 (by linarith)
  have h4 : 0 ≤ max ε (1 / (1 + Real.log (r / Rs))) := hε.le.trans (le_max_left _ _)
  calc C₁ * gr ≤ C₁ * ((|C₂| + 1) * (η / D)) := by
        refine mul_le_mul_of_nonneg_left (hg.trans ?_) hC₁.le
        exact mul_le_mul (by linarith [le_abs_self C₂]) (max_le hεη h2) h4 (by positivity)
    _ = D * (η / D) := by rw [hD]; ring
    _ = η := mul_div_cancel₀ _ hD0.ne'

/-! ### The two bounds on a torus, as inequalities between numbers -/

/-- The upper bound: `E` is the variance, `V` the part given the observation, `F` the quadratic form of `G_L`, `s = |v|²`, `ℓ = ‖v‖_{ℓ¹}`, `p = L^α`. -/
private theorem upper_arith {E V F C C₁ Cψ gr p q s ℓ m χ : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hg : gr ≤ C) (hℓ : 0 ≤ ℓ) (hℓm : ℓ ≤ Cψ * m)
    (hqm : q * m ^ 2 = p) (hF : F ≤ χ * s) (hχ : χ ≤ C * p) (h1 : |V - F| ≤ C₁ * gr * p * s) (h2 : E - V ≤ C₁ * q * ℓ ^ 2) : E ≤ (2 * C + 2 * (C₁ * C) + C₁ * Cψ ^ 2) * p := by
  have a1 : F ≤ C * p * 2 := hF.trans ((mul_le_mul_of_nonneg_right hχ hs).trans (mul_le_mul_of_nonneg_left hs2 (by positivity)))
  have a2 : C₁ * gr * p * s ≤ C₁ * C * p * 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hC₁.le) hp.le) hs).trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have a3 : C₁ * q * ℓ ^ 2 ≤ C₁ * Cψ ^ 2 * p := by
    calc C₁ * q * ℓ ^ 2 ≤ C₁ * q * (Cψ * m) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ hℓm 2) (by positivity)
      _ = C₁ * Cψ ^ 2 * (q * m ^ 2) := by ring
      _ = _ := by rw [hqm]
  have a4 := (abs_le.1 h1).2
  linarith

/-- The lower bound: `r = θL`, `p = r^α`, `m₂ = ∑ |x|² G_r(x)`. -/
private theorem lower_arith {E V F c C₁ M gr p s χ m₂ L θ : ℝ} (hc : 0 < c) (hp : 0 < p) (hs : 1 / 2 ≤ s) (hL : 0 < L) (hM : 0 < M) (hθM : θ ^ 2 * M ≤ c / 4) (hg : C₁ * gr ≤ c / 4)
    (hχ : c * p ≤ χ) (hm : m₂ ≤ M * (θ * L) ^ 2 * p) (hF : (χ - (1.1 / L) ^ 2 / 2 * m₂) * s ≤ F) (h1 : |V - F| ≤ C₁ * gr * p * s) (h2 : V ≤ E) : c / 4 * p ≤ E := by
  have hs0 : 0 ≤ s := by linarith
  have a1 : (1.1 / L) ^ 2 / 2 * m₂ ≤ c / 4 * p := by
    calc (1.1 / L) ^ 2 / 2 * m₂ ≤ (1.1 / L) ^ 2 / 2 * (M * (θ * L) ^ 2 * p) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 1.1 ^ 2 / 2 * (θ ^ 2 * M * p) := by field_simp
      _ ≤ 1 * (θ ^ 2 * M * p) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ c / 4 * p := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hθM hp.le
  have a2 : 3 / 4 * c * p * s ≤ F := (mul_le_mul_of_nonneg_right (by linarith) hs0).trans hF
  have a3 : C₁ * gr * p * s ≤ c / 4 * p * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hp.le) hs0
  have a4 := (abs_le.1 h1).1
  have a5 : c / 2 * p * (1 / 2) ≤ c / 2 * p * s := mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

end PacketVariance

open PacketVariance

/-- **Lemma 15.11, The wave packet**, the size of the variance (`Phi44Eps.WavePacketResponse.partVariance.Stmt`; paper, `l.vol.packet`, line 5937). -/
theorem wavePacketResponseVariance : Phi44Eps.WavePacketResponse.partVariance.Stmt := by
  obtain ⟨Cw, ⟨⟨⟨K, h1⟩, h2⟩, h3⟩, ⟨_, _, C₂, h4⟩, _, h5⟩ := (((goodToriExist.and varianceGivenObservation).and goodTorusBounds).and (couplingSize.and criticalMassFlowCritical)).exists
  obtain ⟨C₁, hC₁, h2⟩ := h2 K
  obtain ⟨c, C, hc, hC, h3⟩ := h3 K
  obtain ⟨S, -, ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩, ⟨⟨_, ε₄, hε₄, h4⟩, ε₅, hε₅, h5⟩, -, -, hS⟩ :=
    (((h1.and h2).and h3).and ((h4.and h5).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1))).exists
  have hS0 : 0 < S.Rstar := by linarith
  -- the absolute numbers `M`, `θ`, `D` and `L₀`
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 / c ^ 2 * C := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  obtain ⟨θ, hθ0, hθ1, hθM⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ^ 2 * M ≤ c / 4 := by
    refine ⟨min 1 (c / (4 * M)), by positivity, min_le_left _ _, ?_⟩
    have a1 : (min 1 (c / (4 * M))) ^ 2 ≤ c / (4 * M) := by
      rw [pow_two]
      exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) zero_le_one).trans_eq (one_mul _)
    refine (mul_le_mul_of_nonneg_right a1 hM.le).trans_eq ?_
    field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = C₁ * (|C₂| + 1) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hη : 0 < c / 4 := by positivity
  have hexp : 1 ≤ Real.exp (D / (c / 4)) := Real.one_le_exp (by positivity)
  have hL₀ : S.Rstar * Real.exp (D / (c / 4)) ≤ S.Rstar * Real.exp (D / (c / 4)) / θ := by
    rw [le_div_iff₀ hθ0]
    exact mul_le_of_le_one_right (by positivity) hθ1
  have hRe : S.Rstar ≤ S.Rstar * Real.exp (D / (c / 4)) := le_mul_of_one_le_right hS0.le hexp
  refine ⟨c / 4 * θ ^ 2, S.Rstar * Real.exp (D / (c / 4)) / θ, min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (min (1 / 5) (c / 4 / D))), by positivity, (hS.trans hRe).trans hL₀, by positivity,
    fun ψ => ?_⟩
  obtain ⟨Cψ, hCψ, hψ⟩ := packetWaveNorms ψ
  refine ⟨2 * C + 2 * (C₁ * C) + C₁ * Cψ ^ 2, by positivity, fun ε h0 hε g hg L hL => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6, l7⟩ := hε
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, l6.le⟩
  have hLR : S.Rstar ≤ L := (hRe.trans hL₀).trans hL
  have hL1 : 1 ≤ L := hS.trans hLR
  have hL0 : 0 < L := by linarith
  have hrE : S.Rstar * Real.exp (D / (c / 4)) ≤ θ * L := (div_le_iff₀' hθ0).1 hL
  have hrR : S.Rstar ≤ θ * L := hRe.trans hrE
  have hr0 : 0 < θ * L := by positivity
  have hrL : θ * L ≤ L := mul_le_of_le_one_left hL0.le hθ1
  intro v
  obtain ⟨hv, hvℓ, -, -⟩ := hψ L hL1
  have hα : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have hα0 : 0 ≤ alphaExp ε := by unfold alphaExp; positivity
  -- the coupling at `r = θL`
  obtain ⟨-, hferro, hweak, -, -⟩ := h5 ε h0.le l5 g hg
  have hcoup := (h4 ε h0.le l4 g _ hferro (θ * L) hrR (hweak.mono Set.Icc_subset_Ici_self)).2.2.2
  have hgr := small_coupling hC₁ hD hη h0 l7.le hS0 hrE hcoup
  -- the bounds on tori
  have hsq : Tendsto (fun q : ℝ × ℕ+ => sqNorm (periodize q.2 v)) (criticalLimit ε g) (𝓝 1) :=
    ((packetIsSmooth 1 one_pos).choose_spec.2 ψ L hL1).2.comp (tendsto_snd.mono_left curry_le_prod)
  have hev : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε g, c / 4 * (θ * L) ^ alphaExp ε ≤ ∫ φ, fieldPairing (periodize q.2 v) φ ^ 2 ∂torusLaw q.2 ε g q.1 0 0 ∧
      ∫ φ, fieldPairing (periodize q.2 v) φ ^ 2 ∂torusLaw q.2 ε g q.1 0 0 ≤ (2 * C + 2 * (C₁ * C) + C₁ * Cψ ^ 2) * L ^ alphaExp ε := by
    filter_upwards [h1 ε h0 l1 g hg L hLR, hsq.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1), hsq.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with q hgood hs1 hs2
    have hG0 {r : ℝ} (hr : 0 < r) (x : TorusSite q.2) := SourceTangent.twoPoint_nonneg (N := q.2) h0.le hε5.2 hgood.ferroParam hr x
    constructor
    · have hmem : θ * L ∈ Set.Icc S.Rstar L := ⟨hrR, hrL⟩
      obtain ⟨-, -, hrow, -, -, hχ, -⟩ := (h3 ε h0 l3 g hg q.1 q.2 L hgood).1 _ hmem
      obtain ⟨hnear, hle, -⟩ := (h2 ε h0 l2 g hg q.1 q.2 L hgood _ hmem).1 (periodize q.2 v)
      simp only [fieldCov_eq_twoPoint hgood.ferroParam hr0] at hnear
      refine lower_arith hc (Real.rpow_pos_of_pos hr0 _) hs1.le hL0 hM hθM hgr hχ ?_ (le_form (hG0 hr0) fun k hk => momentum_le ψ hL1 k hk) hnear hle
      refine (second_moment_le (hG0 hr0) hc hr0 hrow).trans_eq ?_
      rw [hMdef]
      ring
    · have hmem : L ∈ Set.Icc S.Rstar L := ⟨hLR, le_rfl⟩
      obtain ⟨-, hgC, hrow, -, -, -, -⟩ := (h3 ε h0 l3 g hg q.1 q.2 L hgood).1 _ hmem
      obtain ⟨hnear, -, hfar⟩ := (h2 ε h0 l2 g hg q.1 q.2 L hgood _ hmem).1 (periodize q.2 v)
      simp only [fieldCov_eq_twoPoint hgood.ferroParam hL0] at hnear
      refine upper_arith (m := L ^ (3 / 2 : ℝ)) hC hC₁ (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _) (Finset.sum_nonneg fun x _ => sq_nonneg _) hs2.le hgC
        (Finset.sum_nonneg fun x _ => abs_nonneg _) ((sum_abs_periodize_le hv).trans hvℓ) ?_ (form_le (hG0 hL0) _) ?_ hnear hfar
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
        congr 1
        push_cast
        ring
      · refine (Finset.sum_le_sum fun x _ => le_mul_of_one_le_left (hG0 hL0 x) (Real.one_le_exp ?_)).trans hrow
        exact div_nonneg (mul_nonneg hc.le (norm_nonneg _)) hL0.le
  have hlim := (wavePacketResponseLimit ε hε5 g hg ψ L hL1).1
  refine ⟨((criticalLimitOfMoments ε hε5 g hg).2.2.2 v v hv hv).1, le_trans ?_ (ge_of_tendsto hlim (hev.mono fun _ h => h.1)), le_of_tendsto hlim (hev.mono fun _ h => h.2)⟩
  have hθα : θ ^ 2 ≤ θ ^ alphaExp ε := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by exact_mod_cast hα)
  rw [Real.mul_rpow hθ0.le hL0.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθα (Real.rpow_nonneg hL0.le _)) hη.le

end Phi44Eps.Proofs
