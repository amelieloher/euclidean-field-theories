module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolNumbers
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolTests
public import KPZ.Proofs.SHF.Stationary.Proposition.Joint

/-!
# Step 4 of Proposition 4.1: the flow property, first limit

`paper-shf/sections/04-stationary.tex:164-170`. Under (e.hypH) for all times, for `s < t` the
joins `ν_s •_ς Z_{s+ς,t}` tend to `ν_t` vaguely in probability as `ς → 0+` (the first limit of
P4.1(iv)): for a test `g ≥ 0`, Lemma 4.5(iii) for the piece `(ς, s+ς, t)` jointly with `ν_t(g)`,
(e.close) uniformly in `k` (`close_uniform`) and the portmanteau theorem give
`P[|Γ_ς - ν_t(g)| > δ] ≤ ε` for `ς ≤ ς₀`; a signed test is the difference of its two parts.

* `CloseInProb`: the quantitative form of convergence in probability as `ς → 0+`;
* `CloseInProb.sub`, `CloseInProb.tendstoInMeasure`;
* `closeInProb_gam`: the case `g ≥ 0`;
* `flow_first`: the first limit of P4.1(iv).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

section Close

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X ς → L` in probability as `ς → 0+`, in the quantitative form. -/
@[expose] public def CloseInProb (P : Measure Ω) (X : ℝ → Ω → ℝ) (L : Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ ς₀ : ℝ, 0 < ς₀ ∧ ∀ ς : ℝ, 0 < ς → ς ≤ ς₀ →
    P {ω | δ < |X ς ω - L ω|} ≤ ENNReal.ofReal ε

/-- Differences. -/
public theorem CloseInProb.sub {X Y W : ℝ → Ω → ℝ} {L M N : Ω → ℝ} (hX : CloseInProb P X L)
    (hY : CloseInProb P Y M) {r : ℝ} (hr : 0 < r)
    (hW : ∀ ς, 0 < ς → ς ≤ r → W ς =ᵐ[P] X ς - Y ς) (hN : N =ᵐ[P] L - M) :
    CloseInProb P W N := by
  intro δ hδ ε hε
  obtain ⟨a, ha, hXa⟩ := hX (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε)
  obtain ⟨b, hb, hYb⟩ := hY (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε)
  refine ⟨min (min a b) r, lt_min (lt_min ha hb) hr, fun ς hς hςa => ?_⟩
  have hςa' := hςa.trans (min_le_left _ _)
  have h1 := hXa ς hς (hςa'.trans (min_le_left _ _))
  have h2 := hYb ς hς (hςa'.trans (min_le_right _ _))
  have hsub : {ω | δ < |W ς ω - N ω|} ≤ᵐ[P]
      ({ω | δ / 2 < |X ς ω - L ω|} ∪ {ω | δ / 2 < |Y ς ω - M ω|} : Set Ω) := by
    filter_upwards [hW ς hς (hςa.trans (min_le_right _ _)), hN] with ω h h'
    intro hω
    simp only [h, h', Pi.sub_apply] at hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    have e : X ς ω - Y ς ω - (L ω - M ω) = (X ς ω - L ω) - (Y ς ω - M ω) := by ring
    rw [e] at hω
    linarith [abs_sub (X ς ω - L ω) (Y ς ω - M ω)]
  calc P {ω | δ < |W ς ω - N ω|}
      ≤ P ({ω | δ / 2 < |X ς ω - L ω|} ∪ {ω | δ / 2 < |Y ς ω - M ω|}) := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The quantitative form gives convergence in measure. -/
public theorem CloseInProb.tendstoInMeasure {X : ℝ → Ω → ℝ} {L : Ω → ℝ}
    (hX : CloseInProb P X L) : TendstoInMeasure P X (𝓝[>] 0) L := by
  refine tendstoInMeasure_iff_dist.2 fun δ hδ => ?_
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, (ENNReal.ofReal_toReal hεt).le⟩
  obtain ⟨ς₀, hς₀, hc⟩ := hX (δ / 2) (half_pos hδ) ε' hε'0
  filter_upwards [Ioc_mem_nhdsGT hς₀] with r hr
  refine le_trans (measure_mono fun ω hω => ?_) ((hc r hr.1 hr.2).trans hε')
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  linarith

end Close

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Y : J → Ω → ℝ}

/-- **Step 4 for a test `g ≥ 0`**: `Γ_ς = (ν_s •_ς Z_{s+ς,t})(g) → ν_t(g)` in probability. -/
public theorem closeInProb_gam (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (hZ : IsRandomFlow Z) (hyp : Hyp S φ univ Yk P ν Z Y) {s t : ℝ≥0} (hst : s < t)
    (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    CloseInProb P (fun ς => gam ν Z s ς t g) (fun ω => measurePairing (ν t ω) g) := by
  intro δ hδ ε hε
  have hst' : (s : ℝ) < t := hst
  obtain ⟨ς₀, hς₀, hcl⟩ := close_uniform hP hS hφ (mem_univ s) hZ hyp hst' g hg hδ hε
  have hts : 0 < ((t : ℝ) - s) / 2 := half_pos (sub_pos.2 hst')
  refine ⟨min ς₀ (((t : ℝ) - s) / 2), lt_min hς₀ hts, fun ς hς hςle => ?_⟩
  have hlt : (s : ℝ) + ς < t := by
    have := hςle.trans (min_le_right _ _); linarith
  obtain ⟨-, h1⟩ := pieces_one hP hS hφ (mem_univ s) hZ hyp hς hlt g hg
  refine prob_lt_abs_sub_le h1 (Sum.inl (Sum.inl ())) (Sum.inr (Sum.inl ⟨(t, g), mem_univ _⟩))
    fun k => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, basicObsOn]
  have hA := hcl ς hς (hςle.trans (min_le_left _ _)) k
  refine le_trans (measure_mono fun ω hω => ?_) hA
  simp only [mem_ofPred_eq, gam] at hω ⊢
  rwa [abs_sub_comm] at hω

/-- **Step 4, the first limit of P4.1(iv)** (`04-stationary.tex:164-170`): under (e.hypH) for all
times, for `s < t`, `ν_s •_ς Z_{s+ς,t} → ν_t` vaguely in probability as `ς → 0+`. -/
public theorem flow_first (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (hZ : IsRandomFlow Z) (hlf : ∀ t ω, IsLocallyFiniteMeasure (ν t ω))
    (hyp : Hyp S φ univ Yk P ν Z Y) {s t : ℝ≥0} (hst : s < t) :
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z (s + ς) t ω)) (𝓝[>] 0)
      (ν t) := by
  intro g
  have hst' : (s : ℝ) < t := hst
  have h1 := closeInProb_gam hP hS hφ hZ hyp hst (posPart g) (posPart_nonneg g)
  have h2 := closeInProb_gam hP hS hφ hZ hyp hst (posPart (-g)) (posPart_nonneg (-g))
  refine CloseInProb.tendstoInMeasure
    (h1.sub h2 (half_pos (sub_pos.2 hst')) (fun ς hς hςle => ?_) ?_)
  · have hlt : (s : ℝ) + ς < t := by linarith
    have hf1 := (pieces_one hP hS hφ (mem_univ s) hZ hyp hς hlt (posPart g)
      (posPart_nonneg g)).1
    have hf2 := (pieces_one hP hS hφ (mem_univ s) hZ hyp hς hlt (posPart (-g))
      (posPart_nonneg (-g))).1
    filter_upwards [hf1, hf2] with ω h1 h2
    exact pairing_eq_gam_sub h1 h2
  · refine ae_of_all _ fun ω => ?_
    have := hlf t ω
    simp only [Pi.sub_apply]
    rw [pairing_pos_sub_neg (ν t ω) g, one_mul]

end KPZ.SHF.StationaryProof
