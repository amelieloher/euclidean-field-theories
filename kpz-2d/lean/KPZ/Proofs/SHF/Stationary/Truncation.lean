module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.SHF.Stationary.Truncation.Cutoff
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Lemma 4.4 of the SHF paper (Truncation)

Proof of `KPZ.SHF.Truncation.Stmt` (`paper-shf/sections/04-stationary.tex:86-96`, `l.trunc`),
following the printed proof (04:94-96). With the cut-offs `h_N = h · min(1, (N + 1 - |x|)⁺)` of
`KPZ.SHF.TruncationCutoff`:

* `ζ(h) < ∞` almost surely: for `N, N'` the portmanteau theorem (open sets) applied to the
  convergence in law of `(ζ_k(h_N), ζ_k(h_{N'}))` gives
  `P[ζ(h_N) - ζ(h_{N'}) > λ] ≤ sup_k P[ζ_k(h_N) - ζ_k(h_{N'}) > λ] ≤ sup_k P[ζ_k(h 1_{|x| ≥ N'}) > λ]`;
  by monotone convergence `{ζ(h) = ∞}` lies in the increasing union over `N` of the left events,
  so `P[ζ(h) = ∞]` is at most the supremum on the right, which tends to zero as `N' → ∞`;
* the convergence in law: Billingsley's Theorem 3.2 (`KPZ.SHF.tendstoInDistribution_of_approx`)
  with the approximations `(ζ_k(h_N), ζ_k, Y_k) → (ζ(h_N), ζ, Y)` (the hypothesis for the tests
  `h_N, g_1, …, g_n`), `ζ(h_N) → ζ(h)` almost surely, and
  `P[|ζ_k(h_N) - ζ_k(h)| ≥ δ] ≤ P[ζ_k(h 1_{|x| ≥ N}) > δ/2]`. The Polish space carries a
  compatible metric for the Lipschitz tests of Billingsley's argument.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

open TruncationCutoff

/-- **Lemma 4.4 (Truncation)** (`paper-shf/sections/04-stationary.tex:86-96`, `l.trunc`). -/
public theorem truncation : Truncation.Stmt := by
  intro d E _ _ _ _ Ωk _ Pk _ Ω _ P _ ζk ζ Yk Y hζkm hζm hYkm hYm hζkloc hζloc hconv h hh h0 htail
  -- the cut-offs `h_N` and the masses `ζ(f)`
  let t : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ) := fun N => truncCc h hh (N : ℝ)
  have hmeas : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {ζ₀ : Ω₀ → Measure (EuclideanSpace ℝ (Fin d))},
      Measurable ζ₀ → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f →
      Measurable fun ω => ∫⁻ x, ENNReal.ofReal (f x) ∂(ζ₀ ω) := fun hζ₀ f hf =>
    (Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp hζ₀
  -- the portmanteau step
  have key : ∀ (N N' : ℕ) (lam : ℝ), 0 < lam →
      P {ω | lam < (∫⁻ x, ENNReal.ofReal (t N x) ∂(ζ ω)).toReal -
        (∫⁻ x, ENNReal.ofReal (t N' x) ∂(ζ ω)).toReal} ≤
      ⨆ k, Pk k {ω | ENNReal.ofReal lam <
        ∫⁻ x in {x | ((N' : ℕ) : ℝ) ≤ ‖x‖}, ENNReal.ofReal (h x) ∂(ζk k ω)} := by
    intro N N' lam hlam
    have hc := (hconv 2 ![t N, t N']).continuous_comp
      (g := fun p : (Fin 2 → ℝ) × E => p.1 0 - p.1 1) (by fun_prop)
    have hp := TendstoInDistribution.measure_preimage_open_le_iSup hc
      (isOpen_Ioi (a := lam))
    calc P {ω | lam < (∫⁻ x, ENNReal.ofReal (t N x) ∂(ζ ω)).toReal -
          (∫⁻ x, ENNReal.ofReal (t N' x) ∂(ζ ω)).toReal}
        = P (((fun p : (Fin 2 → ℝ) × E => p.1 0 - p.1 1) ∘
            fun ω => ((fun i => ∫ x, ![t N, t N'] i x ∂(ζ ω)), Y ω)) ⁻¹' Set.Ioi lam) := by
          congr 1
          ext ω
          simp [t, integral_truncCc hh h0]
      _ ≤ _ := hp
      _ ≤ _ := iSup_mono fun k => measure_mono fun ω hω => by
          refine lt_tail_of_lt_sub hh h0 (ζk k ω) (M := (N : ℝ)) hlam.le ?_
          simpa [t, integral_truncCc hh h0] using hω
  -- `ζ(h) < ∞` almost surely
  have hfin : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (h x) ∂(ζ ω) < ⊤ := by
    rw [ae_iff]
    simp only [not_lt, top_le_iff]
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (htail 1 one_pos) fun N' => ?_)
    set B : ℕ → Set Ω := fun N => {ω | 1 < (∫⁻ x, ENNReal.ofReal (t N x) ∂(ζ ω)).toReal -
      (∫⁻ x, ENNReal.ofReal (t N' x) ∂(ζ ω)).toReal}
    have hB : Monotone B := by
      intro N M hNM ω hω
      have := ENNReal.toReal_mono (lintegral_truncCc_lt_top hh (ζ ω) M).ne
        (lintegral_truncCc_mono hh h0 (ζ ω) (Nat.cast_le.2 hNM))
      simp only [B, Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hsub : {ω | ∫⁻ x, ENNReal.ofReal (h x) ∂(ζ ω) = ⊤} ⊆ ⋃ N, B N := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hlim := tendsto_lintegral_truncCc hh h0 (ζ ω)
      rw [hω] at hlim
      set c := (∫⁻ x, ENNReal.ofReal (t N' x) ∂(ζ ω)).toReal
      obtain ⟨N, hN⟩ := (hlim.eventually_const_lt
        (ENNReal.ofReal_lt_top (r := 1 + c))).exists
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
        (lintegral_truncCc_lt_top hh (ζ ω) (N : ℝ)).ne).1 hN
      exact Set.mem_iUnion.2 ⟨N, by simp only [B, Set.mem_ofPred_eq]; linarith⟩
    calc P {ω | ∫⁻ x, ENNReal.ofReal (h x) ∂(ζ ω) = ⊤} ≤ P (⋃ N, B N) := measure_mono hsub
      _ = ⨆ N, P (B N) := hB.measure_iUnion
      _ ≤ _ := iSup_le fun N => key N N' 1 one_pos
  refine ⟨hfin, fun n g => ?_⟩
  -- the convergence in law, by Billingsley's Theorem 3.2 for a compatible metric on `E`
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hpair := hconv n g
  refine tendstoInDistribution_of_approx (l := atTop) (lm := atTop) (Ω' := fun _ => Ω)
    (μ' := fun _ => P)
    (fun N k ω => ((∫⁻ x, ENNReal.ofReal (t N x) ∂(ζk k ω)).toReal,
      (fun i => ∫ x, g i x ∂(ζk k ω)), Yk k ω))
    (fun N ω => ((∫⁻ x, ENNReal.ofReal (t N x) ∂(ζ ω)).toReal,
      (fun i => ∫ x, g i x ∂(ζ ω)), Y ω)) _ _ (fun N => ?_) ?_ ?_ ?_
  · -- the approximations converge for each `N`
    have hc := (hconv (n + 1) (Fin.cons (t N) g)).continuous_comp
      (g := fun p : (Fin (n + 1) → ℝ) × E => (p.1 0, (fun i : Fin n => p.1 i.succ), p.2)) (by fun_prop)
    refine hc.congr (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simp [t, integral_truncCc hh h0]
    · simp [t, integral_truncCc hh h0]
  · -- the approximations of the limit converge almost surely
    refine tendstoInDistribution_of_ae_tendsto
      (fun N => (hmeas hζm _ (t N).continuous).ennreal_toReal.aemeasurable.prodMk
        hpair.aemeasurable_limit)
      ((hmeas hζm _ hh).ennreal_toReal.aemeasurable.prodMk hpair.aemeasurable_limit)
      (hfin.mono fun ω hω => ?_)
    exact ((ENNReal.tendsto_toReal hω.ne).comp (tendsto_lintegral_truncCc hh h0 (ζ ω))).prodMk_nhds
      tendsto_const_nhds
  · -- uniform approximation in probability
    intro δ hδ ε hε
    have hev := (htail (δ / 2) (by positivity)).eventually_lt_const (ENNReal.ofReal_pos.2 hε)
    filter_upwards [hev] with N hN
    refine Eventually.of_forall fun k => ?_
    refine (measure_mono fun ω hω => ?_).trans ((le_iSup (fun k => Pk k {ω | ENNReal.ofReal (δ / 2) <
      ∫⁻ x in {x | ((N : ℕ) : ℝ) ≤ ‖x‖}, ENNReal.ofReal (h x) ∂(ζk k ω)}) k).trans hN.le)
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq] at hω
    rw [max_eq_left (abs_nonneg _)] at hω
    exact lt_tail_of_le_abs_sub hh h0 (ζk k ω) hδ hω
  · exact fun k => (hmeas (hζkm k) _ hh).ennreal_toReal.aemeasurable.prodMk
      (hpair.forall_aemeasurable k)

end KPZ.SHF
