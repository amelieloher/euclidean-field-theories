module

public import KPZ.Proofs.SHF.Stationary.Pieces.Approx
public import KPZ.Proofs.SHF.Stationary.Truncation.Cutoff

/-!
# Lemma 4.5(iii): from compactly supported integrands to `Γ`

`paper-shf/sections/04-stationary.tex:124-128`. Let `μ_k`, `μ` be random measures on a proper
normed space and `h ≥ 0` continuous, with cut-offs `h_N` (`truncCc`). If `μ_k(h_N)` converges
jointly with a family for every `N`, the measures are almost surely locally finite, the tails
`μ_k(h 1_{|u| ≥ N})` are small in probability uniformly in `k`, and `μ_k(h)` is tight, then
`μ(h) < ∞` almost surely (`ae_lt_top_of_approx`: portmanteau on `{μ(h_N) > n}` and monotone
convergence) and `μ_k(h)` converges jointly with the family (`fddTendsto_of_trunc`, by
`fddTendsto_new_of_approx`). This is the argument of Lemma 4.4 for random measures that are only
almost surely locally finite.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

open TruncationCutoff

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A family converging in finite-dimensional law converges to an almost surely equal limit. -/
theorem fddTendsto_congr_ae {I : Type*} {X : ∀ k, I → Ωk k → ℝ} {Y Y' : I → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (hY : ∀ i, Y i =ᵐ[P] Y' i) : FddTendsto Pk X P Y' := by
  intro n j
  refine (h n j).congr (fun k => ae_of_all _ fun ω => rfl) ?_
  filter_upwards [ae_all_iff.2 fun i => hY (j i)] with ω hω
  funext i
  exact hω i

/-- **`Γ < ∞` almost surely.** -/
theorem ae_lt_top_of_approx {Γk : ∀ k, Ωk k → ℝ≥0∞} {Γe : Ω → ℝ≥0∞}
    {Ge : ℕ → Ω → ℝ≥0∞} {Wk : ℕ → ∀ k, Ωk k → ℝ} {W : ℕ → Ω → ℝ}
    (hW : ∀ m, TendstoInDistribution (Wk m) atTop (W m) Pk P)
    (hWe : ∀ m ω, W m ω = (Ge m ω).toReal)
    (hWk : ∀ m k ω, ENNReal.ofReal (Wk m k ω) ≤ Γk k ω)
    (hmono : ∀ ω, Monotone fun m => Ge m ω)
    (hlim : ∀ ω, Tendsto (fun m => Ge m ω) atTop (𝓝 (Γe ω)))
    (hfin : ∀ᵐ ω ∂P, ∀ m, Ge m ω < ⊤)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, ∀ k, Pk k {ω | (n : ℝ≥0∞) < Γk k ω} ≤ ε) :
    ∀ᵐ ω ∂P, Γe ω < ⊤ := by
  have key : ∀ ε : ℝ≥0∞, 0 < ε → P {ω | Γe ω = ⊤} ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := htight ε hε
    set B : ℕ → Set Ω := fun m => {ω | (n : ℝ≥0∞) < Ge m ω} with hB
    have hBm : Monotone B := fun m m' h ω hω => lt_of_lt_of_le hω (hmono ω h)
    have hsub : {ω | Γe ω = ⊤} ⊆ ⋃ m, B m := by
      intro ω hω
      have hω' : Γe ω = ⊤ := hω
      have hev : ∀ᶠ m in atTop, (n : ℝ≥0∞) < Ge m ω :=
        (hlim ω).eventually (lt_mem_nhds (by rw [hω']; exact ENNReal.natCast_lt_top n))
      obtain ⟨m, hm⟩ := hev.exists
      exact mem_iUnion.2 ⟨m, hm⟩
    have hBle : ∀ m, P (B m) ≤ ε := by
      intro m
      calc P (B m) ≤ P (W m ⁻¹' Ioi (n : ℝ)) := by
            refine measure_mono_ae ?_
            filter_upwards [hfin] with ω hω hmem
            have hmem' : (n : ℝ≥0∞) < Ge m ω := hmem
            change (n : ℝ) < W m ω
            rw [hWe, ← ENNReal.ofReal_lt_iff_lt_toReal (Nat.cast_nonneg n) (hω m).ne,
              ENNReal.ofReal_natCast]
            exact hmem'
        _ ≤ ⨆ k, Pk k (Wk m k ⁻¹' Ioi (n : ℝ)) :=
            KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_iSup (hW m) isOpen_Ioi
        _ ≤ ε := iSup_le fun k => le_trans (measure_mono fun ω hω => ?_) (hn k)
      have hω' : (n : ℝ) < Wk m k ω := hω
      change (n : ℝ≥0∞) < Γk k ω
      calc (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
        _ < ENNReal.ofReal (Wk m k ω) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
            (Nat.cast_nonneg n)).2 hω'
        _ ≤ Γk k ω := hWk m k ω
    calc P {ω | Γe ω = ⊤} ≤ P (⋃ m, B m) := measure_mono hsub
      _ = ⨆ m, P (B m) := hBm.measure_iUnion
      _ ≤ ε := iSup_le hBle
  have h0 : P {ω | Γe ω = ⊤} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    rw [zero_add]
    exact key ε (by exact_mod_cast hε)
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using h0

variable {V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]

/-- **From the cut-offs to `μ(h)`.** -/
theorem fddTendsto_of_trunc {J B : Type*} (Xa : ∀ k, J → Ωk k → ℝ) (Xb : ∀ k, B → Ωk k → ℝ)
    (Ya : J → Ω → ℝ) (Yb : B → Ω → ℝ) (μk : ∀ k, Ωk k → Measure V) (μ : Ω → Measure V)
    {h : V → ℝ} (hh : Continuous h) (h0 : ∀ u, 0 ≤ h u)
    (hcompact : ∀ N : ℕ, FddTendsto Pk
      (fun k => extend (fun ω => ∫ u, truncCc h hh N u ∂(μk k ω)) (Xa k) (Xb k)) P
      (extend (fun ω => ∫ u, truncCc h hh N u ∂(μ ω)) Ya Yb))
    (hlfk : ∀ k, ∀ᵐ ω ∂Pk k, IsLocallyFiniteMeasure (μk k ω))
    (hlf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (μ ω))
    (htail : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → ∀ k,
      Pk k {ω | ENNReal.ofReal δ < ∫⁻ u in {u : V | N ≤ ‖u‖}, ENNReal.ofReal (h u) ∂(μk k ω)} ≤
        ENNReal.ofReal ε)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, ∀ k,
      Pk k {ω | (n : ℝ≥0∞) < ∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)} ≤ ε)
    (hmeas : ∀ k, AEMeasurable (fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)).toReal)
      (Pk k)) :
    (∀ᵐ ω ∂P, ∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω) < ⊤) ∧
    FddTendsto Pk
      (fun k => extend (fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)).toReal) (Xa k) (Xb k))
      P (extend (fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω)).toReal) Ya Yb) := by
  have hfin : ∀ᵐ ω ∂P, ∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω) < ⊤ := by
    refine ae_lt_top_of_approx (Γk := fun k ω => ∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω))
      (Ge := fun m ω => ∫⁻ u, ENNReal.ofReal (truncCc h hh m u) ∂(μ ω))
      (Wk := fun m k ω => ∫ u, truncCc h hh m u ∂(μk k ω))
      (W := fun m ω => ∫ u, truncCc h hh m u ∂(μ ω))
      (fun m => tendstoInDistribution_of_fdd (hcompact m) (Sum.inl (Sum.inl ())))
      (fun m ω => integral_truncCc hh h0 (μ ω) m) (fun m k ω => ?_)
      (fun ω m m' hmm' => lintegral_truncCc_mono hh h0 (μ ω) (Nat.cast_le.2 hmm'))
      (fun ω => tendsto_lintegral_truncCc hh h0 (μ ω)) ?_ htight
    · rw [integral_truncCc hh h0]
      exact ENNReal.ofReal_toReal_le.trans (lintegral_truncCc_le hh h0 _ _)
    · filter_upwards [hlf] with ω hω m
      exact lintegral_truncCc_lt_top hh (μ ω) m
  refine ⟨hfin, fddTendsto_new_of_approx _ _ Xa Xb Ya Yb
    (fun m k ω => ∫ u, truncCc h hh m u ∂(μk k ω)) (fun m ω => ∫ u, truncCc h hh m u ∂(μ ω))
    hcompact ?_ ?_ hmeas⟩
  · filter_upwards [hfin] with ω hω
    simp_rw [integral_truncCc hh h0]
    exact (ENNReal.tendsto_toReal hω.ne).comp (tendsto_lintegral_truncCc hh h0 (μ ω))
  · intro δ hδ ε hε
    obtain ⟨N₀, hN₀⟩ := htail (δ / 2) (half_pos hδ) ε hε
    filter_upwards [eventually_ge_atTop ⌈N₀⌉₊] with m hm
    refine Eventually.of_forall fun k => le_trans (measure_mono_ae ?_)
      (hN₀ m ((Nat.le_ceil N₀).trans (Nat.cast_le.2 hm)) k)
    filter_upwards [hlfk k] with ω hω hmem
    have hmem' : δ ≤ |∫ u, truncCc h hh m u ∂(μk k ω) -
        (∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)).toReal| := hmem
    rw [integral_truncCc hh h0] at hmem'
    have h3 := lt_tail_of_le_abs_sub hh h0 (μk k ω) hδ hmem'
    exact h3

end KPZ.SHF.PiecesProof
