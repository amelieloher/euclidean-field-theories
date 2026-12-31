module

public import SigmaModel.Statements.Point.Wave

/-! l.range.wave, L7423–L7438. Assembly of the exterior wave estimate. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

private theorem rangeExistsNeighbours {t w : ℕ} (I : Finset (Site t w)) :
    ∃ N : Finset (Site t w), (N : Set (Site t w)) = Bg.exteriorNeighbours I := by
  classical
  refine ⟨((I.biUnion fun x => Finset.univ.biUnion fun i : Fin 2 =>
    {x + step t w i, x - step t w i}).filter (· ∉ I)), ?_⟩
  ext y
  simp only [Finset.coe_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, Bg.exteriorNeighbours]
  constructor
  · rintro ⟨⟨x, hx, i, h | h⟩, hy⟩
    · exact ⟨hy, x, hx, i, Or.inl h⟩
    · exact ⟨hy, x, hx, i, Or.inr (by rw [h]; abel)⟩
  · rintro ⟨hy, x, hx, i, h | h⟩
    · exact ⟨⟨x, hx, i, Or.inl h⟩, hy⟩
    · exact ⟨⟨x, hx, i, Or.inr (by rw [h]; abel)⟩, hy⟩

/-- l.range.wave, L7429–L7438. Sum the closed exterior derivatives of the wave pair. -/
theorem rangeWaveDomain_of (hloc : RangeWaveLocal.Stmt) (hmove : RangeWaveMoved.Stmt)
    (hgraph : RangeDifferenceGraph.Stmt) : RangeWaveDomain.Stmt := by
  classical
  intro n t w hn ht hw β hβ μ _ hμ I W hW f hf u K hK hlayer
  obtain ⟨N, hN⟩ := rangeExistsNeighbours I
  have hdis : Disjoint I N := by
    rw [Finset.disjoint_left]
    intro x hx hxN
    have : x ∈ Bg.exteriorNeighbours I := by rw [← hN]; exact hxN
    exact this.1 hx
  obtain ⟨hz, a, ha, hza⟩ := hloc n t w hn ht hw β hβ μ hμ I N hN W hW f hf u
  obtain ⟨κ, hκ, hsum⟩ := hmove n t w hn ht hw β hβ μ hμ I N hN W hW f hf u a ha
  have hint : ∫⁻ s in Set.uIoc 0 u, rangeWeightedNorm (rangeInner I)
      (W (s / √β) (WithLp.toLp 2 (f, 0))).snd ^ 2 ≤ ENNReal.ofReal (K ^ 2 * |u|) := by
    calc _ ≤ ∫⁻ _ in Set.uIoc 0 u, ENNReal.ofReal K ^ 2 := by
          refine setLIntegral_mono' measurableSet_uIoc fun s hs => ?_
          gcongr
          exact hlayer s hs
      _ = ENNReal.ofReal (K ^ 2 * |u|) := by
          rw [setLIntegral_const, Set.uIoc, Real.volume_Ioc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hK, max_sub_min_eq_abs, sub_zero]
  have hbound : ∑ y ∈ N, ∑ τ, κ y τ ≤ ENNReal.ofReal (16 * β * |u| * (K ^ 2 * |u|)) := by
    refine hsum.trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 * β * |u|)]
    gcongr
  let zz : Option (I × Fin n) → FunL2 μ := fun j => j.elim
    (W (u / √β) (WithLp.toLp 2 (f, 0))).fst fun p => a p.1 p.2
  obtain ⟨d, hd, hde⟩ := hgraph n t w hn ht hw β hβ μ hμ I N hdis (Option (I × Fin n)) zz
    (by rintro (_ | ⟨x, i⟩); exacts [hz, hza x i]) κ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound) (by
      intro y hy τ ε hε
      filter_upwards [hκ y hy τ ε hε] with θ hθ
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      exact hθ)
  refine ⟨‖d none‖ ^ 2 + ∑ x, ∑ i, ‖d (some (x, i))‖ ^ 2,
    ⟨d none, hd none, a, fun x i => d (some (x, i)), ha, fun x i => hd (some (x, i)), rfl⟩, ?_⟩
  have he : ‖d none‖ ^ 2 + ∑ x, ∑ i, ‖d (some (x, i))‖ ^ 2 ≤ (4 * |u| * K) ^ 2 * β := by
    have h := hde.trans hbound
    rw [Fintype.sum_option, Fintype.sum_prod_type,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h.trans (le_of_eq (by ring))
  rw [div_le_iff₀ (Real.sqrt_pos.2 hβ)]
  refine (Real.sqrt_le_sqrt he).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- l.range.wave, L7423–L7438. Apply the layer bound throughout the time interval. -/
theorem rangeWaveExterior_of (hdom : RangeWaveDomain.Stmt) (hlayer : RangeWaveLayer.Stmt) :
    RangeWaveExterior.Stmt := by
  intro n t w hn ht hw β hβ μ _ hμ A I b hb hA W hW f hf u hu
  have hfI : RangeSupported I f := by
    obtain ⟨F, hF, hfF⟩ := hf
    exact ⟨fun q => F fun x => q ⟨x, hA.1 x.2⟩,
      hF.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _), hfF⟩
  obtain ⟨e, he, hle⟩ := hdom n t w hn ht hw β hβ μ hμ I W hW f hfI u
    ((Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖) (by positivity) (by
      intro s hs
      refine hlayer n t w hn ht hw β hβ μ hμ A I b hb hA W hW f hf s (le_trans ?_ hu)
      rcases le_total 0 u with h | h
      · rw [Set.uIoc_of_le h] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg h]; exact hs.2
      · rw [Set.uIoc_of_ge h] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1])
  exact ⟨e, he, hle.trans (le_of_eq (by ring))⟩

end SigmaModel
