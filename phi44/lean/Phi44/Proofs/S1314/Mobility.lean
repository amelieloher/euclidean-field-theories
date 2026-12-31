module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Mobility.TunedExtract
import Phi44.Proofs.S1314.Mobility.Limit

/-!
# Theorem 13.11 (`t.mobility`, paper lines 4885–4925), first part

The bound `|η_∞^{-1} − α_R(p)| ≤ C g_m` (lines 4901–4905): `α_R(0)` increases (Lemma 13.7, `partBounds`), its derivative is
`2R^{-3}‖W_R(0)‖² ≤ 2C² g_n²/R` on the band `n` (the definition of `‖W_R‖²`, `partBounds`, differentiability from `partLimits`),
`∑_{n≥m} g_n² ≤ C g_m` (Theorem 8.15, passed to the limit `M → ∞`), and Lemma 13.9 moves `p` to `0`.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

/-- **Theorem 13.11, first part** (paper lines 4885–4896, proof 4823–4827). -/
public theorem mobilityPartBound_of (h1 : Phi44.InfiniteVolume.partLimits.Stmt)
    (h2 : Phi44.InfiniteVolume.partBounds.Stmt) (h3 : Phi44.SmallMomenta.Stmt) (h4 : Phi44.TunedMass.Stmt) :
    Phi44.Mobility.partBound.Stmt := by
  have e := MobilityAux.tunedEventually_and h1 (MobilityAux.tunedEventually_and h2
    (MobilityAux.tunedEventually_and h3 (MobilityAux.tunedMass_extract h4)))
  unfold Phi44.Mobility.partBound.Stmt
  refine MobilityAux.tunedEventually_mono ?_ e
  rintro D ⟨a1, ⟨C₂, hC₂, a2⟩, ⟨C₃, hC₃, a3⟩, ⟨⟨c, hc, C₄, hC₄, a4⟩, hb3⟩⟩
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (by omega : 1 < D.b)
  have hb1 : 0 < (D.b : ℝ) - 1 := by linarith
  refine ⟨2 * C₂ ^ 2 * ((D.b : ℝ) - 1) * C₄ + 2 * C₃, by positivity, ?_⟩
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 / C₄ := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [a1, a2, a3, a4, hsmall, self_mem_nhdsWithin] with g hg1 hg2 hg3 hg4 hg5 hg0
  have hg0 : (0 : ℝ) < g := hg0
  intro T Ω _ P _ ξ φ hφ
  -- the couplings of the critical flow
  have hcr : ∀ m : ℕ, c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ C₄ / (g⁻¹ + m) := by
    intro m
    refine ⟨ge_of_tendsto (T.tendsto_coup m) ?_, le_of_tendsto (T.tendsto_coup m) ?_⟩ <;>
      filter_upwards [eventually_ge_atTop (max 1 m)] with M hM <;>
      have := hg4 T M (le_trans (le_max_left _ _) hM) m (le_trans (le_max_right _ _) hM)
    · exact this.1
    · exact this.2.1
  have hsum : ∀ m N : ℕ, ∑ j ∈ Finset.Icc m N, T.critG j ^ 2 ≤ C₄ * T.critG m := by
    intro m N
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun j _ => (T.tendsto_coup j).pow 2)
      ((T.tendsto_coup m).const_mul C₄) ?_
    filter_upwards [eventually_ge_atTop (max (max 1 m) N)] with M hM
    have hM1 : 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hmM : m ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hNM : N ≤ M := le_trans (le_max_right _ _) hM
    refine le_trans ?_ (hg4 T M hM1 m hmM).2.2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hNM) fun _ _ _ => sq_nonneg _
  have hg_pos : ∀ m : ℕ, 0 < T.critG m := fun m => by
    refine lt_of_lt_of_le ?_ (hcr m).1
    have : 0 < g⁻¹ + m := by positivity
    positivity
  have hg_le : ∀ m : ℕ, T.critG m ≤ 1 := fun m => by
    refine (hcr m).2.trans ?_
    have h0 : 0 < g⁻¹ + m := by positivity
    rw [div_le_one h0]
    have : C₄ * g < 1 := by
      have := mul_lt_mul_of_pos_left hg5 hC₄
      rwa [mul_one_div_cancel hC₄.ne'] at this
    have h5 : g⁻¹ * (C₄ * g) = C₄ := by field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m, inv_pos.2 hg0]
  -- Lemma 13.7
  obtain ⟨-, hL2, -⟩ := hg1 T Ω P ξ φ hφ
  have h0 : (0 : Fin 4 → ℝ) ∈ Phi44.brillouinZone := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]
  have hB := hg2 T Ω P ξ φ hφ 0 h0
  have hmono : ∀ R' R : ℝ, 0 < R' → R' ≤ R → Phi44.alphaSymbol φ P R' 0 ≤ Phi44.alphaSymbol φ P R 0 :=
    fun R' R hR' hle => (hB.1 R R' hR' hle).2.2.1
  have hd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun r => Phi44.alphaSymbol φ P r 0) r :=
    fun r hr => (hL2 0 r hr).2.2.2.2.2.2
  have hder : ∀ n : ℕ, ∀ r : ℝ, (D.b : ℝ) ^ n ≤ r → r ≤ (D.b : ℝ) ^ (n + 1) →
      deriv (fun r => Phi44.alphaSymbol φ P r 0) r ≤ 2 * C₂ ^ 2 * T.critG n ^ 2 / r := by
    intro n r hr hr'
    have hr0 : 0 < r := lt_of_lt_of_le (pow_pos (by linarith) n) hr
    have hW := (hB.2.1 n r ⟨hr, hr'⟩).1
    have hdef : Phi44.responseSqNormZ4 φ P r 0 = r ^ 3 / 2 * deriv (fun r => Phi44.alphaSymbol φ P r 0) r := rfl
    have : deriv (fun r => Phi44.alphaSymbol φ P r 0) r = 2 / r ^ 3 * Phi44.responseSqNormZ4 φ P r 0 := by
      rw [hdef]; field_simp
    rw [this]
    calc 2 / r ^ 3 * Phi44.responseSqNormZ4 φ P r 0 ≤ 2 / r ^ 3 * (C₂ * T.critG n * r) ^ 2 :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 * C₂ ^ 2 * T.critG n ^ 2 / r := by field_simp
  obtain ⟨hlim, hbd⟩ := MobilityAux.monotone_tail_limit hb (by positivity) hmono hd hder hsum
  refine ⟨fun R hR R' hR' hle => hmono R R' hR hle, hlim, ?_⟩
  intro m R hR p hp
  have hbR : 0 ≤ Phi44.dynInverseMobility φ P - Phi44.alphaSymbol φ P R 0 ∧
      Phi44.dynInverseMobility φ P - Phi44.alphaSymbol φ P R 0 ≤ 2 * C₂ ^ 2 * ((D.b : ℝ) - 1) * C₄ * T.critG m :=
    hbd m R hR.1 hR.2
  have hsm := hg3 T Ω P ξ φ hφ m R hR p hp
  have hgm := hg_pos m
  have hlog : T.critG m * (1 + |Real.log (T.critG m)|) ≤ 2 := by
    have := Real.abs_log_mul_self_lt _ hgm (hg_le m)
    rw [abs_mul, abs_of_pos hgm] at this
    nlinarith [hg_le m]
  have habs : |Phi44.alphaSymbol φ P R p - Phi44.alphaSymbol φ P R 0| ≤ 2 * C₃ * T.critG m := by
    refine hsm.trans ?_
    calc C₃ * T.critG m ^ 2 * (1 + |Real.log (T.critG m)|)
        = C₃ * T.critG m * (T.critG m * (1 + |Real.log (T.critG m)|)) := by ring
      _ ≤ C₃ * T.critG m * 2 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * C₃ * T.critG m := by ring
  have hη : Phi44.dynInverseMobility φ P - Phi44.alphaSymbol φ P R p =
      (Phi44.dynInverseMobility φ P - Phi44.alphaSymbol φ P R 0) +
        (Phi44.alphaSymbol φ P R 0 - Phi44.alphaSymbol φ P R p) := by ring
  rw [hη]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hbR.1, abs_sub_comm]
  nlinarith [hbR.2, habs]

end Phi44.Proofs
