module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseStep
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.MobilityExp.Z4Band
import Phi44.Proofs.S1314.MobilityExp.Final
import Phi44.Proofs.S1314.MobilityExp.Constants

/-!
# Theorem 13.11 (`t.mobility`, paper lines 4885–4925), second part: the expansion (e.alphazero)

`η_∞^{-1} − α_R(0) = (log(4/3)/(8π²) + o(1)) g_m` (lines 4907–4924).
* At the late bands `n ≥ 2k`, `ℓ_n ≤ r ≤ ℓ_{n+1}`: `‖W_r(0)‖/r = g_j√(I₀ + O(ζ)) + O(b^{-2κk}g_n)`, `j = n − k`
  (`z4_band`: Theorem 12.9 with `δ_i = Cg_i` from Theorem 12.10, read in `L²` through the law of the spins given `φ_j`,
  Lemma 13.10, Lemma 13.7), and `|g_j/g_n − 1| ≤ 2kCg` (Proposition 9.5); so `∂_rα_r = 2(I₀ ± η)g_n²/r`
  (`late_band_real`).
* At every band `∂_rα_r ≤ 2C²g_n²/r` (Lemma 13.7, e.cbound).
* Summing (`expansion_sum`) with `∑_{i≥m} g_i² = g_m/β_* + O(g_m²)` (Proposition 9.5) and `2I₀ log b/β_* = log(4/3)/(8π²)`.
Theorem 8.15 and the source statement (e.source) are not needed: Proposition 9.5 bounds the critical couplings, and
Lemma 13.10 provides the resolvent.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

open MobilityExpAux in
/-- **Theorem 13.11, second part** (paper lines 4892–4895, proof 4829–4846). -/
public theorem mobilityPartExpansion_of (h1 : Phi44.Mobility.partBound.Stmt)
    (h2 : Phi44.InfiniteVolume.partLimits.Stmt) (h3 : Phi44.InfiniteVolume.partBounds.Stmt)
    (h4 : Phi44.ResponseStep.Stmt) (h5 : Phi44.ResponseUpToWavelength.Stmt) (h6 : Phi44.CubicIntegral.Stmt)
    (h7 : Phi44.CriticalFlow.Stmt) (_h8 : Phi44.TunedMass.Stmt) (h9 : Phi44.ResponseFamily.ExistsUnique.Stmt)
    (_h10 : Phi44.SourceResolvent.Stmt) (h11 : Phi44.ChainConsistency.Stmt) (h12 : Phi44.ChainDomination.Stmt) :
    Phi44.Mobility.partExpansion.Stmt := by
  have e := MobilityAux.tunedEventually_and (z4_band h2 h4 h5 h6 h9 h11 h12)
    (MobilityAux.tunedEventually_and h1 (MobilityAux.tunedEventually_and h2
      (MobilityAux.tunedEventually_and h3 (MobilityAux.tunedEventually_and h7
        (MobilityAux.tunedEventually_and MobilityAux.tunedEventually_three_le_b tunedEventually_kap_pos)))))
  unfold Phi44.Mobility.partExpansion.Stmt
  refine MobilityAux.tunedEventually_mono ?_ e
  clear e
  rintro D ⟨⟨C₄, hC₄, C₅, hC₅, z4⟩, ⟨C₁, -, a1⟩, a2, ⟨C₂, hC₂, a3⟩, ⟨c₇, hc₇, C₇, hC₇, a7⟩, hb3, hκ⟩
  intro εt hεt
  -- the constants
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (by omega : 1 < D.b)
  have hb0 : (0 : ℝ) < D.b := by linarith
  obtain ⟨I, hIdef⟩ : ∃ I, I = Phi44.cubicIntegral := ⟨_, rfl⟩
  have hI : 0 < I := by
    rw [hIdef]; unfold Phi44.cubicIntegral
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    positivity
  have hs0 : 0 < Real.sqrt I := Real.sqrt_pos.2 hI
  have hK0 : 0 < Real.sqrt I + 2 / Real.sqrt I + 1 := by positivity
  have hlb0 : 0 < Real.log (D.b : ℝ) := Real.log_pos hb
  have hβ0 : 0 < Phi44.betaStar D.b := by unfold Phi44.betaStar; positivity
  obtain ⟨η, hη0, hηt⟩ : ∃ η > (0 : ℝ), 2 * Real.log (D.b : ℝ) * η / Phi44.betaStar D.b = εt / 2 :=
    ⟨εt * Phi44.betaStar D.b / (4 * Real.log (D.b : ℝ)), by positivity, by field_simp; ring⟩
  obtain ⟨ζ, hζ0, hζ1, hζI, hζs, hζη⟩ : ∃ ζ > (0 : ℝ), ζ ≤ 1 ∧ ζ ≤ I ∧
      (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ ≤ Real.sqrt I ∧
      2 * Real.sqrt I * ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) +
        ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) ^ 2 ≤ η := by
    set K := Real.sqrt I + 2 / Real.sqrt I + 1 with hK
    set s := Real.sqrt I with hs
    refine ⟨min (min 1 I) (min (s / K) (η / (2 * s * K + K ^ 2))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have : min (min 1 I) (min (s / K) (η / (2 * s * K + K ^ 2))) ≤ s / K :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ hK0] at this
      linarith
    · set ζ := min (min 1 I) (min (s / K) (η / (2 * s * K + K ^ 2)))
      have hζ1 : ζ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have hζ0 : 0 < ζ := by positivity
      have h1 : ζ ≤ η / (2 * s * K + K ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : (K * ζ) ^ 2 ≤ K ^ 2 * ζ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith
  obtain ⟨s₀, hs₀, z4'⟩ := z4 ζ hζ0
  clear z4
  obtain ⟨k, hk1, hks₀, hkD⟩ := exists_lag (C₄ := C₄) (C₅ := C₅) hb hκ hs₀ hζ0
  obtain ⟨δ, hδ, z4''⟩ := z4' k hk1 hks₀
  clear z4'
  obtain ⟨A, hA⟩ : ∃ A, A = Phi44.betaStar D.b + 2 * C₇ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨Kf, hKf⟩ : ∃ Kf, Kf = 2 * C₂ ^ 2 * Real.log (D.b : ℝ) * (2 * k + 1) * (C₇ / c₇) ^ 2 +
      2 * Real.log (D.b : ℝ) * η * C₇ +
      2 * I * Real.log (D.b : ℝ) * (C₇ + (2 * k + 1) * (C₇ / c₇) ^ 2) := ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := by rw [hKf]; positivity
  filter_upwards [z4'', a1, a2, a3, a7, ev_small C₇ δ hδ, ev_small C₇ 1 one_pos,
    ev_small (k * (A * C₇)) (1 / 2) (by norm_num), ev_small (2 * k * (A * C₇)) ζ hζ0,
    ev_small (Kf * C₇) (εt / 2) (by positivity), self_mem_nhdsWithin] with g hz hg1 hg2 hg3 hg7 hgδ hg1' hgka hgτ hgf hg0
  have hg0 : (0 : ℝ) < g := hg0
  intro T Ω _ P _ ξ φ hφ m R hR
  -- Proposition 9.5
  obtain ⟨-, -, hbd, hrec, -, hsumm, htsum, -⟩ := hg7.2 T
  obtain ⟨hgpos, hgle, hcomp, hstep⟩ := crit_facts (e := fun i => ((D.b : ℝ) ^ i) ^ (-c₇)) hg0 hc₇ hC₇
    hβ0.le hA hg1' (fun i => ⟨(hbd i).1, (hbd i).2.1⟩)
    (fun i => ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb.le) (by linarith)⟩)
    (fun i => (hrec i).1)
  -- Lemma 13.7 and Theorem 13.11, first part
  obtain ⟨hmono, hlim, -⟩ := hg1 T Ω P ξ φ hφ
  have h0 : (0 : Fin 4 → ℝ) ∈ Phi44.brillouinZone := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]
  have hB := hg3 T Ω P ξ φ hφ 0 h0
  have key := expansion_final (a := fun r => Phi44.alphaSymbol φ P r 0)
    (W := fun r => Phi44.responseSqNormZ4 φ P r 0) (L := Phi44.dynInverseMobility φ P)
    (b := (D.b : ℝ)) (β := Phi44.betaStar D.b) (gs := T.critG) (m := m) (k := k)
    hb (fun r => rfl) hmono hlim (fun r hr => ((hg2 T Ω P ξ φ hφ).2.1 0 r hr).2.2.2.2.2.2)
    (fun n r hr => (hB.2.1 n r hr).1)
    (fun n hn hδn r hr => by
      have := hz T Ω P ξ φ hφ n hn hδn r hr
      rw [← hIdef] at this
      exact this)
    hgpos hgle (hcomp m) hstep hsumm (htsum m) hg0 hC₇ hA0 hI hη0 hηt hζ0 hζ1 hζI hζs hζη hkD hKf hKf0
    hgδ hgka hgτ hgf hR
  have hcs : Real.log (4 / 3) / (8 * Real.pi ^ 2) = 2 * I * Real.log (D.b : ℝ) / Phi44.betaStar D.b := by
    rw [hIdef]; exact cstar_eq D.b (by exact_mod_cast hb)
  rw [hcs]
  exact key

end Phi44.Proofs
