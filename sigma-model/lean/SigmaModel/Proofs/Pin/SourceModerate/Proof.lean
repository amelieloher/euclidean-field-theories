module

public import SigmaModel.Proofs.Pin.SourceModerate.Projection
public import SigmaModel.Statements.Pin.Auxiliary

/-! PinSourceModerate, L4409–L4411. All orders of physical derivatives are taken
on the uncut lift before composing with its extended chart readout. -/

public section

namespace SigmaModel

open Bg LiftFlatScore LiftUncutSmoothProof PinSourceModerateProof
open scoped Matrix

noncomputable section

private theorem labelCount_bound (n L : ℕ) [NeZero L] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (D : LiftStepData n L), ChartReady D →
      labelCount D ≤ A * D.strength ^ 80 := by
  let P := (Fintype.card (RotPlane n) : ℝ)
  let A := 1 + 4 * L^2 * P + 4 * P
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith [show 0 ≤ 4 * L^2 * P by positivity, show 0 ≤ 4 * P by positivity]
  refine ⟨A, hA, ?_⟩
  intro D h
  obtain ⟨hc₁, hc₂⟩ := LiftFlat.auxiliary_card (L := L) h.hs
  have hb := h.hb
  have hlog : Real.log D.strength ^ 80 ≤ D.strength ^ 80 :=
    pow_le_pow_left₀ (by linarith [h.hs]) (Real.log_le_self h.positive.le) _
  unfold labelCount
  rw [show Fintype.card (LiftLabel (Fine D) n) =
      Fintype.card (Fine D) * Fintype.card (RotPlane n) from Fintype.card_prod _ _,
    show Fintype.card (LiftLabel (Coarse D) n) =
      Fintype.card (Coarse D) * Fintype.card (RotPlane n) from Fintype.card_prod _ _,
    Nat.cast_mul, Nat.cast_mul]
  change 1 + (Fintype.card (Fine D) : ℝ)*P + (Fintype.card (Coarse D) : ℝ)*P ≤ _
  calc
    _ ≤ D.strength^80 + (4*L^2*D.strength^80)*P + (4*D.strength^80)*P := by
      apply add_le_add
      · apply add_le_add (one_le_pow₀ hb)
        exact mul_le_mul_of_nonneg_right (hc₁.trans (by gcongr)) hP
      · exact mul_le_mul_of_nonneg_right (hc₂.trans (by gcongr)) hP
    _ = _ := by dsimp [A]; ring

private theorem chart_source_smooth {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (hr : ChartReady D) (G : AmbientKernel (Fine D) (Coarse D) n)
    (V : Config (Coarse D) n) (S : PinSource (Coarse D) n)
    (htrace : ∀ y i, ambientSource G V S (ambientConfig (Sum.elim (D.chart.read V y) V)) i =
      pinSource D.uncut (D.chart.read V y) V S i)
    (hs : ∀ z i j, ContDiffAt ℝ (⊤ : ENat) (G i j)
      (ambientConfig (Sum.elim (D.chart.read V z) V))) (a : D.InputCoord) :
    ContDiff ℝ (⊤ : ENat) (fun z => D.pinChartSource V S z a) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  rw [contDiffAt_infty]
  intro r
  obtain ⟨C, _, hj⟩ := chart_source_jet n r
  let p := ambientConfig (Sum.elim (D.chart.read V z) V)
  let t (i : LiftLabel (Fine D) n) (j : LiftLabel (Coarse D) n) (k : ℕ) :=
    ‖iteratedFDeriv ℝ k (G i j) p‖
  let B := 1 + ∑ i, ∑ j, ∑ k ∈ Finset.range (r+2), t i j k
  have hB : 1 ≤ B := le_add_of_nonneg_right (by dsimp [t]; positivity)
  have hG i j : LiftFlatScore.JetAt (r+1) (G i j) p B := by
    refine ⟨(hs z i j).of_le (by simp), fun k hk => ?_⟩
    calc
      _ ≤ ∑ l ∈ Finset.range (r+2), t i j l :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ l, ∑ k ∈ Finset.range (r+2), t i l k :=
        Finset.single_le_sum (f := fun l => ∑ k ∈ Finset.range (r+2), t i l k)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ j, ∑ k ∈ Finset.range (r+2), t l j k :=
        Finset.single_le_sum (f := fun l => ∑ j, ∑ k ∈ Finset.range (r+2), t l j k)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      _ ≤ B := by dsimp [B]; linarith
  exact (hj L D hr G V S htrace z B hB hG a).smooth

theorem PinSourceModerate.proof : PinSourceModerate.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ _ hc hcC r
  obtain ⟨E, hE⟩ := ambientUncut_jets n L (r+1) hn hL φ A F σpoly
    Bpoly d c C hc hcC hσ
  obtain ⟨Q, hQ, hjet⟩ := chart_source_jet n r
  obtain ⟨N, hN, hcard⟩ := labelCount_bound n L
  obtain ⟨T, hT, hchart⟩ := chart_threshold n
  refine ⟨80+2*E+1, fun J Cjet => ?_⟩
  obtain ⟨K, b₀, hK, hb₀, huncut⟩ := hE J Cjet
  let K' := max 1 K
  have hK' : 1 ≤ K' := le_max_left _ _
  refine ⟨Q*N*K'^2, max (max b₀ T) (Real.exp 3),
    by positivity, hb₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro D hb hJ hupper hl hspec e V hV S a
  have hbase := (le_max_left _ _).trans hb
  have hD := hchart D.strength ((le_max_right _ _).trans hbase)
  have hlog := Real.log_le_log (Real.exp_pos 3) ((le_max_right _ _).trans hb)
  rw [Real.log_exp] at hlog
  have hr : ChartReady D :=
    ⟨(Real.exp_pos 3).trans_le ((le_max_right _ _).trans hb), hlog, hD.2⟩
  have hready : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  have hs z i j : ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e i j)
      (ambientConfig (Sum.elim (D.chart.read V z) V)) :=
    ambientUncut_smooth D hn hr hc hcC hl hupper hspec e i j _
      (read_coherent D hr e V hV z)
  have htrace := read_source_trace D hready e V hV
    (fun z i j => (hs z i j).differentiableAt (by simp)) S
  have hsm := chart_source_smooth D hr (ambientUncut D e) V S htrace hs a
  refine ⟨hsm, hsm.of_le (by simp) |>.contDiffOn, fun j hj z _ => ?_⟩
  let B := K' * D.strength^E
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hr.hb)
  have hG i j : LiftFlatScore.JetAt (r+1) (ambientUncut D e i j)
      (ambientConfig (Sum.elim (D.chart.read V z) V)) B :=
    (huncut D ((le_max_left _ _).trans hbase) hr hJ hl hupper hspec e i j
      (Sum.elim (D.chart.read V z) V) (read_coherent D hr e V hV z)).mono
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.positive.le _))
  have h := hjet L D hr (ambientUncut D e) V S htrace z B hB hG a
  refine (h.norm_le j hj).trans ?_
  calc
    _ ≤ Q*(N*D.strength^80)*B^2*D.strength := by
      have hb' := hr.positive.le
      gcongr
      exact hcard D hr
    _ = _ := by
      dsimp [B]
      rw [mul_pow, ← pow_mul, pow_add, pow_add, pow_one]
      ring

end

end SigmaModel
