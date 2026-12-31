module

public import SigmaModel.Statements.Hist.DataFacts
public import SigmaModel.Proofs.Compact.PassExtension.JetCutoffs

/-!
# The literal cutoffs of an observation and their jets (P2:L1760, L1876-1878)

Target: the cutoff fields of `HistoryObservationTests`. The fine cutoffs `χ` and the
guarded noise cutoffs are smooth functions of the ambient spins, with jets bounded
independently of the grid.
-/

public section

open SigmaModel.Compact SigmaModel.Hist Filter
open SigmaModel.CompactPass SigmaModel.LiftFlatScore
open scoped Topology

namespace SigmaModel.HistObsTests

variable {n : ℕ}

/-- The guarded noise cutoff as a function of the block mean and the ambient coarse spin. -/
@[expose] noncomputable def noiseRead (t : Tests) (cm : PassProfile (1 / 4) (1 / 2))
    (p : Amb n × Amb n) : ℝ :=
  extendPass (cm.f (1 - ‖p.1‖)) (t.noiseCut.f ‖p.2 - hat p.1‖)

theorem noiseRead_smooth (t : Tests) (hν : 0 < t.ν₀) (cm : PassProfile (1 / 4) (1 / 2)) :
    ContDiff ℝ (↑(⊤ : ENat)) (noiseRead (n := n) t cm) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : ‖p.1‖ < 1 / 2
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hp]
      with q hq
    rw [noiseRead, cm.zero _ (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖q.1‖)]
    simp [extendPass]
  · have h0 : p.1 ≠ 0 := by
      intro h
      exact hp (by rw [h, norm_zero]; norm_num)
    have ha : ContDiffAt ℝ (↑(⊤ : ENat)) (fun q : Amb n × Amb n => cm.f (1 - ‖q.1‖)) p :=
      (guard_mean_smooth cm n).contDiffAt.comp p contDiffAt_fst
    have hh : ContDiffAt ℝ (↑(⊤ : ENat)) (fun q : Amb n × Amb n => hat q.1) p :=
      (hat_at h0).comp p contDiffAt_fst
    have hc : ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => t.noiseCut.f ‖z‖) :=
      smooth_norm_flat t.noiseCut.smooth hν (c := 1) (fun s _ hs => t.noiseCut.one s hs.le)
    have hb : ContDiffAt ℝ (↑(⊤ : ENat))
        (fun q : Amb n × Amb n => t.noiseCut.f ‖q.2 - hat q.1‖) p :=
      hc.contDiffAt.comp p (contDiffAt_snd.sub hh)
    exact (contDiffAt_const.sub ha).add (ha.mul hb)

variable {g : Grid}

/-- The fine cutoff `χ` as a function of the ambient spins. -/
@[expose] noncomputable def fineCut (t : Tests) (x : g.X) (w : Joint g n) : ℝ :=
  t.cut.f ((∑ e ∈ Finset.univ.filter (fun e : Bond g.fine => bondDistance x e ≤ t.rcut),
    Real.exp (-t.rate * bondDistance x e) •
      (‖fineSpin w e.1 - fineSpin w e.tip‖ ^ p *
        (1 - t.chordCut.f ‖fineSpin w e.1 - fineSpin w e.tip‖))) / t.T)

/-- The guarded noise cutoff as a function of the ambient spins. -/
@[expose] noncomputable def noiseCutoff (φ : ℝ → ℝ) (t : Tests)
    (cm : PassProfile (1 / 4) (1 / 2)) (Y : g.Y) (w : Joint g n) : ℝ :=
  noiseRead t cm (ambientMean φ (fineSpin w) Y, coarseSpin w Y)

theorem fineCut_read (t : Tests) (x : g.X) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    t.χ (splitState fun i => unitSpin (w i) (hw i)).1 x = fineCut t x w := by
  unfold Tests.χ Tests.Ezero fineCut
  rw [Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [smul_eq_mul, mul_assoc]
    rfl
  · rfl

theorem noiseCutoff_read (φ : ℝ → ℝ) (t : Tests) (cm : PassProfile (1 / 4) (1 / 2))
    (Y : g.Y) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    extendPass (cm.f (1 - ‖g.mean φ (splitState fun i => unitSpin (w i) (hw i)).1 Y‖))
      (t.noiseCut.f (g.noiseChord φ (splitState fun i => unitSpin (w i) (hw i)).1
        (splitState fun i => unitSpin (w i) (hw i)).2 Y)) = noiseCutoff φ t cm Y w := rfl

theorem fineCut_smooth (t : Tests) (hε : 0 < t.ε) (x : g.X) (w : Joint g n)
    (hw : ∀ i, w i ≠ 0) : ContDiffAt ℝ (↑(⊤ : ENat)) (fineCut t x) w := by
  apply t.cut.smooth.contDiffAt.comp w
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro e _
  exact ((cutoff_norm_smooth t hε n).contDiffAt.comp w
    ((fineSpin_at hw e.1).sub (fineSpin_at hw e.tip))).const_smul _

theorem noiseCutoff_smooth (φ : ℝ → ℝ) (t : Tests) (hν : 0 < t.ν₀)
    (cm : PassProfile (1 / 4) (1 / 2)) (Y : g.Y) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (noiseCutoff φ t cm Y) w :=
  (noiseRead_smooth t hν cm).contDiffAt.comp w
    ((ambientMean_smooth φ fineSpin w (fineSpin_at hw) Y).prodMk (coarseSpin_at hw Y))

/-- The jets of order at most nine of all cutoffs, uniformly in the grid. -/
theorem uniform_cutoff_jets (n : ℕ) (t : Tests) (ht : t.Valid)
    (cm : PassProfile (1 / 4) (1 / 2)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (φ : ℝ → ℝ), g.Legal → 10 ≤ g.L → IsBump φ →
      ∀ w : Joint g n, (∀ i, ‖w i‖ = 1) →
        (∀ x, JetAt 9 (fineCut t x) w B) ∧ ∀ Y, JetAt 9 (noiseCutoff φ t cm Y) w B := by
  have hε := ht.2.2.2.2.2.2.2.2.2.2.2.1
  have hT := ht.2.2.2.2.2.2.2.1
  have hrate := ht.2.2.2.2.2.2.2.2.1
  have hν := ht.2.2.2.2.2.2.1
  obtain ⟨A, hA, hspin⟩ := uniform_spin_jets n
  obtain ⟨K, hK, hchord⟩ := uniform_comp
    (fun z : Amb n => ‖z‖ ^ p * (1 - t.chordCut.f ‖z‖))
    (cutoff_norm_smooth t hε n) (A + A)
  let N : ℕ := 2 * (2 * (t.rcut + 1) + 1) ^ 2
  obtain ⟨P, hP, hcut⟩ := uniform_comp t.cut.f t.cut.smooth ((1 / t.T) * (N * K))
  obtain ⟨Q, hQ, hnoise⟩ := uniform_comp (noiseRead (n := n) t cm)
    (noiseRead_smooth t hν cm) (max A A)
  refine ⟨max P Q, hP.trans (le_max_left _ _), fun g φ hg hL hφ w hw => ?_⟩
  obtain ⟨hf, hc⟩ := hspin g w hw
  refine ⟨fun x => ?_, fun Y => ?_⟩
  · let s := Finset.univ.filter (fun e : Bond g.fine => bondDistance x e ≤ t.rcut)
    have hcount : s.card ≤ N :=
      (bond_count s (ball x (t.rcut + 1)) (fun e he => ball_of_dist
        (dist_to_bond_ends (by simpa [s] using he)).1)).trans
        (Nat.mul_le_mul_left _ (ball_card _ _))
    have hsum : ∑ e ∈ s, Real.exp (-t.rate * bondDistance x e) ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ s, (1 : ℝ) := Finset.sum_le_sum fun e _ =>
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hrate.le) (by positivity))
        _ = s.card := by simp
        _ ≤ _ := by exact_mod_cast hcount
    have hj := weighted_sum_jet s (fun e => Real.exp (-t.rate * bondDistance x e))
      (fun e z => ‖fineSpin z e.1 - fineSpin z e.tip‖ ^ p *
        (1 - t.chordCut.f ‖fineSpin z e.1 - fineSpin z e.tip‖))
      w K N (by linarith) (fun _ _ => Real.exp_nonneg _) hsum
      (fun e _ => hchord _ w ((hf e.1).sub (hf e.tip)))
    have hdiv := scale_jet hj (1 / t.T) (C := 1 / t.T)
      (by rw [abs_of_nonneg (by positivity)])
    refine ((hcut _ w hdiv).mono (le_max_left P Q)).congr (Eventually.of_forall fun z => ?_)
    simp only [fineCut, Function.comp_apply, s, one_div_mul_eq_div]
  · have hmean := mean_jet φ hg hL hφ w A (by linarith) hf Y
    exact (hnoise _ w (hmean.pair (hc Y))).mono (le_max_right P Q)

end SigmaModel.HistObsTests
