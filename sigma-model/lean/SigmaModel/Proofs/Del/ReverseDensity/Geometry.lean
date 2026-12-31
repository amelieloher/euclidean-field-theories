module

public import SigmaModel.Proofs.Del.ReverseDensity.Pair
public import SigmaModel.Proofs.Del.ReverseDensity.Concentration
public import SigmaModel.Proofs.Del.ReverseDensity.Rotation
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry
import SigmaModel.Proofs.Hist.WordCount.Lattice
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Grid geometry and the rotation family for u.del.reverseDensity (P2:L3778–3782)
The blocks near `A`, the matching rotations of the minima and their measurability.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory

namespace SigmaModel.DelReverseDensity

variable {g : Grid}

/-- Fine sites close to a block near `A` have blocks in the doubled neighbourhood. -/
theorem near_blocks (hg : g.Legal) (hL : 10 ≤ g.L) (A : Finset g.Y) {w : ℕ} (hw : 3 ≤ w)
    {x x' : g.X} (hx' : g.index x' ∈ Compact.neighbourhood A w)
    (h : siteDist x x' ≤ g.L * (w / g.L + 1)) :
    g.index x ∈ Compact.neighbourhood A (2 * w) := by
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
  obtain ⟨z, hz, hd⟩ := hx'
  have h1 := CompactHistoryInput.index_dist_of_fine hg h
  have h2 : w / g.L ≤ w / 10 := Nat.div_le_div_left hL (by norm_num)
  have h3 := CompactLocalCentres.siteDist_triangle (g.index x) (g.index x') z
  exact ⟨z, hz, by omega⟩

theorem bond_blocks (hg : g.Legal) (hL : 10 ≤ g.L) (A : Finset g.Y) {w : ℕ} (hw : 3 ≤ w)
    (e : Bond g.fine)
    (h : g.index e.1 ∈ Compact.neighbourhood A w ∨
      g.index e.tip ∈ Compact.neighbourhood A w) :
    g.index e.1 ∈ Compact.neighbourhood A (2 * w) ∧
      g.index e.tip ∈ Compact.neighbourhood A (2 * w) := by
  have h1 : siteDist e.1 e.tip ≤ g.L * (w / g.L + 1) :=
    (CompactHistoryInput.siteDist_tip e).trans
      (Nat.mul_pos (by omega) (Nat.succ_pos _))
  have h2 : siteDist e.tip e.1 ≤ g.L * (w / g.L + 1) := by
    rwa [CompactHistoryInput.siteDist_comm]
  have hsub : Compact.neighbourhood A w ⊆ Compact.neighbourhood A (2 * w) :=
    DelPairedReverse.nbhd_mono A (by omega)
  rcases h with h | h
  · exact ⟨hsub h, near_blocks hg hL A hw h h2⟩
  · exact ⟨near_blocks hg hL A hw h h1, hsub h⟩

theorem close_blocks (hg : g.Legal) (hL : 10 ≤ g.L) (A : Finset g.Y) {w : ℕ} (hw : 3 ≤ w)
    (x : g.X)
    (hx : x ∈ Compact.neighbourhood (fineSites (Compact.neighbourhood A w)) w) :
    g.index x ∈ Compact.neighbourhood A (2 * w) := by
  obtain ⟨x', hx', hd⟩ : ∃ x' ∈ fineSites (Compact.neighbourhood A w), siteDist x x' ≤ w :=
    (Finset.mem_filter.1 hx).2
  unfold fineSites at hx'
  refine near_blocks hg hL A hw (Finset.mem_filter.1 hx').2 (hd.trans ?_)
  exact (Nat.lt_mul_div_succ w (by omega : 0 < g.L)).le

theorem far_setDistance (A : Finset g.Y) (hA : A.Nonempty) (w : ℕ) (Y : g.Y)
    (h : Y ∉ Compact.neighbourhood A w) : (w : ℝ) ≤ Hist.setDistance {Y} A := by
  have hne : (({Y} : Finset g.Y) ×ˢ A).Nonempty :=
    (Finset.singleton_nonempty Y).product hA
  unfold Hist.setDistance
  rw [dite_eq_left hne, Nat.cast_le]
  refine Finset.le_inf' _ _ fun z hz => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz
  rw [Finset.mem_singleton] at h1
  by_contra h3
  refine h ?_
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨z.2, h2, h1 ▸ (not_le.1 h3).le⟩

/-- The local centres do not see a change far from the site. -/
theorem centres_local {τ : ℝ} {j : ℕ} {S : Config g.Y 3 → Config g.X 3}
    (hS : g.LocalCentres τ j S) (A : Finset g.Y) {w : ℕ} (hw : 2 * j ≤ w)
    (V V' : Config g.Y 3) (hV : ∀ Y ∉ A, V Y = V' Y) (x : g.X)
    (hx : g.index x ∉ Compact.neighbourhood A w) : S V x = S V' x := by
  refine hS.2.1 V V' x fun Y hY => hV Y fun hA => hx ?_
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Y, hA, (HistoryWordCount.siteDist_le_of_mem_ball hY).trans hw⟩

theorem nonempty_sph : Nonempty (Sph 3) :=
  ((NormedSpace.sphere_nonempty (x := (0 : Amb 3)) (r := 1)).2 zero_le_one).to_subtype

/-- The centres, set to a constant outside the chart where they are continuous. -/
@[expose] noncomputable def safeSpins (τ : ℝ) (S : Config g.Y 3 → Config g.X 3)
    (V : Config g.Y 3) : Config g.X 3 := by
  classical
  exact (chart (8 * τ)).piecewise S (fun _ _ => Classical.choice nonempty_sph) V

/-- The rotations which take the minima at `V` to those at `V'` on the blocks `P`. -/
@[expose] noncomputable def matchRot (τ : ℝ) (S : Config g.Y 3 → Config g.X 3)
    (P : Finset g.Y) (V V' : Config g.Y 3) (x : g.X) : Amb 3 ≃ₗᵢ[ℝ] Amb 3 :=
  if g.index x ∈ P then shortRot (safeSpins τ S V x) (safeSpins τ S V' x)
  else LinearIsometryEquiv.refl ℝ (Amb 3)

theorem safeSpins_eq {τ : ℝ} {S : Config g.Y 3 → Config g.X 3} {V : Config g.Y 3}
    (hV : V ∈ chart (8 * τ)) : safeSpins τ S V = S V := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hV

theorem measurable_safeSpins {τ : ℝ} {S : Config g.Y 3 → Config g.X 3}
    (hS : ∀ x, ContinuousOn (fun V => S V x) (chart (8 * τ))) :
    Measurable (safeSpins τ S) := by
  classical
  have h : ContinuousOn S (chart (8 * τ)) := continuousOn_pi.2 hS
  exact h.measurable_piecewise continuousOn_const
    (CompactLocalCentres.isOpen_chart (n := 3) (R := g.coarse) (8 * τ)).measurableSet

theorem measurable_matchRot {τ : ℝ} {S : Config g.Y 3 → Config g.X 3}
    (hS : ∀ x, ContinuousOn (fun V => S V x) (chart (8 * τ))) (P : Finset g.Y) :
    Measurable (fun z : (Config g.Y 3 × Config g.Y 3) × Config g.X 3 =>
      rotField (matchRot τ S P z.1.1 z.1.2) z.2) := by
  refine measurable_pi_iff.2 fun x => ?_
  have hm := measurable_safeSpins hS
  have hv : Measurable (fun z : (Config g.Y 3 × Config g.Y 3) × Config g.X 3 => z.2 x) :=
    (measurable_pi_apply x).comp measurable_snd
  unfold rotField matchRot
  by_cases hx : g.index x ∈ P
  · simp only [ite_eq_left hx]
    exact measurable_shortRot
      ((measurable_pi_apply x).comp (hm.comp (measurable_fst.comp measurable_fst)))
      ((measurable_pi_apply x).comp (hm.comp (measurable_snd.comp measurable_fst))) hv
  · simp only [ite_eq_right hx]
    exact hv

/-- Away from the blocks `P₀` the minima move little, and on them the rotation matches
them. -/
theorem dist_rot {P₀ : Finset g.Y} {O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3}
    {S : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3}
    (hfix : ∀ x, g.index x ∉ P₀ → ∀ s, rotSpin (O x) s = s)
    (hmove : ∀ x, g.index x ∈ P₀ → rotSpin (O x) (S V x) = S V' x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdec : ∀ x, g.index x ∉ P₀ → dist (S V x) (S V' x) ≤ δ)
    (q : Config g.X 3) (x : g.X) :
    dist (rotField O q x) (S V' x) ≤ dist (q x) (S V x) + δ ∧
      dist (q x) (S V x) ≤ dist (rotField O q x) (S V' x) + δ := by
  by_cases hx : g.index x ∈ P₀
  · have h : dist (rotField O q x) (S V' x) = dist (q x) (S V x) := by
      rw [← hmove x hx, dist_spin, dist_spin]
      exact norm_rotField_sub O q (S V) x
    constructor <;> linarith
  · have h : rotField O q x = q x := hfix x hx (q x)
    rw [h]
    constructor
    · exact (dist_triangle _ (S V x) _).trans (by linarith [hdec x hx])
    · have h1 := hdec x hx
      rw [dist_comm] at h1
      exact (dist_triangle _ (S V' x) _).trans (by linarith)

theorem continuousOn_incoming {τ : ℝ} {U : Config g.X 3 → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ))) :
    ContinuousOn U (chart τ) := by
  have hc : Continuous (fun q : Config g.X 3 => fun x => (q x : Amb 3)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hmaps : Set.MapsTo (fun q : Config g.X 3 => fun x => (q x : Amb 3)) (chart τ)
      (ambientChart (chart τ)) := by
    intro q hq
    have h0 : ∀ x, (q x : Amb 3) ≠ 0 := by
      intro x h
      have h1 : ‖(q x : Amb 3)‖ = 1 := norm_eq_of_mem_sphere (q x)
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨h0, ?_⟩
    have h2 : (fun x => unitSpin (q x : Amb 3) (h0 x)) = q := by
      funext x
      refine Subtype.ext ?_
      change hat (q x : Amb 3) = (q x : Amb 3)
      unfold hat
      rw [norm_eq_of_mem_sphere (q x), inv_one, one_smul]
    rw [h2]
    exact hq
  refine (hU.continuousOn.comp hc.continuousOn hmaps).congr fun q _ => ?_
  exact (CompactLocalCentres.normalizedExtension_coe U q).symm

variable [LinearOrder g.TestLabel]

/-- The probability of the bad event at a coarse field below the energy cut. -/
theorem bad_small (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight))
    {S : Config g.Y 3 → Config g.X 3} {Ct ct atail B : ℝ} (hCt : 0 ≤ Ct) (hB : 0 ≤ B)
    (hres : DelResidualControl D S Ct ct atail)
    (hchart : ∀ r : State g.X g.Y 3, r.1 ∈ chart D.tests.τ → r ∈ p.chart)
    (hpi : ∀ r ∈ p.chart, IsProbabilityMeasure (p.π ∅ r))
    (hmom : ∀ r ∈ p.chart, ∀ o, p.moment ∅ r o 1 ≤ B)
    (V : Config g.Y 3) (hV : Ecut D.tests.rate V < 8 * D.tests.T) (F : Finset g.Y)
    {u nF nf : ℝ} (hu : 0 ≤ u) (hF : (F.card : ℝ) ≤ nF)
    (hf : ((Finset.univ.filter fun x => g.index x ∈ F).card : ℝ) ≤ nf) :
    (DelJointDraw D p V).real (badDraw p F (S V) u) ≤
      nF * B + nf * (Ct * Real.exp (-ct * D.b * u^2)) := by
  have hae : ∀ᵐ q ∂compactResidual D V, q ∈ chart D.tests.τ := by
    have hm : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
      (CompactLocalCentres.isOpen_chart (n := 3) (R := g.fine) D.tests.τ).measurableSet
    unfold compactResidual Grid.conditionalFine
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hm)
  have he : 0 ≤ Ct * Real.exp (-ct * D.b * u^2) := mul_nonneg hCt (Real.exp_pos _).le
  have h := draw_bad_le D p V hfin hw (hres.2.2 V hV).1
    (hae.mono fun q hq => hpi _ (hchart (q, V) hq)) F (S V) u B
    (Ct * Real.exp (-ct * D.b * u^2)) he hB
    (hae.mono fun q hq => hmom _ (hchart (q, V) hq))
    (fun x => (hres.2.2 V hV).2.1 x u hu)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hF hB) ?_)
  exact mul_le_mul_of_nonneg_right hf he

end SigmaModel.DelReverseDensity
