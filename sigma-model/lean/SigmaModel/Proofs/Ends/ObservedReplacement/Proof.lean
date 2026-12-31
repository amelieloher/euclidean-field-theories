module

public import SigmaModel.Statements.Ends.Construction
public import SigmaModel.Proofs.Ends.ObservedReplacement.Bounds
public import SigmaModel.Proofs.Ends.ObservedReplacement.Noise
public import SigmaModel.Proofs.Ends.ObservedReplacement.Mass
public import SigmaModel.Proofs.Ends.ObservedReplacement.Matching
public import SigmaModel.Proofs.Ends.ObservedReplacement.Symmetry
public import SigmaModel.Proofs.Moves.MeanTransport.Margin

/-!
# `CompactObservedReplacement` (P2:L1708–1724, L1726, L1750–1753, L1769)

The rule of a square turns every fine spin of the square by a Haar rotation, turns every touched
observation and carries it from the turned old block mean to the new one. Its density is the weight
of the two fine fields times, for every touched block, cutoffs of the two mean lengths and a
normalised bump of the observation rotation.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

open CompactObservedReplacement in
theorem CompactObservedReplacement.proof : CompactObservedReplacement.Stmt := by
  intro φ hφ L hL
  obtain ⟨τ₀, hτ0, hτ1, hmargin⟩ := CompactChartMeanMargin.proof φ hφ L hL
  refine ⟨τ₀, hτ0, hτ1, fun Bw kf D hkD => ?_⟩
  obtain ⟨B, hB, hbounds⟩ := exists_rule_bounds Bw kf L hL
  obtain ⟨m, hm, hmass⟩ := exists_mass_bound Bw kf hτ0
  refine ⟨B, m, hB, hm, fun g y r w => rule φ y r D w, ?_, ?_, ?_⟩
  · intro g hg hgL _ y r hr w hw
    have hmean : ∀ q : Config g.X 3, q ∈ chart τ₀ → ∀ Y, 3 / 4 < ‖g.mean φ q Y‖ :=
      fun q hq Y => hmargin g hg hgL 3 le_rfl q hq Y
    have hw0 : ∀ z, 0 ≤ w z := fun z => (hw.1 z).1
    have hrD : r ≤ D := hr.trans hkD
    have hb := hbounds g hg hgL φ hφ y r hr D w hw
    refine ⟨⟨⟨rule_selector φ hw0 (hw.2.2.2 0), rule_local φ hg hw hrD, rule_blocks φ w,
      rule_equivariant φ hw.2.2.1, hb.1, hb.2, index_mem_obsSet (self_mem_ball y r),
      (obsSet_subset hg).trans fun _ hx => ball_mono hr hx, subset_rfl⟩,
      fun _ => rfl, fun s (mark : Mark g y r) z hz => ?_,
      fun s (mark : Mark g y r) hmem => ?_⟩,
      fun d hd cnoise => rule_noise hw0 hmean d hd cnoise, fun s q' hs hq' hout h1 => ?_⟩
    · change turnSpin (extA (g := g) (y := y) (r := r) mark z) (s.1 z) = s.1 z
      rw [extA_out _ hz, turnSpin_one]
    · exact join_mem_closure hw0 hmem
    · exact hmass g φ hmean y r hr D w hw s q' hs hq' hout h1
  · intro g g' hg hg' _ _ _ _ A A' S match' P hP h2D y hy r hr w w' _ _ hww
    exact rule_agree hg hg' hP hφ h2D y hy (hr.trans hkD) hww
  · intro g hg _ _ σ f hsym hrem y r _ w w' _ _ hww
    exact rule_carried hg hrem hsym hφ hww

end SigmaModel
