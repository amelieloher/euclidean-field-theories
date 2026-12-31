module

public import SigmaModel.Proofs.Tilt.PathGain.Transfer
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Tilt.PathAssembly

/-!
# TiltPathGain (P2:L5434–5446, L5720–5726)

Reverse growth applies at the upper path level. Joint-window stability transfers the moment
from the terminal tilt to the run restored at depth k.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathGain

private theorem level_strength_nonneg {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {r : Cal.Rules} {E : Cal.Reference D true} (hE : E.Valid r) (l : Fin (s.J+1)) :
    0 ≤ D.b l.val :=
  (zero_le_one.trans hs.2.2.2.2.1).trans
    (hE.1.2.2.2.2.2.2.2.2.2.1.2.2.1 l.val (Nat.lt_succ_iff.mp l.isLt))

theorem proof_of (growth : TiltGrowth.Stmt) (joint : CalEntropyJoint.Stmt)
    (projection : CalTiltProjection.Stmt) : TiltPathGain.Stmt := by
  classical
  unfold TiltPathGain.Stmt Tilt.ForLargeRules
  unfold TiltGrowth.Stmt Tilt.ForLargeRules at growth
  unfold CalEntropyJoint.Stmt at joint
  refine calRules_mono ?_ (calRules_and growth joint)
  rintro r - ⟨hG, hJ⟩ hf
  obtain ⟨H₁, hH₁, hG⟩ := hG hf
  obtain ⟨H₂, -, hJ⟩ := hJ
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun H hH q hq => ?_⟩
  obtain ⟨C, hC, hG⟩ := hG q hq
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  refine ⟨C^q, Real.one_le_rpow hC hq0, fun j i hj N δ hδ k hk => ?_⟩
  let M := (2^i : ℝ)^q
  have hM : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  let ε := δ / (2*M)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos hM)
  obtain ⟨m₀, β₀, d, hm₀, hβ₀, hd, hJ⟩ :=
    hJ H ((le_max_right _ _).trans hH) k (4*N) ((4*N+1)^2) ε hε
  refine ⟨m₀, β₀, d, hm₀, hβ₀, hd, ?_⟩
  intro s hs D hsH hβ hjJ E hE _ o h hh hside T _ hKL hkJ hiJ
  dsimp only
  intro I hI b hb hy
  let ik := Cal.levelAt s k hkJ
  let ii := Cal.levelAt s i hiJ
  let ij := Cal.levelAt s j hjJ
  let y (x : s.LevelSite true (Fin.last s.J)) (l : Fin (s.J+1)) :=
    (placed s.L (s.J-l.val) x (b l) : s.LevelSite true l)
  let G := square o h
  let B := (C^q)^(1+(stepsIn s ii ij).card-I.card) * (D.b ii.val/D.b ij.val)^(5/4*q)
  have hb0 : 0 ≤ D.b ii.val / D.b ij.val :=
    div_nonneg (level_strength_nonneg hE _) (level_strength_nonneg hE _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hki : ik ≤ ii := by change s.J-k ≤ s.J-i; omega
  have hij : ii < ij := by change s.J-i < s.J-j; omega
  have hbounds l (hl : l ∈ I) := step_bounds (hI hl)
  have hlev l (hl : l ∈ I) : ik ≤ l.castSucc := hki.trans (hbounds l hl).1
  have hcard : I.card ≤ i := by
    apply (Finset.card_le_card hI).trans
    rw [steps_card]
    change s.J-j-(s.J-i) ≤ i
    omega
  have hac : T ≪ E.P := (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL)).1
  obtain ⟨hT₀, hU, hT₀ac, hUac, _⟩ := projection r s hs D E hE T inferInstance hac ik
  let F (x : s.LevelSite true (Fin.last s.J)) (z : Cal.Run s true) :=
    ENNReal.ofReal (pathGain (hs := hs) r.φ I (y x) z)^q
  have hgrowth x (hx : x ∈ G) (μ : Measure (Cal.Level s true ij)) [IsProbabilityMeasure μ]
      (hμ : ∀ᵐ V ∂μ, V ∈ Cal.levelSupport D r.t true ij) :
      (∫⁻ z, F x z ∂E.restart ij μ) ≤ ENNReal.ofReal B := by
    have hHs : H₁ ≤ s.H := hsH ▸ (le_max_left _ _).trans hH
    have h := hG s hs D hHs E hE ii ij hij I hbounds (y x) (hy x hx) μ hμ
    apply remove_root (zero_le_one.trans hC) hb0 hq
    rw [steps_card, ← Nat.add_sub_assoc (show ii.val ≤ ij.val from hij.le)]
    exact h
  have hRef x (hx : x ∈ G) : (∫⁻ z, F x z ∂E.P) ≤ ENNReal.ofReal B := by
    have := hE.2.2.2.1.1
    have := (Measure.isProbabilityMeasure_map_iff
      (CalForwardStage.measurable_v ij).aemeasurable).2 (inferInstance : IsProbabilityMeasure E.P)
    rw [← restart_reference hE ij]
    exact hgrowth x hx _ (CalForwardStage.ae_levelSupport hE ij)
  have hEnd x (hx : x ∈ G) : (∫⁻ z, F x z ∂E.T0 T) ≤ ENNReal.ofReal B := by
    have hpre := (projection r s hs D E hE T inferInstance hac ij).2.2.2.2.2.2.1
    rw [← gain_moment_eq_of_prefix hI (y x) q r.φ hpre]
    let μ := (E.T0 T).map (Cal.Run.v ij)
    have := (Measure.isProbabilityMeasure_map_iff
      (CalForwardStage.measurable_v ij).aemeasurable).2 hT₀
    exact hgrowth x hx μ ((hT₀ac.map (CalForwardStage.measurable_v ij)).ae_le
      (CalForwardStage.ae_levelSupport hE ij))
  refine ⟨hRef, ?_⟩
  have hGcard : G.card = h^2 := CostTuples.square_card o (by
    change h ≤ s.sideAt true s.J
    omega)
  have hmc : m₀ ≤ G.card := by
    rw [hGcard]
    exact hh.trans (Nat.le_self_pow (by decide) h)
  have hKL' : klDiv T E.P ≤ ENNReal.ofReal (d*(G.card : ℝ)) := by
    simpa only [hGcard, Nat.cast_pow] using hKL
  let e := (G.equivFin).symm
  let A := anchorWindows hs ik N ∘ (fun a => (e a).val)
  have hA := anchorWindows_valid (hs := hs) ik N G.card (fun a => (e a).val)
    (Subtype.val_injective.comp e.injective)
  have hdepth : Cal.depth ik = k := by change s.J-(s.J-k) = k; omega
  have hjoint := hJ s hs D hsH hβ E hE ik hdepth G.card hmc A hA T inferInstance hac hKL'
  let V a := Bg.tv (T.map ((A a).read E)) ((E.Uk ik T).map ((A a).read E))
  let W a := Bg.tv (T.map ((A a).read E)) ((E.T0 T).map ((A a).read E))
  have hδ' : M * (ε + ε) ≤ δ := by
    dsimp only [ε]
    field_simp
    ring_nf
    exact le_rfl
  change (∑ x : G, ∫⁻ z, F x.val z ∂E.Uk ik T) / (G.card : ℝ≥0∞) ≤ _
  rw [← e.sum_comp (fun x : G => ∫⁻ z, F x.val z ∂E.Uk ik T)]
  refine average_window_transfer (hm₀.trans_le hmc) _ V W (fun _ => PathAsm.tv_ne_top _ _)
    (fun _ => PathAsm.tv_ne_top _ _) hB hM.le hδ'
    (hjoint _ (Or.inr rfl)) (hjoint _ (Or.inl rfl)) ?_
  intro a
  have hoff l (hl : l ∈ I) :
      ∃ c ∈ offsetBox N, y (e a).val l.succ = placed s.L (s.J-l.succ.val) (e a).val c := by
    refine ⟨b l.succ, hb l.succ ?_ (hbounds l hl).2, rfl⟩
    exact (hbounds l hl).1.trans (Nat.le_succ _)
  have h := moment_le_of_joint_tv hE (e a).val I hlev (y (e a).val) hoff q hq0 i hcard
    (E.Uk ik T) (E.T0 T) hUac hT₀ac
  refine h.trans (add_le_add (hEnd _ (e a).property) ?_)
  have htv : Bg.tv ((E.Uk ik T).map ((A a).read E)) ((E.T0 T).map ((A a).read E))
      ≤ V a + W a := by
    exact (Bg.TotalVariation.triangle _ (T.map ((A a).read E)) _).trans_eq
      (congrArg₂ (· + ·) (Bg.TotalVariation.symm _ _) rfl)
  gcongr
  exact htv

end SigmaModel.TiltPathGain
