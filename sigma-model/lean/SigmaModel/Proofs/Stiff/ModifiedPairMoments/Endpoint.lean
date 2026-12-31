module

public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.MixedCalculus
public import SigmaModel.Statements.Stiff.Locality
public import SigmaModel.Proofs.Stiff.RegularFamily.Quadratic
public import SigmaModel.Proofs.Stiff.RegularFamily.Untruncated
import SigmaModel.Proofs.Stiff.Interpolation.Profiles
import SigmaModel.Proofs.Euclid.Cumulants.JetProducts

/-! # Smooth interpolation pieces for ModifiedPairMoments, P2:L2679–2688. -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularFamily
open scoped Topology
open SigmaModel.ConditionalConvexity

namespace SigmaModel.ModifiedPairMoments

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d

/-- One endpoint's local coordinates for the common increment. -/
@[expose] def endpoint (V : Config g.Y (d+1))
    (F : Config g.Y (d+1) → Z → ℝ) (u : P) (z : Z) : ℝ :=
  normalizedExtension (fun r => F r z) (coarseMap g.Y (d+1) (fieldCoord V + u))

/-- The history function appearing as the logarithm of the partition function. -/
@[expose] def history (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) := D.spinLift V E (fun r => Real.log (D.Z r))

private theorem log_extension {X : Type} {n : ℕ} (F : Config X n → ℝ) (v : X → Amb n) :
    normalizedExtension (fun r => Real.log (F r)) v = Real.log (normalizedExtension F v) := by
  unfold normalizedExtension
  split_ifs <;> simp

/-- The endpoint chart and smoothness conditions used by the three pieces. -/
structure Endpoint (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) where
  S : LocalChart D V
  frame : Stiff.IsFrame (D.pred V) E
  fine : S.FineDomain E
  tauPos : 0 < D.tests.τ
  tauLt : D.tests.τ < 1
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  smoothZ : Hist.SmoothOn D.Z D.HistoryDomain
  posZ : ∀ r ∈ D.HistoryDomain, 0 < D.Z r
  strength : 0 < D.b
  centreSmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (LocalChart.centre (D := D) (V := V) E x) S.U
  centreSmall : ∀ x, ‖LocalChart.centre (D := D) (V := V) E x (fieldCoord V)‖ ≤ 1/4

variable {V : Config g.Y (d+1)} {E : Frame d g.X}

namespace Endpoint

@[expose] def U (H : Endpoint D V E) : Set P := (fun u : P => fieldCoord V + u) ⁻¹' H.S.U

theorem isOpen (H : Endpoint D V E) : IsOpen H.U :=
  H.S.isOpen.preimage (continuous_const.add continuous_id)

theorem zero_mem (H : Endpoint D V E) : (0 : P) ∈ H.U := by
  simpa only [U, mem_preimage, add_zero] using H.S.base_mem

theorem eval (H : Endpoint D V E) {u : P} (hu : u ∈ H.U)
    (F : Config g.Y (d+1) → Z → ℝ) (z : Z) :
    endpoint V F u z = F (read V (fieldCoord V + u)) z := by
  have hn : ∀ Y, coordField (fieldCoord V + u) Y ≠ 0 := H.S.nonzero hu
  unfold endpoint normalizedExtension RegularFamily.read
  split_ifs with h
  · rfl
  · exact (h hn).elim

private theorem smooth_of_shift (H : Endpoint D V E) {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (H.S.U ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => F (fieldCoord V + p.1) p.2) (H.U ×ˢ univ) :=
  hF.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hp => ⟨hp.1, trivial⟩)

theorem regular_smooth (H : Endpoint D V E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V (D.family V E none))) (H.U ×ˢ univ) := by
  have hcore := H.S.core_smooth H.frame none H.tauPos H.tauLt H.fine H.smoothU H.smoothZ H.posZ
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry
      (fun u z => core D V E none u (cutField D z) + familyQuad D V E u z)) (H.S.U ×ˢ univ) :=
    hcore.add (H.S.quad_smooth H.frame)
  apply (H.smooth_of_shift hs).congr
  intro p hp
  change endpoint V (D.family V E none) p.1 p.2 = _
  rw [H.eval hp.1]
  have he := family_decomposition H.S E none hp.1 p.2
  rw [H.S.ambientFamily_apply none hp.1] at he
  simpa only [add_zero] using he

theorem history_smooth (H : Endpoint D V E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V (history D V E))) (H.U ×ˢ univ) := by
  let coreAt (N : Option ℕ) (u : P) (z : Z) := core D V E N u (cutField D z)
  have h (N : Option ℕ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (coreAt N)) (H.S.U ×ˢ univ) :=
    H.S.core_smooth H.frame N H.tauPos H.tauLt H.fine H.smoothU H.smoothZ H.posZ
  let F := fun u z => -D.b * (coreAt (some 0) u z - coreAt none u z)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (H.S.U ×ˢ univ) :=
    contDiffOn_const.mul ((h (some 0)).sub (h none))
  apply (H.smooth_of_shift hF).congr
  intro p hp
  change endpoint V (history D V E) p.1 p.2 = F (fieldCoord V + p.1) p.2
  rw [H.eval hp.1]
  simp only [F, coreAt, core, history, ConditionalData.spinLift, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, cutField, log_extension]
  unfold ConditionalData.q
  field_simp [H.strength.ne']
  ring

theorem centre_shift_smooth (H : Endpoint D V E) (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : P => LocalChart.centre (D := D) (V := V) E x (fieldCoord V+u)) H.U :=
  (H.centreSmooth x).comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hu => hu)

end Endpoint

private def toAmbient : P × Z →L[ℝ] (g.Y → Amb (d+1)) × Z :=
  (coarseMap g.Y (d+1)).prodMap (ContinuousLinearMap.id ℝ Z)

private def basisDirection (a : (g.X ⊕ g.Y) × (Amb d × Amb (d+1))) :
    (g.Y → Amb (d+1)) × Z :=
  match a.1 with
  | .inl x => (0, fun c => if c.1 = x then a.2.1 c.2 else 0)
  | .inr y => (Pi.single y a.2.2, 0)

private theorem basis_directions (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) :
    ((J.map Sum.inl ++ C.map Sum.inr).map
      (toAmbient (g := g) (d := d) ∘ EuclidRecursion.jetDirection)) =
        (mixedLabels J C).map basisDirection := by
  unfold mixedLabels
  simp only [List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    apply Prod.ext
    · change coarseMap g.Y (d+1) (Pi.single k 1) =
        Pi.single k.1 (EuclideanSpace.single k.2 1)
      ext y i
      by_cases h : y = k.1
      · subst y
        simp [coordField, Pi.single_apply, Prod.ext_iff]
      · simp [coordField, Prod.ext_iff, h]
    · rfl
  · apply List.map_congr_left
    intro c _
    apply Prod.ext
    · exact map_zero (coarseMap g.Y (d+1))
    · change Pi.single c (1 : ℝ) = fun e =>
        if e.1 = c.1 then (EuclideanSpace.single c.2 (1 : ℝ)) e.2 else 0
      funext e
      by_cases h : e.1 = c.1 <;> simp [Pi.single_apply, Prod.ext_iff, h]

/-- The mixed partials in common increments agree with the labelled ambient spin jets. -/
theorem endpoint_jet (V : Config g.Y (d+1)) (F : Config g.Y (d+1) → Z → ℝ)
    (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) (z : Z)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V F)) (0,z)) :
    euclidJet (endpoint V F) J C 0 z =
      conditionalJet F V z
        (fun i : Fin (mixedLabels J C).length => ((mixedLabels J C).get i).1)
        (fun i => ((mixedLabels J C).get i).2) := by
  let f (p : (g.Y → Amb (d+1)) × Z) := normalizedExtension (fun r => F r p.2) p.1
  let w : (g.Y → Amb (d+1)) × Z := (fun Y => (V Y : Amb (d+1)), 0)
  let p : P × Z := (0,z)
  let L := (flatMap g.Y (d+1)).prodMap (ContinuousLinearMap.id ℝ Z)
  let a : P × Z := (-fieldCoord V, 0)
  have hLp : L (toAmbient p + w) + a = p := by
    apply Prod.ext
    · change flatMap g.Y (d+1) ((coarseMap g.Y (d+1) 0) + w.1) + -fieldCoord V = 0
      rw [map_zero, zero_add]
      change fieldCoord V + -fieldCoord V = 0
      exact add_neg_cancel _
    · change (z + 0) + 0 = z
      simp
  have heF : f = fun y => Function.uncurry (endpoint V F) (L y + a) := by
    funext y
    have he : fieldCoord V + (L y + a).1 = flatMap g.Y (d+1) y.1 := by
      change fieldCoord V + (flatMap g.Y (d+1) y.1 + -fieldCoord V) = _
      abel
    change f y = normalizedExtension (fun r => F r ((y.2 + 0))) (coordField (fieldCoord V +
      (L y + a).1))
    rw [he, coordField_flatMap, add_zero]
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f (toAmbient p + w) := by
    rw [heF]
    have ho : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V F))
        (L (toAmbient p+w)+a) := by rw [hLp]; exact hF
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun y => L y + a) := L.contDiff.add contDiff_const
    exact ho.comp (toAmbient p+w) hi.contDiffAt
  have he : Function.uncurry (endpoint V F) = fun y => f (toAmbient y + w) := by
    funext y
    change normalizedExtension (fun r => F r y.2) (coarseMap g.Y (d+1) (fieldCoord V+y.1)) =
      normalizedExtension (fun r => F r (y.2+0)) (coarseMap g.Y (d+1) y.1 + w.1)
    rw [add_zero, map_add, coarseMap_apply, coordField_fieldCoord, add_comm w.1]
  let B := J.map Sum.inl ++ C.map Sum.inr
  change euclidMixed (endpoint V F) B p.1 p.2 = _
  rw [mixed_eq_iterated B (hF.of_le (by simp)), he, iterated_affine toAmbient w hf]
  change iteratedFDeriv ℝ B.length f (toAmbient p+w)
    (fun i => (toAmbient ∘ EuclidRecursion.jetDirection) (B.get i)) = _
  rw [← directionWord_get B (toAmbient ∘ EuclidRecursion.jetDirection) (hf.of_le (by simp))]
  change Bg.RotationWords.directionWord
    ((J.map Sum.inl ++ C.map Sum.inr).map (toAmbient ∘ EuclidRecursion.jetDirection)) f
      (toAmbient p+w) = _
  rw [basis_directions, directionWord_get _ _ (hf.of_le (by simp))]
  unfold conditionalJet
  change iteratedFDeriv ℝ _ f (toAmbient p + w) _ = iteratedFDeriv ℝ _ f _ _
  have hw : toAmbient p + w = ((fun Y => (V Y : Amb (d+1))), z) := by
    apply Prod.ext
    · change coarseMap g.Y (d+1) 0 + w.1 = _
      simp only [map_zero, zero_add]
      rfl
    · exact add_zero z
  rw [hw]
  rfl

section Pair

variable {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Frame d g.X}
local notation "Q" => (PairLabel g d → ℝ)

@[expose] def regularPair (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) :=
  blend (endpoint V₀ (D.family V₀ E₀ none)) (endpoint V₁ (D.family V₁ E₁ none))

@[expose] def historyPair (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) :=
  blend (endpoint V₀ (history D V₀ E₀)) (endpoint V₁ (history D V₁ E₁))

theorem increments_point (t : ℝ) : increments (pairPoint g d t) = (0 : P) := rfl

private theorem shifted (V : Config g.Y (d+1)) (θ : Q) :
    shiftedField V θ = coordField (fieldCoord V + increments θ) := by
  change _ = coarseMap g.Y (d+1) (fieldCoord V + increments θ)
  rw [map_add, coarseMap_apply, coordField_fieldCoord]
  rfl

private theorem decompose (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁)
    {θ : Q} (h₀ : increments θ ∈ H₀.U) (h₁ : increments θ ∈ H₁.U) (N : ℕ) (z : Z) :
    D.pairFamily V₀ V₁ E₀ E₁ (some N) θ z =
      (regularPair D V₀ V₁ E₀ E₁ θ z + (-D.b⁻¹) * historyPair D V₀ V₁ E₀ E₁ θ z) +
        D.pairPenalty V₀ V₁ E₀ E₁ N θ z := by
  have hn₀ : ∀ Y, coordField (fieldCoord V₀ + increments θ) Y ≠ 0 := H₀.S.nonzero h₀
  have hn₁ : ∀ Y, coordField (fieldCoord V₁ + increments θ) Y ≠ 0 := H₁.S.nonzero h₁
  unfold regularPair historyPair blend
  rw [H₀.eval h₀, H₁.eval h₁, H₀.eval h₀, H₁.eval h₁]
  unfold ConditionalData.pairFamily ConditionalData.pairPenalty
  simp only [shifted, normalizedExtension, dite_eq_left hn₀, dite_eq_left hn₁]
  unfold RegularFamily.read
  simp only [dite_eq_left hn₀, dite_eq_left hn₁, ConditionalData.interpolate,
    ConditionalData.family,
    history, ConditionalData.spinLift]
  simp only [log_extension]
  -- The fine normalization on each side is the same before taking the logarithm.
  ring

private theorem profile_smooth (hvalid : D.tests.Valid) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => penExtension D.tests D.penCut s +
      wallApprox D.tests D.wallCut N s / D.b) := by
  have hvalid' := hvalid
  obtain ⟨_, hk, hζ, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hvalid
  have hp := penDensity_density D.tests D.penCut hζ (mul_pos hk hδ)
  simp only [ConditionalConvexity.penExtension_eq, ConditionalInterpolation.wallApprox_eq_ramp]
  exact (contDiff_twicePrim hp.smooth).add
    ((ConditionalInterpolation.ramp_smooth
      (ConditionalInterpolation.wall_hump hvalid' D.wallCut N).smooth).div_const _)

theorem penalty_smooth (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁)
    (hvalid : D.tests.Valid) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (N : ℕ) (z : Z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (D.pairPenalty V₀ V₁ E₀ E₁ N))
      (pairPoint g d t,z) := by
  let θ := pairPoint g d t
  let p := (θ,z)
  let U : Set Q := increments ⁻¹' (H₀.U ∩ H₁.U)
  have hU : IsOpen U := (H₀.isOpen.inter H₁.isOpen).preimage increments.continuous
  have hmem : θ ∈ U := by
    change increments (pairPoint g d t) ∈ H₀.U ∩ H₁.U
    rw [increments_point]
    exact ⟨H₀.zero_mem, H₁.zero_mem⟩
  let v (x : g.X) (q : Q × Z) :=
    (1-q.1 none) • LocalChart.centre (D := D) (V := V₀) E₀ x (fieldCoord V₀+increments q.1) +
      q.1 none • LocalChart.centre (D := D) (V := V₁) E₁ x (fieldCoord V₁+increments q.1)
  have hc (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (v x) p := by
    have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Q × Z => q.1 none) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairLabel g d => ℝ)
        none).contDiff.comp contDiff_fst).contDiffAt
    have hinc : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q × Z => increments q.1) :=
      (increments (K := g.Y × Fin (d+1))).contDiff.comp contDiff_fst
    exact ((contDiffAt_const.sub ht).smul (((H₀.centre_shift_smooth x).contDiffAt
      (H₀.isOpen.mem_nhds hmem.1)).comp p hinc.contDiffAt)).add
      (ht.smul (((H₁.centre_shift_smooth x).contDiffAt (H₁.isOpen.mem_nhds hmem.2)).comp
        p hinc.contDiffAt))
  have hv (x : g.X) : ‖v x p‖ ≤ 1/4 := by
    dsimp only [v, p, θ]
    rw [increments_point, add_zero, add_zero]
    change ‖(1-t) • _ + t • _‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left (H₀.centreSmall x) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left (H₁.centreSmall x) ht]
  have hs (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Q × Z => radialChord D.radial (euclidSite q.2 x) (v x q)) p := by
    have hz : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q × Z => euclidSite q.2 x) :=
      (siteL x).contDiff.comp contDiff_snd
    have ha := (contDiffAt_const.sub ((hc x).norm_sq ℝ)).sqrt
      (show 1 - ‖v x p‖^2 ≠ 0 by nlinarith [hv x, norm_nonneg (v x p)])
    have hb := ((radialNorm_contDiff D.radial).comp hz).contDiffAt (x := p)
    have he : (fun q : Q × Z => radialChord D.radial (euclidSite q.2 x) (v x q)) =
        fun q => 1 - Real.sqrt (1-‖v x q‖^2) + Real.sqrt (1-‖v x q‖^2) *
          radialNorm D.radial (euclidSite q.2 x) - inner ℝ (v x q) (euclidSite q.2 x) := by
      funext q
      rw [radialChord_eq]
      rfl
    rw [he]
    exact ((contDiffAt_const.sub ha).add (ha.mul hb)).sub ((hc x).inner ℝ hz.contDiffAt)
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Q × Z => ∑ x,
      (let s := radialChord D.radial (euclidSite q.2 x) (v x q)
       penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut N s / D.b)) p :=
    ContDiffAt.sum fun x _ => (profile_smooth hvalid N).contDiffAt.comp p (hs x)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(hU.preimage continuous_fst).mem_nhds hmem] with q hq
  have hn₀ : ∀ Y, coordField (fieldCoord V₀ + increments q.1) Y ≠ 0 := H₀.S.nonzero hq.1
  have hn₁ : ∀ Y, coordField (fieldCoord V₁ + increments q.1) Y ≠ 0 := H₁.S.nonzero hq.2
  unfold Function.uncurry ConditionalData.pairPenalty
  simp only [shifted, normalizedExtension, dite_eq_left hn₀, dite_eq_left hn₁, v, LocalChart.centre,
    RegularFamily.read]

/-- After taking any listed partials, the bulk and penalty jets still add. -/
theorem pair_decomposed_jet (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁)
    (hvalid : D.tests.Valid) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (N : ℕ) (z : Z) (J : List (PairLabel g d ⊕ EuclidCoord g.X d)) :
    euclidMixed (D.pairFamily V₀ V₁ E₀ E₁ (some N)) J (pairPoint g d t) z =
      (euclidMixed (regularPair D V₀ V₁ E₀ E₁) J (pairPoint g d t) z +
        (-D.b⁻¹) * euclidMixed (historyPair D V₀ V₁ E₀ E₁) J (pairPoint g d t) z) +
      euclidMixed (D.pairPenalty V₀ V₁ E₀ E₁ N) J (pairPoint g d t) z := by
  let θ := pairPoint g d t
  let U : Set Q := increments ⁻¹' (H₀.U ∩ H₁.U)
  have hU : IsOpen U := (H₀.isOpen.inter H₁.isOpen).preimage increments.continuous
  have hmem : θ ∈ U := by
    change increments (pairPoint g d t) ∈ H₀.U ∩ H₁.U
    rw [increments_point]
    exact ⟨H₀.zero_mem, H₁.zero_mem⟩
  let F := regularPair D V₀ V₁ E₀ E₁
  let G := historyPair D V₀ V₁ E₀ E₁
  let T := D.pairPenalty V₀ V₁ E₀ E₁ N
  have hh (W : Set P) (ho : IsOpen W) (hw : increments θ ∈ W) :=
    (ho.prod isOpen_univ).mem_nhds (show (increments θ,z) ∈ W ×ˢ univ from ⟨hw,trivial⟩)
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (θ,z) :=
    blend_smooth (H₀.regular_smooth.contDiffAt (hh _ H₀.isOpen hmem.1))
      (H₁.regular_smooth.contDiffAt (hh _ H₁.isOpen hmem.2))
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry G) (θ,z) :=
    blend_smooth (H₀.history_smooth.contDiffAt (hh _ H₀.isOpen hmem.1))
      (H₁.history_smooth.contDiffAt (hh _ H₁.isOpen hmem.2))
  have hg' : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun u x => (-D.b⁻¹) * G u x)) (θ,z) :=
    hg.const_smul (-D.b⁻¹)
  have hfg : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun u x => F u x + (-D.b⁻¹) * G u x)) (θ,z) := hf.add hg'
  have he := EuclidCumulants.mixed_congr hU
    (fun u (hu : u ∈ U) x => decompose H₀ H₁ hu.1 hu.2 N x) J θ hmem z
  change euclidMixed _ J θ z = (euclidMixed F J θ z + (-D.b⁻¹) * euclidMixed G J θ z) +
    euclidMixed T J θ z
  exact he.trans (by
    rw [mixed_add J hfg (penalty_smooth H₀ H₁ hvalid ht ht' N z),
      mixed_add J hf hg', mixed_scale hg])

/-- The two derivatives used in PairJetBounds for any affine interpolation of spin families. -/
theorem endpoint_blend_jets (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁)
    (F₀ F₁ : Config g.Y (d+1) → Z → ℝ)
    (h₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V₀ F₀)) (H₀.U ×ˢ univ))
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V₁ F₁)) (H₁.U ×ˢ univ))
    (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) (t : ℝ) (z : Z) :
    let B := mixedLabels J C
    let I (i : Fin B.length) := (B.get i).1
    let v (i : Fin B.length) := (B.get i).2
    let f₀ := conditionalJet F₀ V₀ z I v
    let f₁ := conditionalJet F₁ V₁ z I v
    let F := blend (endpoint V₀ F₀) (endpoint V₁ F₁)
    euclidJet F (J.map some) C (pairPoint g d t) z = (1-t)*f₀+t*f₁ ∧
    euclidJet F (none :: J.map some) C (pairPoint g d t) z = f₁-f₀ := by
  dsimp only
  let L := J.map Sum.inl ++ C.map Sum.inr
  have hJ : L.map (Sum.map some id) = (J.map some).map Sum.inl ++ C.map Sum.inr := by
    simp [L, List.map_map, Function.comp_def]
  have ha := h₀.contDiffAt ((H₀.isOpen.prod isOpen_univ).mem_nhds
    (show (0,z) ∈ H₀.U ×ˢ univ from ⟨H₀.zero_mem,trivial⟩))
  have hb := h₁.contDiffAt ((H₁.isOpen.prod isOpen_univ).mem_nhds
    (show (0,z) ∈ H₁.U ×ˢ univ from ⟨H₁.zero_mem,trivial⟩))
  have ha' := endpoint_jet V₀ F₀ J C z ha
  have hb' := endpoint_jet V₁ F₁ J C z hb
  have hθ : increments (pairPoint g d t) = 0 := rfl
  have hF := mixed_blend (θ := pairPoint g d t) L (hθ ▸ ha) (hθ ▸ hb)
  have hU := H₀.isOpen.inter H₁.isOpen
  have hm : increments (pairPoint g d t) ∈ H₀.U ∩ H₁.U := hθ ▸ ⟨H₀.zero_mem, H₁.zero_mem⟩
  have hG := mixed_blend_mark hU hm (z := z) L
    (h₀.mono (fun _ h => ⟨h.1.1,h.2⟩)) (h₁.mono (fun _ h => ⟨h.1.2,h.2⟩))
  rw [hJ, hθ] at hF hG
  change euclidMixed (endpoint V₀ F₀) L 0 z = _ at ha'
  change euclidMixed (endpoint V₁ F₁) L 0 z = _ at hb'
  rw [ha', hb'] at hF hG
  exact ⟨hF, hG⟩

end Pair

/-- Logarithmic history control on the domain needed by the spin-lift estimates. -/
theorem history_control {Ch ch vh : ℝ} (h : D.HistoryControl Ch ch vh)
    (hb : 0 ≤ D.b) (hCh : 0 ≤ Ch) (hch : 0 ≤ ch) :
    FieldControl D.tests.τ (fun r => Real.log (D.Z r)) Ch Ch vh := by
  refine ⟨?_, fun r hr m hm hm₈ I v hv => ?_⟩
  · unfold Hist.SmoothOn
    have he : normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) =
        fun q => Real.log (normalizedExtension (D.Z ∘ splitState) q) :=
      funext fun q => log_extension (D.Z ∘ splitState) q
    rw [he]
    apply h.2.1.log
    intro q hq
    obtain ⟨hn, hp⟩ := hq
    unfold normalizedExtension
    rw [dite_eq_left hn]
    exact (h.2.2.1 _ hp).ne'
  have hJ := h.2.2.2.2 r hr m I v ⟨hm, Or.inl hm₈⟩ hv
  have relax (s : ℝ) : Ch * Real.exp (-ch * D.b - s) ≤ Ch * Real.exp (-s) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_nonneg hch hb])) hCh
  refine ⟨hJ.1.trans ?_, fun _ r' hr' i l he => (hJ.2 r' hr' i l he).trans ?_⟩
  · simpa only [neg_mul] using relax (vh * diameter (blockLabel g ∘ I))
  · simpa only [neg_mul] using relax (vh * l)

end
end SigmaModel.ModifiedPairMoments


