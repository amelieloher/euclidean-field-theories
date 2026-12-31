module

public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Geometry

/-! SmoothSinglesAgreement, the old singleton part of small-support agreement
(L2008–L2010, L2112). -/

public section

noncomputable section

namespace SigmaModel
namespace SmoothSinglesAgreement

open Bg.Polymer
open scoped Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private def oldLabel (p : G' × Finset G') : StepLabel G G' :=
  .term .smooth p.1 p.2 0

private def oldTuple (p : G' × Finset G') : Tuple (Finset (StepLabel G G')) :=
  ⟨0, fun _ => {oldLabel p}⟩

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem oldTuple_inj :
    Function.Injective (oldTuple (G := G) (G' := G')) := by
  intro p q h
  have hpq : ({oldLabel p} : Finset (StepLabel G G')) = {oldLabel q} := by
    cases p
    cases q
    simp only [oldTuple, Sigma.mk.inj_iff] at h
    exact congrFun (eq_of_heq h.2) 0
  simpa [oldLabel, Prod.ext_iff] using hpq

private theorem old_valid (X : StepOn 𝕜 n G G') (p : G' × Finset G') :
    X.ValidSel {oldLabel p} := by
  constructor <;> simp [oldLabel]
  intros
  aesop

private theorem old_base (X : StepOn 𝕜 n G G') (p : G' × Finset G') :
    X.selections.IsBase {oldLabel p} := by
  refine ⟨?_, old_valid X p, ?_⟩
  · rw [connected, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨oldLabel p, by simp⟩, fun b => ?_⟩
    have hb : b = ⟨oldLabel p, by simp⟩ := Subtype.ext (by simpa using b.property)
    rw [hb]
  · simp [Selections.outsOf, StepOn.selections, oldLabel, StepLabel.outs]

private theorem old_summand (X : StepOn 𝕜 n G G') (Y : G') (P : Finset G')
    (E : Finset (EdgeOf G')) (V : Config G' n) (p : G' × Finset G') :
    X.selections.smoothSummand X.T'
      (fun c => ∃ o Q, c = ⟨0, fun _ => {StepLabel.term .smooth o Q 0}⟩)
      Y P E (oldTuple (G := G) p) V =
      if X.supp (oldLabel p) = P ∧ X.T'.bondsIn (X.supp (oldLabel p)) = E then
        (X.anchor (oldLabel p) Y : 𝕜) * X.selections.weight {oldLabel p} V
      else 0 := by
  have hb : ∀ i, X.selections.IsBase ((oldTuple (G := G) p).2 i) :=
    fun _ => old_base X p
  have hsel : ∃ o Q, oldTuple (G := G) p =
      ⟨0, fun _ => {StepLabel.term .smooth o Q 0}⟩ := ⟨p.1, p.2, rfl⟩
  have hs : X.selections.tupleSupp (oldTuple (G := G) p) = X.supp (oldLabel p) := by
    change (Finset.univ : Finset (Fin 1)).biUnion
      (fun _ => X.selections.support {oldLabel p}) = _
    simp [Selections.support, supportUnion, StepOn.selections]
  have hg : X.selections.tupleGraphOf X.T' (oldTuple (G := G) p) =
      X.T'.bondsIn (X.supp (oldLabel p)) := by
    change (Finset.univ : Finset (Fin 1)).biUnion
      (fun _ => X.selections.graph X.T' {oldLabel p}) = _
    simp [Selections.graph, StepOn.selections]
  have ha : X.selections.tupleAnchor (oldTuple (G := G) p) Y = X.anchor (oldLabel p) Y := by
    change (∑ _ : Fin 1, ∑ l ∈ ({oldLabel p} : Finset (StepLabel G G')),
      X.anchor l Y) / ∑ _ : Fin 1, (({oldLabel p} : Finset (StepLabel G G')).card : ℝ) = _
    simp
  have hw : X.selections.tupleWeight (oldTuple (G := G) p) V =
      X.selections.weight {oldLabel p} V := by
    have hone (A : SimpleGraph (Fin 1)) : ursell A = 1 := by
      have hA : A = ⊥ := by
        apply SimpleGraph.ext
        funext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        simp
      rw [hA]
      simp [ursell, SimpleGraph.edgeFinset, Fin.eq_zero, Relation.ReflTransGen.refl]
    have hu : ursell (tupleGraph X.selections.support (oldTuple (G := G) p)) = 1 := hone _
    change (((((1 : ℕ).factorial : ℝ)⁻¹ *
      ursell (tupleGraph X.selections.support (oldTuple (G := G) p))) : ℝ) : 𝕜) *
      (∏ _ : Fin 1, X.selections.weight {oldLabel p} V) = _
    rw [hu]
    simp
  simp [Selections.smoothSummand, hs, hg, ha, hw, hb, hsel]

private theorem old_sum (X : StepOn 𝕜 n G G') (Y : G') (P : Finset G')
    (E : Finset (EdgeOf G')) (V : Config G' n)
    (hV : ∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u') :
    X.smoothSingles Y P E V =
      -∑' p : {p : G' × Finset G' // X.supp (oldLabel p) = P},
        if X.T'.bondsIn P = E then
          (X.anchor (oldLabel p.val) Y : 𝕜) * X.selections.weight {oldLabel p.val} V
        else 0 := by
  unfold StepOn.smoothSingles Selections.smoothPart
  rw [ite_eq_left hV]
  let f := X.selections.smoothSummand X.T'
    (fun c => ∃ o Q, c = ⟨0, fun _ => {StepLabel.term .smooth o Q 0}⟩) Y P E
  let i : {p : G' × Finset G' // X.supp (oldLabel p) = P} →
      Tuple (Finset (StepLabel G G')) := fun p => oldTuple p.val
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (oldTuple_inj h)
  have hr : Function.support (fun c => f c V) ⊆ Set.range i := by
    intro c hc
    have hs : (∃ o Q, c = ⟨0, fun _ => {StepLabel.term .smooth o Q 0}⟩) ∧
        X.selections.tupleSupp c = P := by
      by_contra hn
      apply hc
      unfold f Selections.smoothSummand
      dsimp only
      exact ite_eq_right (fun h => hn ⟨h.2.1, h.2.2.1⟩)
    obtain ⟨⟨o, Q, rfl⟩, hp⟩ := hs
    refine ⟨⟨(o, Q), ?_⟩, rfl⟩
    simpa [Selections.tupleSupp, tupleSupport, Selections.support, supportUnion,
      StepOn.selections, oldLabel] using hp
  change -(∑' c, f c V) = _
  rw [← hi.tsum_eq hr]
  congr 1
  apply tsum_congr
  intro p
  change f (oldTuple p.val) V = _
  rw [show f (oldTuple p.val) V = _ from old_summand X Y P E V p.val]
  rw [p.property]
  simp

private def projPair (T : Periods G') (p : Lattice × Finset Lattice) :
    G' × Finset G' := (T.proj p.1, p.2.image T.proj)

private theorem proj_old (T : Periods G) (T' : Periods G')
    (p : Lattice × Finset Lattice) :
    projLabel T T' (oldLabel p) = oldLabel (projPair T' p) := rfl

private theorem old_of_proj (T : Periods G) (T' : Periods G')
    {l : StepLabel Lattice Lattice} {p : G' × Finset G'}
    (h : projLabel T T' l = oldLabel p) :
    ∃ q : Lattice × Finset Lattice, l = oldLabel q := by
  cases l <;> simp [projLabel, StepLabel.map, oldLabel] at h
  case term κ o P r =>
    obtain ⟨rfl, -, -, rfl⟩ := h
    exact ⟨(o, P), rfl⟩

private theorem pair_mem_supp (X : StepOn 𝕜 n G G') (p : G' × Finset G') :
    p.1 ∈ X.supp (oldLabel p) ∧ p.2 ⊆ X.supp (oldLabel p) := by
  have hs : X.place (oldLabel p) ⊆ X.supp (oldLabel p) := by
    rw [StepOn.supp]
    apply subset_wide_nonneg
    simp [oldLabel, StepLabel.IsMark]
    positivity
  have hplace : X.place (oldLabel p) = insert p.1 p.2 := by
    simp [StepOn.place, oldLabel]
  rw [hplace] at hs
  exact ⟨hs (Finset.mem_insert_self _ _), fun _ h => hs (Finset.mem_insert_of_mem h)⟩

private theorem projPair_inj_on (B : StepOn 𝕜 n Lattice Lattice)
    (T' : Periods G') {w : ℝ} (hw : 0 < w) (hT : T'.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) :
    Set.InjOn (projPair T') {p | B.supp (oldLabel p) = P} := by
  intro p hp q hq he
  have hps : p.1 ∈ P ∧ p.2 ⊆ P := hp ▸ pair_mem_supp B p
  have hqs : q.1 ∈ P ∧ q.2 ⊆ P := hq ▸ pair_mem_supp B q
  have hi := T'.proj_injOn_small hw hT hP
  exact Prod.ext (hi hps.1 hqs.1 (congrArg Prod.fst he))
    ((Finset.image_eq_image_iff_of_injOn hi hps.2 hqs.2).mp (congrArg Prod.snd he))

private structure OldGeometry (X : StepOn 𝕜 n G G')
    (B : StepOn 𝕜 n Lattice Lattice) (w : ℝ) : Prop where
  forward : ∀ p : Lattice × Finset Lattice, IsSmallSet w (B.supp (oldLabel p)) →
    X.supp (oldLabel (projPair X.T' p)) = (B.supp (oldLabel p)).image X.T'.proj ∧
    ∀ o ∈ B.supp (oldLabel p),
      X.anchor (oldLabel (projPair X.T' p)) (X.T'.proj o) = B.anchor (oldLabel p) o
  backward : ∀ (P : Finset Lattice) (p : G' × Finset G'), IsSmallSet w P →
    X.supp (oldLabel p) = P.image X.T'.proj →
      ∃ q : Lattice × Finset Lattice, B.supp (oldLabel q) = P ∧ projPair X.T' q = p

private theorem restrict_geometry (X : StepOn 𝕜 n G G')
    (B : StepOn 𝕜 n Lattice Lattice) (w : ℝ)
    (hf : ∀ C : Finset (StepLabel Lattice Lattice), IsSmallSet w (supportUnion B.supp C) →
      B.ValidSel C → X.ValidSel (C.image (projLabel X.T X.T')) ∧
      Set.InjOn (projLabel X.T X.T') C ∧
      (∀ l ∈ C, X.supp (projLabel X.T X.T' l) = (B.supp l).image X.T'.proj ∧
        ∀ o ∈ supportUnion B.supp C,
          X.anchor (projLabel X.T X.T' l) (X.T'.proj o) = B.anchor l o))
    (hb : ∀ (P : Finset Lattice) (C : Finset (StepLabel G G')), IsSmallSet w P →
      X.ValidSel C → supportUnion X.supp C = P.image X.T'.proj →
        ∃ C₀, B.ValidSel C₀ ∧ C₀.image (projLabel X.T X.T') = C ∧
          supportUnion B.supp C₀ = P) : OldGeometry X B w := by
  constructor
  · intro p hp
    have h := (hf {oldLabel p} (by simpa [supportUnion] using hp) (old_valid B p)).2.2
    simpa [supportUnion, proj_old] using h (oldLabel p) (by simp)
  · intro P p hp hP
    obtain ⟨C, hC, him, hs⟩ := hb P {oldLabel p} hp (old_valid X p)
      (by simpa [supportUnion] using hP)
    have hm : oldLabel p ∈ C.image (projLabel X.T X.T') := by rw [him]; simp
    obtain ⟨l, hl, hproj⟩ := Finset.mem_image.mp hm
    obtain ⟨q, rfl⟩ := old_of_proj X.T X.T' hproj
    have hi := (hf C (by rwa [hs]) hC).2.1
    have he : C = {oldLabel q} := by
      ext l
      constructor
      · intro hm
        have h := Finset.mem_image_of_mem (projLabel X.T X.T') hm
        rw [him, Finset.mem_singleton] at h
        exact Finset.mem_singleton.mpr (hi hm hl (h.trans hproj.symm))
      · intro hm
        rwa [Finset.mem_singleton.mp hm]
    refine ⟨q, ?_, ?_⟩
    · simpa [he, supportUnion] using hs
    · rw [proj_old] at hproj
      simpa [oldLabel, Prod.ext_iff] using hproj

private def OldIntegrals (X : StepOn 𝕜 n G G')
    (B : StepOn 𝕜 n Lattice Lattice) (w : ℝ) : Prop :=
  ∀ p : Lattice × Finset Lattice, IsSmallSet w (B.supp (oldLabel p)) →
    ∀ V : Config G' n, X.selections.weight {oldLabel (projPair X.T' p)} V =
      B.selections.weight {oldLabel p} (fun y => V (X.T'.proj y))

private theorem restrict_integral (X : StepOn 𝕜 n G G')
    (B : StepOn 𝕜 n Lattice Lattice) (w : ℝ)
    (h : ∀ C : Finset (StepLabel Lattice Lattice), IsSmallSet w (supportUnion B.supp C) →
      B.ValidSel C → ∀ V : Config G' n,
      X.selections.weight (C.image (projLabel X.T X.T')) V =
        B.selections.weight C fun y => V (X.T'.proj y)) : OldIntegrals X B w := by
  intro p hp V
  simpa [proj_old] using
    h {oldLabel p} (by simpa [supportUnion] using hp) (old_valid B p) V

private theorem graph_test (T : Periods G') {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) {E : Finset (EdgeOf Lattice)}
    (hE : Periods.plane.sites E ⊆ P) :
    T.bondsIn (P.image T.proj) = E.image T.projEdge ↔ Periods.plane.bondsIn P = E := by
  rw [← T.bondsIn_image_small hw hT hP]
  apply Finset.image_eq_image_iff_of_injOn (s := P ×ˢ (Finset.univ : Finset (Fin 2)))
  · intro e he f hf
    exact T.projEdge_injOn_small (by linarith) hT hP
      (Finset.mem_product.mp he).1 (Finset.mem_product.mp hf).1
  · intro e he
    simp only [Periods.bondsIn, Finset.mem_filter] at he
    exact he.1
  · intro e he
    exact Finset.mem_product.mpr ⟨hE (by
      simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨e, he, rfl⟩),
        Finset.mem_univ _⟩

private theorem singleton_agreement (X : StepOn 𝕜 n G G')
    (B : StepOn 𝕜 n Lattice Lattice) {w : ℝ}
    (hg : OldGeometry X B w) (hi : OldIntegrals X B w)
    (hw : 2 < w) (hT : X.T'.Long w) (hB : B.T' = Periods.plane) (hu : X.u' = B.u') :
    (⟨0, B.smoothSingles, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w X.smoothSingles 0 := by
  intro P E hP hE V
  refine ⟨fun o ho => ?_, rfl⟩
  change X.smoothSingles (X.T'.proj o) (P.image X.T'.proj) (E.image X.T'.projEdge) V =
    B.smoothSingles o P E (fun y => V (X.T'.proj y))
  have hguard : (∀ f ∈ E.image X.T'.projEdge, ‖X.T'.diff V f‖ < 4 * X.u') ↔
      (∀ f ∈ E, ‖B.T'.diff (fun y => V (X.T'.proj y)) f‖ < 4 * B.u') := by
    rw [hB, ← hu, Finset.forall_mem_image]
    simp only [Periods.diff_periodic]
  by_cases hV : ∀ f ∈ E.image X.T'.projEdge, ‖X.T'.diff V f‖ < 4 * X.u'
  · rw [old_sum X _ _ _ _ hV, old_sum B _ _ _ _ (hguard.mp hV)]
    let i : {p : Lattice × Finset Lattice // B.supp (oldLabel p) = P} →
        {p : G' × Finset G' // X.supp (oldLabel p) = P.image X.T'.proj} :=
      fun p => ⟨projPair X.T' p.val, (hg.forward p.val (by rwa [p.property])).1.trans
        (congrArg (Finset.image X.T'.proj) p.property)⟩
    have hinj : Function.Injective i := fun a b h => Subtype.ext
      (projPair_inj_on B X.T' (by linarith) hT hP a.property b.property
        (congrArg Subtype.val h))
    have hsurj : Function.Surjective i := by
      intro p
      obtain ⟨q, hq, he⟩ := hg.backward P p.val hP p.property
      exact ⟨⟨q, hq⟩, Subtype.ext he⟩
    let e := Equiv.ofBijective i ⟨hinj, hsurj⟩
    rw [← e.tsum_eq]
    congr 1
    apply tsum_congr
    intro p
    have hs : IsSmallSet w (B.supp (oldLabel p.val)) := by rwa [p.property]
    have ha := (hg.forward p.val hs).2 o (by rwa [p.property])
    have hI := hi p.val hs V
    change (if X.T'.bondsIn (P.image X.T'.proj) = E.image X.T'.projEdge then
      (X.anchor (oldLabel (projPair X.T' p.val)) (X.T'.proj o) : 𝕜) *
        X.selections.weight {oldLabel (projPair X.T' p.val)} V else 0) = _
    rw [ha, hI, hB]
    simp only [graph_test X.T' hw hT hP hE]
    split_ifs <;> rfl
  · have hV₀ := mt hguard.mpr hV
    simp only [StepOn.smoothSingles, Selections.smoothPart, ite_eq_right hV, ite_eq_right hV₀]

private theorem folded_of_over {X₀ : StepData} {D : BulkPart 𝕜 n}
    {X : StepOn 𝕜 n G G'} {r : ℕ} {K δ κ w : ℝ} (hO : X.IsOver X₀ D r K δ κ w true) :
    X.IsFolded (X₀.onPlane D) w := by
  refine ⟨hO.data.symm, ⟨rfl, rfl⟩, hO.long, ?_⟩
  change D.Agrees X.T (X.g.side * w) X.F X.K
  have hs := congrArg (fun A : StepData => A.g.side) hO.data
  change X.g.side = X₀.g.side at hs
  rw [hs]
  exact hO.agrees

private theorem regular_plane_of_over {X₀ : StepData} {D : BulkPart 𝕜 n}
    {X : StepOn 𝕜 n G G'} {r : ℕ} {K δ κ w : ℝ} (hO : X.IsOver X₀ D r K δ κ w true) :
    (X₀.onPlane D).IsRegular r K δ κ true := by
  obtain ⟨_, hD, _, _, hw, _⟩ := hO
  exact (StepData.isOver_plane hD hw).regular

private theorem geometry_forBulk (hg : TorusSelectionGeometry.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun _ _ _ _ _ w X₀ D X =>
      OldGeometry X (X₀.onPlane D) w := by
  refine Uniformly.mono (by omega) (hg n Cl hn hCl) ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨hf, hb⟩ := h 𝕜 G G' X r δ κ hO.data hO.regular (X₀.onPlane D) w
    (regular_plane_of_over hO) (folded_of_over hO)
  exact restrict_geometry X (X₀.onPlane D) w hf hb

private theorem integrals_forBulk (hi : TorusSelectionIntegral.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun _ _ _ _ _ w X₀ D X =>
      OldIntegrals X (X₀.onPlane D) w := by
  refine Uniformly.mono (by omega) (hi n Cl hn hCl) ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO
  exact restrict_integral X (X₀.onPlane D) w
    (h 𝕜 G G' X r δ κ hO.data hO.regular (X₀.onPlane D) w
      (regular_plane_of_over hO) (folded_of_over hO))

private theorem M'_pos {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (hX : X.IsRegular Cl n L σ a W Kc P H k) (hn : 3 ≤ n)
    (hL : 1 ≤ L) (hH : 2 ≤ H) : 1 ≤ X.M' := by
  rw [hX.scaleM.2, stepM]
  have hg : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hnn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hnn) hl) (by positivity)
  have hhk : 2 ≤ stepH n L H (k - 1) := by
    unfold stepH
    linarith [mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (k - 1))]
  exact Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by linarith)) _)

theorem proof_of (hg : TorusSelectionGeometry.Stmt) (hi : TorusSelectionIntegral.Stmt) :
    SmoothSinglesAgreement.Stmt := by
  intro n Cl hn hCl
  have h := ForBulk.and (by omega) (geometry_forBulk hg n Cl hn hCl)
    (integrals_forBulk hi n Cl hn hCl)
    (by unfold BulkMono; intros; assumption) (by unfold BulkMono; intros; assumption)
  obtain ⟨m, L₀, P₀, h⟩ := h
  refine ⟨m, max L₀ 1, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max K 3, hK.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨max H₀ 2, fun H hH k hk X₀ hX 𝕜 _ G G' _ _ D X r δ κ w hO => ?_⟩
  obtain ⟨hG, hI⟩ := h H ((le_max_left _ _).trans hH) k hk X₀ hX
    𝕜 G G' D X r δ κ w (hO.mono (le_max_left _ _))
  have hM : (1 : ℝ) ≤ X₀.M' := by
    exact_mod_cast M'_pos hX hn ((le_max_right _ _).trans hL) ((le_max_right _ _).trans hH)
  have hw : 2 < w := by
    have hm := mul_le_mul (le_max_right K 3) hM (by norm_num) (by positivity)
    linarith [hO.scale]
  exact singleton_agreement X (X₀.onPlane D) hG hI hw hO.long rfl
    (congrArg StepData.u' hO.data)

end SmoothSinglesAgreement
end SigmaModel
