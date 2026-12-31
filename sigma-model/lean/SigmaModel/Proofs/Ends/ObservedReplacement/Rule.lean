module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Cutoffs
public import SigmaModel.Proofs.Ends.ObservedReplacement.Map
public import SigmaModel.Defs.Ends.Construction
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture

/-!
# The rule of one square with observations (P2:L1708–1722, L1750–1753)

Marks are Haar rotations at the sites of the square and at the touched observations. The density
is the weight of the two fine fields times the observation weights of the touched blocks.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g : Grid} {y : g.X} {r D : ℕ}

/-- The touched observations. -/
def obsSet (g : Grid) (y : g.X) (r : ℕ) : Finset g.Y := (ball y r).image g.index

/-- One rotation at every site of the square and at every touched observation. -/
abbrev Mark (g : Grid) (y : g.X) (r : ℕ) := (ball y r → G) × (obsSet g y r → G)

/-- The site rotations, trivial off the square. -/
def extA (O : Mark g y r) (x : g.X) : G := if h : x ∈ ball y r then O.1 ⟨x, h⟩ else 1

/-- The observation rotations, trivial on untouched observations. -/
def extB (O : Mark g y r) (Y : g.Y) : G :=
  if h : Y ∈ obsSet g y r then O.2 ⟨Y, h⟩ else 1

theorem extA_in (O : Mark g y r) {x : g.X} (h : x ∈ ball y r) : extA O x = O.1 ⟨x, h⟩ :=
  dite_eq_left h

theorem extA_out (O : Mark g y r) {x : g.X} (h : x ∉ ball y r) : extA O x = 1 := dite_eq_right h

theorem extB_in (O : Mark g y r) {Y : g.Y} (h : Y ∈ obsSet g y r) : extB O Y = O.2 ⟨Y, h⟩ :=
  dite_eq_left h

theorem extB_out (O : Mark g y r) {Y : g.Y} (h : Y ∉ obsSet g y r) : extB O Y = 1 :=
  dite_eq_right h

theorem continuous_extA (x : g.X) : Continuous fun O : Mark g y r => extA O x := by
  by_cases h : x ∈ ball y r
  · simp only [extA_in _ h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [extA_out _ h]
    exact continuous_const

theorem continuous_extB (Y : g.Y) : Continuous fun O : Mark g y r => extB O Y := by
  by_cases h : Y ∈ obsSet g y r
  · simp only [extB_in _ h]
    exact (continuous_apply _).comp continuous_snd
  · simp only [extB_out _ h]
    exact continuous_const

theorem index_mem_obsSet {x : g.X} (h : x ∈ ball y r) : g.index x ∈ obsSet g y r :=
  Finset.mem_image_of_mem _ h

theorem extA_of_not_mem {x : g.X} (O : Mark g y r) (h : g.index x ∉ obsSet g y r) :
    extA O x = 1 :=
  extA_out O fun hx => h (index_mem_obsSet hx)

/-- The product Haar law of the marks. -/
def marks (g : Grid) (y : g.X) (r : ℕ) : Measure (Mark g y r) :=
  (Measure.pi fun _ => haar).prod (Measure.pi fun _ => haar)

theorem prob_marks : IsProbabilityMeasure (marks g y r) := by
  unfold marks
  infer_instance

theorem borel_marks : BorelSpace (Mark g y r) := by
  have h1 : BorelSpace (ball y r → G) := Pi.borelSpace
  have h2 : BorelSpace (obsSet g y r → G) := Pi.borelSpace
  exact Prod.borelSpace

/-! ### The density -/

variable (φ : ℝ → ℝ)

/-- The observation weight of one touched block. -/
def obsWeightAt (q q' : Config g.X 3) (Y : g.Y) (h : G) : ℝ :=
  phi (g.mean φ q Y) (g.mean φ q' Y) h

/-- The density of the marks. -/
def failFn (w : Config (g.X ⊕ g.X) 3 → ℝ)
    (z : (Config g.X 3 × Config g.Y 3) × Mark g y r) : ℝ :=
  w (joinState (z.1.1, fineRot (extA z.2) z.1.1)) *
    ∏ Y : obsSet g y r, obsWeightAt φ z.1.1 (fineRot (extA z.2) z.1.1) Y.val (z.2.2 Y)

open Classical in
/-- The rule of one square. -/
def rule (y : g.X) (r D : ℕ) (w : Config (g.X ⊕ g.X) 3 → ℝ) :
    MoveRule g.X g.Y g.Y g.index id 3 where
  Mark := Mark g y r
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := marks g y r
  kind _ := .replacement
  centre := g.index y
  moving := obsSet g y r
  patch := ball (g.index y) D
  pass _ := 1
  fail z := failFn φ w z
  fineMap O := fineRot (extA O)
  fibreMap O := obsRot φ (extA O) (extB O)
  path O t s := if t = 1 then jointRot φ (extA O) (extB O) s else s

theorem rule_map (w : Config (g.X ⊕ g.X) 3 → ℝ) (O : Mark g y r) :
    (rule φ y r D w).map O = jointRot φ (extA O) (extB O) := rfl

theorem continuous_weight {w : Config (g.X ⊕ g.X) 3 → ℝ} {C : ℝ} (h : smoothBound w 0 C) :
    Continuous w := by
  have h1 : ∀ z : Config (g.X ⊕ g.X) 3, (fun x => (z x : E)) ∈
      ambientChart (Set.univ : Set (Config (g.X ⊕ g.X) 3)) := fun z =>
    ⟨fun x => ne_zero_of_mem_unit_sphere (z x), trivial⟩
  have h2 := h.1.continuousOn.comp_continuous
    (f := fun z : Config (g.X ⊕ g.X) 3 => fun x => (z x : E))
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)) h1
  convert h2 using 1
  funext z
  have hn : ∀ x, (z x : E) ≠ 0 := fun x => ne_zero_of_mem_unit_sphere (z x)
  simp only [Function.comp, normalizedExtension, hn, ne_eq, not_false_eq_true, implies_true,
    dite_true]
  congr 1
  funext x
  apply Subtype.ext
  change (z x : E) = ‖(z x : E)‖⁻¹ • (z x : E)
  rw [norm_eq_of_mem_sphere, inv_one, one_smul]

theorem continuous_fine_mark : Continuous fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r =>
    fineRot (extA z.2) z.1.1 :=
  continuous_fineRot (fun x => (continuous_extA x).comp continuous_snd)
    (continuous_fst.comp continuous_fst)

theorem continuous_join :
    Continuous fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r =>
      (joinState (z.1.1, fineRot (extA z.2) z.1.1) : Config (g.X ⊕ g.X) 3) := by
  refine continuous_pi fun x => ?_
  rcases x with x | x
  · exact (continuous_apply x).comp (continuous_fst.comp continuous_fst)
  · exact (continuous_apply x).comp continuous_fine_mark

theorem continuous_phi_comp {Z : Type*} [TopologicalSpace Z] {m m' : Z → E} {h : Z → G}
    (hm : Continuous m) (hm' : Continuous m') (hh : Continuous h) :
    Continuous fun z => phi (m z) (m' z) (h z) :=
  Continuous.comp (g := fun z : (E × E) × G => phi z.1.1 z.1.2 z.2)
    (f := fun z => ((m z, m' z), h z)) continuous_phi ((hm.prodMk hm').prodMk hh)

theorem continuous_obsFactor (Y : obsSet g y r) :
    Continuous fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r =>
      obsWeightAt φ z.1.1 (fineRot (extA z.2) z.1.1) Y.val (z.2.2 Y) :=
  continuous_phi_comp
    (Continuous.comp (g := fun q : Config g.X 3 => g.mean φ q Y.val)
      (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r => z.1.1)
      (continuous_mean φ Y.val) (continuous_fst.comp continuous_fst))
    (Continuous.comp (g := fun q : Config g.X 3 => g.mean φ q Y.val)
      (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r => fineRot (extA z.2) z.1.1)
      (continuous_mean φ Y.val) continuous_fine_mark)
    ((continuous_apply Y).comp (continuous_snd.comp continuous_snd))

theorem continuous_failFn {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : Continuous w) :
    Continuous (failFn (y := y) (r := r) φ w) :=
  Continuous.mul
    (Continuous.comp (g := w)
      (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r =>
        (joinState (z.1.1, fineRot (extA z.2) z.1.1) : Config (g.X ⊕ g.X) 3))
      hw continuous_join)
    (continuous_finsetProd Finset.univ fun Y _ => continuous_obsFactor φ Y)

theorem failFn_nonneg {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z)
    (z : (Config g.X 3 × Config g.Y 3) × Mark g y r) : 0 ≤ failFn φ w z :=
  mul_nonneg (hw _) (Finset.prod_nonneg fun _ _ => phi_nonneg _ _ _)

/-! ### The selector -/

theorem continuous_map_mark : Continuous fun z : Mark g y r × (Config g.X 3 × Config g.Y 3) =>
    jointRot φ (extA z.1) (extB z.1) z.2 :=
  continuous_jointRot φ (fun x => (continuous_extA x).comp continuous_fst)
    (fun Y => (continuous_extB Y).comp continuous_fst) continuous_snd

theorem continuous_symm_mark :
    Continuous fun z : Mark g y r × (Config g.X 3 × Config g.Y 3) =>
      (jointRot φ (extA z.1) (extB z.1)).symm z.2 :=
  continuous_jointRot_symm φ (fun x => (continuous_extA x).comp continuous_fst)
    (fun Y => (continuous_extB Y).comp continuous_fst) continuous_snd

theorem rule_regular (w : Config (g.X ⊕ g.X) 3 → ℝ) : (rule φ y r D w).MarkRegular := by
  refine ⟨?_, continuous_symm_mark φ, fun O _ => ?_⟩
  · change CompactSpace (Mark g y r)
    infer_instance
  · refine ⟨fun x => iso (extA O x), fun x => iso_det _, fun q x => rfl, fun s => ⟨?_, ?_⟩⟩
    · exact ite_eq_right (zero_ne_one)
    · exact ite_eq_left rfl

theorem measurable_map_mark :
    Measurable fun z : Mark g y r × (Config g.X 3 × Config g.Y 3) =>
      jointRot φ (extA z.1) (extB z.1) z.2 := by
  have hb : BorelSpace (Mark g y r) := borel_marks
  exact (continuous_map_mark φ).measurable

theorem measurable_symm_mark :
    Measurable fun z : Mark g y r × (Config g.X 3 × Config g.Y 3) =>
      (jointRot φ (extA z.1) (extB z.1)).symm z.2 := by
  have hb : BorelSpace (Mark g y r) := borel_marks
  exact (continuous_symm_mark φ).measurable

theorem measurable_failFn {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : Continuous w) :
    Measurable (failFn (y := y) (r := r) φ w) := by
  have hb : BorelSpace (Mark g y r) := borel_marks
  exact (continuous_failFn φ hw).measurable

theorem measurable_path_mark :
    Measurable fun z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) =>
      if z.2.1 = 1 then jointRot φ (extA z.1) (extB z.1) z.2.2 else z.2.2 := by
  have h2 : Measurable fun z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) => z.2.2 :=
    measurable_snd.comp measurable_snd
  have h3 : Measurable fun z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have h4 : MeasurableSet {z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) | z.2.1 = 1} :=
    h3 (measurableSet_singleton 1)
  have h5 : Measurable fun z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) => (z.1, z.2.2) :=
    measurable_fst.prodMk h2
  have h6 := Measurable.comp (g := fun z : Mark g y r × (Config g.X 3 × Config g.Y 3) =>
    jointRot φ (extA z.1) (extB z.1) z.2)
    (f := fun z : Mark g y r × ℝ × (Config g.X 3 × Config g.Y 3) => (z.1, z.2.2))
    (measurable_map_mark φ) h5
  exact Measurable.ite h4 h6 h2

theorem rule_selector {w : Config (g.X ⊕ g.X) 3 → ℝ} (h0 : ∀ z, 0 ≤ w z) {C : ℝ}
    (hw : smoothBound w 0 C) : (rule φ y r D w).IsSelector := by
  unfold MoveRule.IsSelector
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prob_marks
  · exact borel_marks
  · exact rule_regular φ w
  · exact measurable_failFn φ (continuous_weight hw)
  · exact measurable_map_mark φ
  · exact measurable_symm_mark φ
  · exact measurable_path_mark φ
  · exact failFn_nonneg φ h0

/-! ### Geometry -/

theorem obsSet_card : (obsSet g y r).card ≤ (2 * r + 1) ^ 2 := by
  refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
  simp [sq]

theorem self_mem_ball (y : g.X) (r : ℕ) : y ∈ ball y r :=
  (CompactPass.mem_ball_iff y y r).mpr (by simp [siteMaxDist])

theorem ball_mono {N : ℕ} [NeZero N] {y x : Site N N} {r D : ℕ} (h : r ≤ D) (hx : x ∈ ball y r) :
    x ∈ ball y D :=
  (CompactPass.mem_ball_iff _ _ _).mpr (((CompactPass.mem_ball_iff _ _ _).mp hx).trans h)

/-- The block of a site of a square lies in the square of blocks with the same radius. -/
theorem index_mem_ball (hg : g.Legal) {x y : g.X} {r : ℕ} (h : x ∈ ball y r) :
    g.index x ∈ ball (g.index y) r := by
  rw [CompactPass.mem_ball_iff] at h ⊢
  have key : ∀ z : g.X, siteDist (g.index y) (g.index z) ≤ siteDist y z := fun z =>
    CompactMinimumComparison.index_dist_le g hg y z
  have h1 := key (x.1, y.2)
  have h2 := key (y.1, x.2)
  have e1 : g.index (x.1, y.2) = ((g.index x).1, (g.index y).2) := rfl
  have e2 : g.index (y.1, x.2) = ((g.index y).1, (g.index x).2) := rfl
  rw [e1] at h1
  rw [e2] at h2
  simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero, zero_add]
    at h1 h2
  unfold siteMaxDist at h ⊢
  omega

theorem obsSet_subset (hg : g.Legal) : obsSet g y r ⊆ ball (g.index y) r := by
  intro Y hY
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
  exact index_mem_ball hg hx

theorem rule_local (hg : g.Legal) {w : Config (g.X ⊕ g.X) 3 → ℝ} {B : ℕ → ℝ}
    (hw : SquareWeight w y r D B) (hrD : r ≤ D) : (rule φ y r D w).Local := by
  have hsub : obsSet g y r ⊆ ball (g.index y) D :=
    (obsSet_subset hg).trans fun _ hx => ball_mono hrD hx
  refine ⟨hsub, fun s O x hx => ?_, fun s O Y hY => ?_, fun s s' h1 h2 => ?_⟩
  · change turnSpin (extA O x) (s.1 x) = s.1 x
    rw [extA_of_not_mem O hx, turnSpin_one]
  · exact obsRot_eq_self φ (fun x hx => extA_of_not_mem O (hx ▸ hY)) (extB_out O hY) _ _
  have h1 : ∀ x, g.index x ∈ ball (g.index y) D → s.1 x = s'.1 x := h1
  have h2 : ∀ Y, Y ∈ ball (g.index y) D → s.2 Y = s'.2 Y := h2
  have hmean : ∀ Y ∈ obsSet g y r, g.mean φ s.1 Y = g.mean φ s'.1 Y := fun Y hY =>
    mean_block φ fun x hx => h1 x (hx ▸ hsub hY)
  have hmean' : ∀ (O : Mark g y r), ∀ Y ∈ obsSet g y r,
      g.mean φ (fineRot (extA O) s.1) Y = g.mean φ (fineRot (extA O) s'.1) Y := fun O Y hY =>
    mean_fineRot_block φ (fun _ _ => rfl) fun x hx => h1 x (hx ▸ hsub hY)
  have hfine : ∀ (O : Mark g y r) (x : g.X), g.index x ∈ ball (g.index y) D →
      fineRot (extA O) s.1 x = fineRot (extA O) s'.1 x := fun O x hx => by
    rw [fineRot_apply, fineRot_apply, h1 x hx]
  refine ⟨rfl, fun O => ?_, fun O x hx => hfine O x (hsub hx), fun O Y hY => ?_⟩
  · change failFn φ w (s, O) = failFn φ w (s', O)
    unfold failFn
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun Y _ => ?_)
    · refine hw.2.1 _ _ (fun x hx => h1 x (index_mem_ball hg hx)) fun x hx => ?_
      exact hfine O x (index_mem_ball hg (ball_mono hrD hx))
    · unfold obsWeightAt
      rw [hmean _ Y.2, hmean' O _ Y.2]
  · change obsRot φ (extA O) (extB O) s.1 s.2 Y = obsRot φ (extA O) (extB O) s'.1 s'.2 Y
    rw [obsRot_apply, obsRot_apply, hmean Y hY, hmean' O Y hY, h2 Y (hsub hY)]

theorem rule_blocks (w : Config (g.X ⊕ g.X) 3 → ℝ) : (rule φ y r D w).BlockMaps := fun _ =>
  ⟨jointRot_blockwise φ _ _, jointRot_symm_blockwise φ _ _⟩

/-! ### Orthogonal covariance -/

/-- Conjugate all marks. -/
def conjMarks (a : E ≃ₗᵢ[ℝ] E) : Mark g y r ≃ₜ Mark g y r :=
  (Homeomorph.piCongrRight fun _ => conjHomeo a).prodCongr
    (Homeomorph.piCongrRight fun _ => conjHomeo a)

theorem measurePreserving_conjMarks (a : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (conjMarks (g := g) (y := y) (r := r) a) (marks g y r) (marks g y r) :=
  (measurePreserving_pi _ _ fun _ => measurePreserving_conj a).prod
    (measurePreserving_pi _ _ fun _ => measurePreserving_conj a)

theorem extA_conj (a : E ≃ₗᵢ[ℝ] E) (O : Mark g y r) :
    extA (conjMarks a O) = fun x => conj a (extA O x) := by
  funext x
  by_cases h : x ∈ ball y r
  · rw [extA_in _ h, extA_in _ h]
    rfl
  · rw [extA_out _ h, extA_out _ h, conj_one]

theorem extB_conj (a : E ≃ₗᵢ[ℝ] E) (O : Mark g y r) :
    extB (conjMarks a O) = fun Y => conj a (extB O Y) := by
  funext Y
  by_cases h : Y ∈ obsSet g y r
  · rw [extB_in _ h, extB_in _ h]
    rfl
  · rw [extB_out _ h, extB_out _ h, conj_one]

theorem failFn_conj {w : Config (g.X ⊕ g.X) 3 → ℝ}
    (hw : ∀ (a : E ≃ₗᵢ[ℝ] E) z, w (rotConfig a z) = w z) (a : E ≃ₗᵢ[ℝ] E)
    (s : Config g.X 3 × Config g.Y 3) (O : Mark g y r) :
    failFn φ w ((rotConfig a s.1, rotConfig a s.2), conjMarks a O) = failFn φ w (s, O) := by
  have h1 : fineRot (extA (conjMarks a O)) (rotConfig a s.1) =
      rotConfig a (fineRot (extA O) s.1) := by
    rw [extA_conj, fineRot_conj]
  unfold failFn
  dsimp only
  rw [h1]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun Y _ => ?_)
  · rw [← hw a (joinState (s.1, fineRot (extA O) s.1))]
    congr 1
    funext z
    rcases z with x | x <;> rfl
  · unfold obsWeightAt
    rw [mean_rotConfig, mean_rotConfig]
    exact phi_conj a _ _ _

theorem jointRot_conjMarks (a : E ≃ₗᵢ[ℝ] E) (s : Config g.X 3 × Config g.Y 3)
    (O : Mark g y r) :
    jointRot φ (extA (conjMarks a O)) (extB (conjMarks a O))
        (rotConfig a s.1, rotConfig a s.2) =
      (rotConfig a (jointRot φ (extA O) (extB O) s).1,
        rotConfig a (jointRot φ (extA O) (extB O) s).2) := by
  rw [extA_conj, extB_conj]
  exact jointRot_conj φ a _ _ s

theorem rule_equivariant {w : Config (g.X ⊕ g.X) 3 → ℝ}
    (hw : ∀ (a : E ≃ₗᵢ[ℝ] E) z, w (rotConfig a z) = w z) :
    (rule φ y r D w).RotationEquivariant := by
  intro a
  refine ⟨conjMarks a, measurePreserving_conjMarks a, fun s O => ⟨rfl, rfl, ?_, ?_⟩⟩
  · exact failFn_conj φ hw a s O
  · exact jointRot_conjMarks φ a s O

end

end SigmaModel.CompactObservedReplacement
