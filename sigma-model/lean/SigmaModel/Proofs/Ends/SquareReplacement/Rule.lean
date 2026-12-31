module

public import SigmaModel.Defs.Ends.Construction
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Compact
import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-! The Haar rule for one square in `CompactSquareReplacement` (P2:L1708–1722).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage

namespace SigmaModel.CompactSquareReplacement
noncomputable section
abbrev G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
scoped instance : MeasurableSpace G := borel G
scoped instance : BorelSpace G := ⟨rfl⟩
scoped instance : CompactSpace G := Bg.RotationGroupCompact.proof 3
scoped instance : ContinuousInv G :=
  ⟨by
    refine Continuous.subtype_mk (f := fun g : G => (g⁻¹).1) ?_ fun g => (g⁻¹).2
    have h : (fun g : G => (g⁻¹).1) = fun g : G => g.1.transpose := by
      funext g; exact rotation_inv_val g
    rw [h]
    exact continuous_subtype_val.matrix_transpose⟩
scoped instance : IsTopologicalGroup G where
  continuous_mul := (Submonoid.continuousMul _).continuous_mul
  continuous_inv := continuous_inv

theorem rotate_one (q : Sph 3) : rotate (1 : G) q = q := by
  apply Subtype.ext
  rw [rotate_val]
  change Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) (q : Amb 3) = q
  simp [Matrix.toLpLin_one]

def turn1 (g : G) : Sph 3 ≃ Sph 3 where
  toFun := rotate g
  invFun := rotate g⁻¹
  left_inv q := by rw [← rotate_mul, inv_mul_cancel, rotate_one]
  right_inv q := by rw [← rotate_mul, mul_inv_cancel, rotate_one]

theorem continuous_rot : Continuous fun z : G × Sph 3 => rotate z.1 z.2 := by
  apply Continuous.subtype_mk
  have h : (fun z : G × Sph 3 => (Matrix.toEuclideanLin z.1.1 (z.2 : Amb 3))) =
      fun z : G × Sph 3 =>
        (WithLp.toLp 2 (z.1.1.mulVec (WithLp.ofLp (z.2 : Amb 3))) : Amb 3) := by
    funext z; rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))

variable {R : ℕ} [NeZero R]

def turn (y : Site R R) (r : ℕ) (O : ball y r → G) : Config (Site R R) 3 ≃ Config (Site R R) 3 :=
  Equiv.piCongrRight fun x => if h : x ∈ ball y r then turn1 (O ⟨x, h⟩) else Equiv.refl _

omit [NeZero R] in
theorem turn_in {y : Site R R} {r : ℕ} (O : ball y r → G)
    (q : Config (Site R R) 3) {x : Site R R}
    (h : x ∈ ball y r) : turn y r O q x = rotate (O ⟨x, h⟩) (q x) := by
  simp [turn, h, turn1]

omit [NeZero R] in
theorem turn_out {y : Site R R} {r : ℕ} (O : ball y r → G)
    (q : Config (Site R R) 3) {x : Site R R}
    (h : x ∉ ball y r) : turn y r O q x = q x := by
  simp [turn, h]

omit [NeZero R] in
theorem turn_symm {y : Site R R} {r : ℕ} (O : ball y r → G) :
    (turn y r O).symm = turn y r (fun x => (O x)⁻¹) := by
  refine Equiv.ext fun q => funext fun x => ?_
  by_cases h : x ∈ ball y r
  · simp [turn, h, turn1]
  · simp [turn, h]

omit [NeZero R] in
theorem continuous_turn (y : Site R R) (r : ℕ) :
    Continuous fun z : (ball y r → G) × Config (Site R R) 3 => turn y r z.1 z.2 := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ ball y r
  · simp only [turn_in _ _ h]
    have h1 : Continuous fun z : (ball y r → G) × Config (Site R R) 3 => (z.1 ⟨x, h⟩, z.2 x) :=
      ((continuous_apply (⟨x, h⟩ : ball y r)).comp continuous_fst).prodMk
        ((continuous_apply x).comp continuous_snd)
    exact continuous_rot.comp h1
  · simp only [turn_out _ _ h]
    exact (continuous_apply x).comp continuous_snd

/-- Independent Haar marks on the square. -/
def marks (y : Site R R) (r : ℕ) : Measure (ball y r → G) :=
  Measure.pi fun _ => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

open Classical in
def jump (y : Site R R) (r : ℕ) (O : ball y r → G) (t : ℝ)
    (s : Config (Site R R) 3 × Config Empty 3) : Config (Site R R) 3 × Config Empty 3 :=
  if t = 1 then (turn y r O s.1, s.2) else s

def rule (y : Site R R) (r D : ℕ) (w : Config (Site R R ⊕ Site R R) 3 → ℝ) :
    MoveRule (Site R R) Empty (Site R R) id noObs 3 where
  Mark := ball y r → G
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := marks y r
  kind _ := .replacement
  centre := y
  moving := ball y r
  patch := ball y D
  pass _ := 1
  fail z := w (joinState (z.1.1, turn y r z.2 z.1.1))
  fineMap O := turn y r O
  fibreMap _ _ := Equiv.refl _
  path O t s := jump y r O t s

theorem continuous_weight {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {y : Site R R} {r D : ℕ}
    {B : ℕ → ℝ} (h : SquareWeight w y r D B) : Continuous w := by
  have h0 := (h.2.2.2 0).1.continuousOn
  have h1 : ∀ z : Config (Site R R ⊕ Site R R) 3, (fun x => (z x : Amb 3)) ∈
      ambientChart (Set.univ : Set (Config (Site R R ⊕ Site R R) 3)) := fun z =>
    ⟨fun x => ne_zero_of_mem_unit_sphere (z x), trivial⟩
  have h2 := h0.comp_continuous
    (f := fun z : Config (Site R R ⊕ Site R R) 3 => fun x => (z x : Amb 3))
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)) h1
  convert h2 using 1
  funext z
  have hn : ∀ x, (z x : Amb 3) ≠ 0 := fun x => ne_zero_of_mem_unit_sphere (z x)
  simp only [Function.comp, normalizedExtension, hn, ne_eq, not_false_eq_true, implies_true,
    dite_true]
  congr 1
  funext x
  apply Subtype.ext
  simp [unitSpin, hat]

omit [NeZero R] in
theorem continuous_join (y : Site R R) (r : ℕ) :
    Continuous fun z : (Config (Site R R) 3 × Config Empty 3) × (ball y r → G) =>
      (joinState (z.1.1, turn y r z.2 z.1.1) : Config (Site R R ⊕ Site R R) 3) := by
  refine continuous_pi fun x => ?_
  rcases x with x | x
  · exact (continuous_apply x).comp (continuous_fst.comp continuous_fst)
  · exact (continuous_apply x).comp ((continuous_turn y r).comp
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))

omit [NeZero R] in
theorem prob_marks (y : Site R R) (r : ℕ) : IsProbabilityMeasure (marks y r) := by
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  unfold marks
  infer_instance

scoped instance : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
scoped instance : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology _

omit [NeZero R] in
theorem borel_marks (y : Site R R) (r : ℕ) : BorelSpace (ball y r → G) := Pi.borelSpace

omit [NeZero R] in
theorem compact_marks (y : Site R R) (r : ℕ) : CompactSpace (ball y r → G) := Pi.compactSpace

omit [NeZero R] in
theorem c_map (y : Site R R) (r : ℕ) :
    Continuous fun z : (ball y r → G) × (Config (Site R R) 3 × Config Empty 3) =>
      ((turn y r z.1 z.2.1, z.2.2) : Config (Site R R) 3 × Config Empty 3) :=
  ((continuous_turn y r).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

omit [NeZero R] in
theorem c_swap (y : Site R R) (r : ℕ) :
    Continuous fun z : (ball y r → G) × (Config (Site R R) 3 × Config Empty 3) =>
      ((fun x => (z.1 x)⁻¹, z.2) : (ball y r → G) × (Config (Site R R) 3 × Config Empty 3)) := by
  refine Continuous.prodMk (continuous_pi fun x => ?_) continuous_snd
  exact continuous_inv.comp ((continuous_apply x).comp continuous_fst)

omit [NeZero R] in
theorem c_inv (y : Site R R) (r : ℕ) :
    Continuous fun z : (ball y r → G) × (Config (Site R R) 3 × Config Empty 3) =>
      (((turn y r z.1).symm z.2.1, z.2.2) : Config (Site R R) 3 × Config Empty 3) := by
  have h := (c_map y r).comp (c_swap y r)
  refine h.congr fun z => ?_
  refine Prod.ext ?_ rfl
  exact (congrFun (congrArg DFunLike.coe (turn_symm (r := r) (y := y) z.1)) z.2.1).symm

def iso (g : G) : Amb 3 ≃ₗᵢ[ℝ] Amb 3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin g.1)
    (Matrix.toEuclideanLin g⁻¹.1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, mul_inv_cancel]; simp [Matrix.toLpLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, inv_mul_cancel]; simp [Matrix.toLpLin_one])
  norm_map' v := by
    by_cases hv : v = 0
    · simp [hv]
    have h1 := norm_eq_of_mem_sphere (rotate g (unitSpin v hv))
    rw [rotate_val] at h1
    change ‖Matrix.toEuclideanLin g.1 (‖v‖⁻¹ • v)‖ = 1 at h1
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr hv)] at h1
    exact h1

theorem iso_det (g : G) : LinearMap.det ((iso g).toLinearEquiv : Amb 3 →ₗ[ℝ] Amb 3) = 1 := by
  change LinearMap.det (Matrix.toEuclideanLin g.1) = 1
  rw [LinearMap.det_toLpLin]
  exact (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2

def isos (y : Site R R) (r : ℕ) (O : ball y r → G) (x : Site R R) : Amb 3 ≃ₗᵢ[ℝ] Amb 3 :=
  if h : x ∈ ball y r then iso (O ⟨x, h⟩) else LinearIsometryEquiv.refl ℝ _

omit [NeZero R] in
theorem isos_det (y : Site R R) (r : ℕ) (O : ball y r → G) (x : Site R R) :
    LinearMap.det ((isos y r O x).toLinearEquiv : Amb 3 →ₗ[ℝ] Amb 3) = 1 := by
  unfold isos
  split_ifs
  · exact iso_det _
  · exact LinearMap.det_id

omit [NeZero R] in
theorem isos_apply (y : Site R R) (r : ℕ) (O : ball y r → G) (q : Config (Site R R) 3)
    (x : Site R R) : turn y r O q x = rotSpin (isos y r O x) (q x) := by
  unfold isos
  by_cases h : x ∈ ball y r
  · rw [turn_in _ _ h, dite_eq_left h]; rfl
  · rw [turn_out _ _ h, dite_eq_right h]; rfl

omit [NeZero R] in
theorem rule_regular (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (y : Site R R) (r D : ℕ) :
    (rule y r D w).MarkRegular := by
  refine ⟨compact_marks y r, c_inv y r, ?_⟩
  intro O _
  refine ⟨isos y r O, isos_det y r O, fun q x => isos_apply y r O q x, ?_⟩
  · intro s
    exact ⟨by simp [rule, jump], by simp only [rule, jump, ite_true]; rfl⟩

abbrev Tri (y : Site R R) (r : ℕ) := (ball y r → G) × ℝ × (Config (Site R R) 3 × Config Empty 3)

omit [NeZero R] in
theorem m_map (y : Site R R) (r : ℕ) :
    Measurable fun z : (ball y r → G) × (Config (Site R R) 3 × Config Empty 3) =>
      ((turn y r z.1 z.2.1, z.2.2) : Config (Site R R) 3 × Config Empty 3) :=
  (c_map y r).measurable

open Classical in
theorem ite_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → β}
    (hF : Measurable F) :
    Measurable fun z : α × ℝ × β => if z.2.1 = 1 then F (z.1, z.2.2) else z.2.2 := by
  have h2 : Measurable fun z : α × ℝ × β => z.2.2 := measurable_snd.comp measurable_snd
  have h4 : MeasurableSet {z : α × ℝ × β | z.2.1 = 1} :=
    (measurable_fst.comp measurable_snd : Measurable fun z : α × ℝ × β => z.2.1)
      (measurableSet_singleton (1 : ℝ))
  exact Measurable.ite h4 (hF.comp (measurable_fst.prodMk h2)) h2

omit [NeZero R] in
theorem m_jump (y : Site R R) (r : ℕ) :
    Measurable fun z : Tri y r => jump y r z.1 z.2.1 z.2.2 := by
  unfold jump
  exact ite_meas (m_map y r)

omit [NeZero R] in
theorem m_path (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (y : Site R R) (r D : ℕ) :
    Measurable fun z : (rule y r D w).Mark × ℝ × (rule y r D w).State =>
      (rule y r D w).path z.1 z.2.1 z.2.2 := m_jump y r

theorem m_fail {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {y : Site R R} {r D : ℕ}
    {B : ℕ → ℝ} (h : SquareWeight w y r D B) : Measurable (rule y r D w).fail := by
  have : BorelSpace (ball y r → G) := borel_marks y r
  exact ((continuous_weight h).comp (continuous_join y r)).measurable

theorem rule_selector {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {y : Site R R} {r D : ℕ}
    {B : ℕ → ℝ} (h : SquareWeight w y r D B) : (rule y r D w).IsSelector := by
  have : BorelSpace (ball y r → G) := borel_marks y r
  exact ⟨fun _ => rfl, prob_marks y r, borel_marks y r, rule_regular w y r D, m_fail h,
    m_map y r, (c_inv y r).measurable, m_path w y r D, fun z => (h.1 _).1⟩

omit [NeZero R] in
/-- The closed support of the rule lies over the closed support of the weight, and the moved set. -/
theorem rule_support {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {y : Site R R} {r D : ℕ}
    (s : Config (Site R R) 3 × Config Empty 3) (O : ball y r → G)
    (hm : (s, O) ∈ (rule y r D w).support) :
    joinState (s.1, ((rule y r D w).map O s).1) ∈ closure {z | 0 < w z} :=
  map_mem_closure (f := fun z : (Config (Site R R) 3 × Config Empty 3) × (ball y r → G) =>
    (joinState (z.1.1, turn y r z.2 z.1.1) : Config (Site R R ⊕ Site R R) 3))
    (continuous_join y r) hm fun _ hz => hz

private theorem ball_subset_radius {y : Site R R} {r D : ℕ} (h : r ≤ D) :
    ball y r ⊆ ball y D :=
  fun _ hx => (CompactPass.mem_ball_iff _ _ _).mpr
    (((CompactPass.mem_ball_iff _ _ _).mp hx).trans h)

theorem rule_local {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {y : Site R R} {r D : ℕ}
    {B : ℕ → ℝ} (h : SquareWeight w y r D B) (hrD : r ≤ D) : (rule y r D w).Local := by
  have hsub : ball y r ⊆ ball y D := ball_subset_radius hrD
  refine ⟨hsub, fun s O x hx => turn_out O s.1 hx, fun s O Y => Y.elim, fun s s' h1 _ => ?_⟩
  have h1 : ∀ x ∈ ball y D, s.1 x = s'.1 x := h1
  have ht : ∀ (O : ball y r → G) (x), x ∈ ball y r → turn y r O s.1 x = turn y r O s'.1 x := by
    intro O x hx
    rw [turn_in _ _ hx, turn_in _ _ hx, h1 x (hsub hx)]
  exact ⟨rfl, fun O => h.2.1 _ _ (fun x hx => h1 x hx) (fun x hx => ht O x hx),
    fun O x hx => ht O x hx, fun _ Y => Y.elim⟩

omit [NeZero R] in
theorem rule_blocks (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (y : Site R R) (r D : ℕ) :
    (rule y r D w).BlockMaps := by
  have h : ∀ O : ball y r → G, Blockwise (id : Site R R → Site R R) noObs
      ((rule y r D w).map O) := by
    intro O o s s' h1 _
    refine ⟨fun x hx => ?_, fun Y => Y.elim⟩
    change turn y r O s.1 x = turn y r O s'.1 x
    by_cases hb : x ∈ ball y r
    · rw [turn_in _ _ hb, turn_in _ _ hb, h1 x hx]
    · rw [turn_out _ _ hb, turn_out _ _ hb, h1 x hx]
  intro O
  refine ⟨h O, ?_⟩
  have h2 := h fun x => (O x)⁻¹
  convert h2 using 1
  funext s
  exact Prod.ext (congrFun (congrArg DFunLike.coe (turn_symm (r := r) (y := y) O)) s.1) rfl

/-- The last three clauses of `IsCandidate` and the clauses of `SquareRule` on the maps. -/
theorem rule_geometry (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (y : Site R R) {r kf : ℕ} (D : ℕ)
    (hr : r ≤ kf) : y ∈ (rule y r D w).moving ∧ (rule y r D w).moving ⊆ ball (id y) kf ∧
      (rule y r D w).patch ⊆ ball (id y) D ∧
      (∀ O, (rule y r D w).kind O = .replacement) ∧
      ∀ s O, ∀ z ∉ ball y r, ((rule y r D w).map O s).1 z = s.1 z :=
  ⟨(CompactPass.mem_ball_iff y y r).mpr (by simp [siteMaxDist]), ball_subset_radius hr,
    subset_rfl, fun _ => rfl, fun s O _ hz => turn_out O s.1 hz⟩


end
end SigmaModel.CompactSquareReplacement
