module

public import SigmaModel.Proofs.Moves.InitialSelectors.Weights
public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture
public import SigmaModel.Statements.Moves.EndpointSelectors
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# The rule of one initial flow (P2:L1586–1598, L1708–1760)

A candidate is a pair of adjacent sites `(y, y')`. Its marks are the directions of the sphere,
its map is the projected flow with the logarithmic cutoff about `y`, its path is the flow itself
and its failure weight is the selection weight. All clauses of a selector are proved here for
one candidate, with constants which do not depend on the volume.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesInitialSelectors

open SigmaModel.MovesMixture SigmaModel.PairTrace

variable {n R : ℕ} [NeZero R]

/-! ### The maps -/

/-- The flow with cutoff about `y`, at the fraction `t` of the time `t₀`. -/
@[expose] noncomputable def flowMaps (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ)
    (z : Sph n) : Config (Site R R) n ≃ Config (Site R R) n :=
  Equiv.piCongrRight fun x => flowSphere hn (logMoveCutoff y k x * t₀ * t) z

/-- The same with the empty observation. -/
@[expose] noncomputable def flowTri (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ)
    (z : Sph n) : Config (Site R R) n × Config Empty n ≃ Config (Site R R) n × Config Empty n :=
  triangular (flowMaps hn k t₀ y t z) fun _ => Equiv.refl _

omit [NeZero R] in
theorem flowMaps_apply (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n)
    (q : Config (Site R R) n) (x : Site R R) :
    flowMaps hn k t₀ y t z q x = flowSphere hn (logMoveCutoff y k x * t₀ * t) z (q x) :=
  rfl

omit [NeZero R] in
theorem flowTri_apply (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n)
    (r : Config (Site R R) n × Config Empty n) :
    flowTri hn k t₀ y t z r = (flowMaps hn k t₀ y t z r.1, r.2) :=
  rfl

omit [NeZero R] in
theorem flowMaps_neg (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n) :
    flowMaps hn k t₀ y (-t) z = (flowMaps hn k t₀ y t z).symm := by
  refine Equiv.ext fun q => funext fun x => ?_
  change flowSphere hn (logMoveCutoff y k x * t₀ * -t) z (q x) =
    (flowSphere hn (logMoveCutoff y k x * t₀ * t) z).symm (q x)
  rw [flowSphere_symm, mul_neg]

omit [NeZero R] in
theorem flowTri_symm (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n) :
    (flowTri hn k t₀ y t z).symm = flowTri hn k t₀ y (-t) z := by
  refine Equiv.ext fun r => ?_
  rw [flowTri_apply, flowMaps_neg]
  rfl

omit [NeZero R] in
theorem flowMaps_zero (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (z : Sph n)
    (q : Config (Site R R) n) : flowMaps hn k t₀ y 0 z q = q := by
  funext x
  rw [flowMaps_apply, mul_zero, flowSphere_zero]
  rfl

omit [NeZero R] in
theorem flowMaps_far (hn : 3 ≤ n) {k : ℕ} (hk : 2 ≤ k) (t₀ : ℝ) {y x : Site R R}
    (h : k ≤ siteMaxDist x y) (t : ℝ) (z : Sph n) (q : Config (Site R R) n) :
    flowMaps hn k t₀ y t z q x = q x := by
  rw [flowMaps_apply, cutoff_eq_zero hk h, zero_mul, zero_mul, flowSphere_zero]
  rfl

omit [NeZero R] in
theorem blockwise_flowTri (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n) :
    Blockwise id noObs (flowTri hn k t₀ y t z) := by
  intro o r r' h _
  refine ⟨fun x hx => ?_, fun e _ => e.elim⟩
  rw [flowTri_apply, flowTri_apply]
  change flowSphere hn _ z (r.1 x) = flowSphere hn _ z (r'.1 x)
  rw [h x hx]

/-! ### Jets and area Jacobians, uniformly in the volume -/

/-- The parameters of the sitewise family which give the flow. -/
@[expose] noncomputable def flowParam (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n) :
    Site R R ⊕ Empty → ℝ × Amb n :=
  Sum.elim (fun x => (logMoveCutoff y k x * t₀ * t, (z : Amb n))) Empty.elim

omit [NeZero R] in
theorem flowParam_mem (hn : 3 ≤ n) (k : ℕ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ 1)
    (y : Site R R) (z : Sph n) (w : Site R R ⊕ Empty) :
    flowParam k t₀ y t z w ∈ (flowFamily hn t₀).K := by
  cases w with
  | inl x =>
    refine flowFamily_mem hn ?_ z
    rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg y k x), abs_of_nonneg ht₀]
    calc logMoveCutoff y k x * t₀ * |t| ≤ 1 * t₀ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (cutoff_le_one y k x) ht₀) ht (abs_nonneg _)
            (mul_nonneg zero_le_one ht₀)
      _ = t₀ := by ring
  | inr e => exact e.elim

omit [NeZero R] in
theorem stateMap_flowTri (hn : 3 ≤ n) (k : ℕ) (t₀ : ℝ) (y : Site R R) (t : ℝ) (z : Sph n)
    (r : Config (Site R R ⊕ Empty) n) (w : Site R R ⊕ Empty) :
    stateMap (flowTri hn k t₀ y t z) r w =
      (flowFamily hn t₀).g (flowParam k t₀ y t z w) (r w) := by
  cases w with
  | inl x =>
    change _ = (flowFamily hn t₀).g (logMoveCutoff y k x * t₀ * t, (z : Amb n)) (r (.inl x))
    rw [flowFamily_g]
    rfl
  | inr e => exact e.elim

theorem exists_flow_jets (hn : 3 ≤ n) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) [NeZero R] (k : ℕ) (y : Site R R) (t : ℝ) (z : Sph n),
      |t| ≤ 1 →
      smoothBound (fun r x => (stateMap (flowTri hn k t₀ y t z) r x : Amb n)) m D := by
  obtain ⟨C, hC, h⟩ := (flowFamily hn t₀).exists_smoothBound m
  exact ⟨C, hC, fun R _ k y t z ht => h (Site R R ⊕ Empty) _ (flowParam k t₀ y t z)
    (flowParam_mem hn k ht₀ ht y z) (stateMap_flowTri hn k t₀ y t z)⟩

theorem exists_flow_jac (hn : 3 ≤ n) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (R : ℕ) [NeZero R] (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ 1 →
      ∀ q, A⁻¹ ≤ areaJac (stateMap (flowTri hn k t₀ y t z)) q ∧
        areaJac (stateMap (flowTri hn k t₀ y t z)) q ≤ A := by
  obtain ⟨C, hC, h⟩ := (flowFamily hn t₀).exists_areaJac_bounds
  let N : ℕ := (2 * (k + 1) + 1) ^ 2
  refine ⟨C ^ N, one_le_pow₀ hC, fun R _ y t z ht q => ?_⟩
  refine h (Site R R ⊕ Empty) _ (flowParam k t₀ y t z) (flowParam_mem hn k ht₀ ht y z)
    (stateMap_flowTri hn k t₀ y t z) ((thick {y} (k + 1)).image Sum.inl) N ?_ ?_ q
  · intro w hw
    cases w with
    | inl x =>
      have hx : x ∉ thick {y} (k + 1) := fun hx => hw (Finset.mem_image_of_mem _ hx)
      have hd : k ≤ siteMaxDist x y := by
        by_contra hc
        exact hx (mem_thick.mpr ⟨y, Finset.mem_singleton_self _, by omega⟩)
      change (flowFamily hn t₀).g (logMoveCutoff y k x * t₀ * t, (z : Amb n)) = _
      rw [flowFamily_g, cutoff_eq_zero hk hd, zero_mul, zero_mul, flowSphere_zero]
    | inr e => exact e.elim
  · refine Finset.card_image_le.trans ((card_thick_le _ _).trans ?_)
    rw [Finset.card_singleton, one_mul]

theorem contDiffOn_flow (hn : 3 ≤ n) (k : ℕ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ 1)
    (y : Site R R) (z : Sph n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialMap (stateMap (flowTri hn k t₀ y t z)))
      (ambientChart Set.univ) :=
  (flowFamily hn t₀).contDiffOn_radialMap (flowParam_mem hn k ht₀ ht y z)
    (stateMap_flowTri hn k t₀ y t z)

/-! ### The paths of single spins -/

theorem contDiff_projectedFlow (a : ℝ) (z q : Sph n) :
    ContDiff ℝ (⊤ : ℕ∞) fun t => projectedFlow a t z q := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.cosh (a * t) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.sinh (a * t) :=
    Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
  unfold projectedFlow
  exact ((hc.add (contDiff_const.mul hs)).inv fun t => (flow_den_pos (a * t) z q).ne').smul
    (contDiff_const.add (((contDiff_const.mul hc).add hs).smul contDiff_const))

theorem projectedFlow_lipschitz {a C : ℝ} (ha : 0 ≤ a) (haC : 2 * a ≤ C) (z q : Sph n)
    (s t : ℝ) : ‖projectedFlow a s z q - projectedFlow a t z q‖ ≤ C * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun t => projectedFlow a t z q) (s := Set.univ)
    (fun x _ => (projectedFlow_deriv a x z q).hasDerivWithinAt) (fun x _ => ?_)
    convex_univ (mem_univ t) (mem_univ s)
  · simpa [Real.norm_eq_abs] using h
  · have h1 : ‖projectedFlow a x z q‖ = 1 := projectedFlow_norm a x z q
    have h2 : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
    have h3 : |inner ℝ (z : Amb n) (projectedFlow a x z q)| ≤ 1 := by
      have := abs_real_inner_le_norm (z : Amb n) (projectedFlow a x z q)
      rwa [h1, h2, one_mul] at this
    have h4 : ‖(z : Amb n) - inner ℝ (z : Amb n) (projectedFlow a x z q) •
        projectedFlow a x z q‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, h1, h2, mul_one, Real.norm_eq_abs]
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left h4 ha).trans (by linarith)

/-! ### The rule -/

/-- One initial flow as a move rule. -/
@[expose] noncomputable def candidate (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) (k : ℕ)
    (y y' centre : Site R R) (moving patch : Finset (Site R R)) :
    MoveRule (Site R R) Empty (Site R R) id noObs n where
  Mark := Sph n
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := sphUnif n
  kind _ := .flow
  centre := centre
  moving := moving
  patch := patch
  pass _ := 1
  fail w := weight δ h₀ k b y y' w.2 w.1.1
  fineMap z := flowMaps hn k t₀ y 1 z
  fibreMap _ _ := Equiv.refl _
  path z t r := (flowMaps hn k t₀ y t z r.1, r.2)

variable {δ h₀ t₀ b : ℝ} {k : ℕ} {y y' centre : Site R R} {moving patch : Finset (Site R R)}
  (hn : 3 ≤ n)

theorem candidate_map (z : Sph n) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).map z = flowTri hn k t₀ y 1 z :=
  rfl

theorem candidate_path (z : Sph n) (t : ℝ) (r : Config (Site R R) n × Config Empty n) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).path z t r = flowTri hn k t₀ y t z r :=
  rfl

omit [NeZero R] in
theorem continuous_flowMaps {α : Type*} [TopologicalSpace α] {s : α → ℝ} {z : α → Sph n}
    {q : α → Config (Site R R) n} (hs : Continuous s) (hz : Continuous z) (hq : Continuous q) :
    Continuous fun a => flowMaps hn k t₀ y (s a) (z a) (q a) :=
  continuous_pi fun x => continuous_flowSphere hn (continuous_const.mul hs) hz
    ((continuous_apply x).comp hq)

theorem isSelector_candidate :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).IsSelector := by
  have hsymm : Continuous fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
      (flowTri hn k t₀ y 1 w.1).symm w.2 := by
    have he : (fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
        (flowTri hn k t₀ y 1 w.1).symm w.2) =
        fun w => (flowMaps hn k t₀ y (-1) w.1 w.2.1, w.2.2) := by
      funext w
      rw [flowTri_symm, flowTri_apply]
    rw [he]
    exact (continuous_flowMaps hn continuous_const continuous_fst
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hmap : Continuous fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
      (flowMaps hn k t₀ y 1 w.1 w.2.1, w.2.2) :=
    (continuous_flowMaps hn continuous_const continuous_fst
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hpath : Continuous fun w : Sph n × ℝ × (Config (Site R R) n × Config Empty n) =>
      (flowMaps hn k t₀ y w.2.1 w.1 w.2.2.1, w.2.2.2) :=
    (continuous_flowMaps hn (continuous_fst.comp continuous_snd) continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hfail : Continuous fun w : (Config (Site R R) n × Config Empty n) × Sph n =>
      weight δ h₀ k b y y' w.2 w.1.1 := by
    have hc : Continuous fun w : (Config (Site R R) n × Config Empty n) × Sph n =>
        (w.2, w.1.1) := continuous_snd.prodMk (continuous_fst.comp continuous_fst)
    have h := (continuous_weight (n := n) δ h₀ k b y y').comp hc
    exact h
  have hreg : (candidate hn δ h₀ t₀ b k y y' centre moving patch).MarkRegular :=
    ⟨inferInstanceAs (CompactSpace (Sph n)), hsymm, fun _ h => MoveKind.noConfusion h⟩
  refine ⟨fun _ => rfl, isProbabilityMeasure_sphUnif (by omega),
    inferInstanceAs (BorelSpace (Sph n)), hreg, ?_, ?_, ?_, ?_, fun w => ?_⟩
  · exact hfail.measurable
  · exact hmap.measurable
  · exact hsymm.measurable
  · exact hpath.measurable
  · exact weight_nonneg _ _ _ _ _ _ _ _

theorem local_candidate (hk : 2 ≤ k) (hmp : moving ⊆ patch)
    (hmv : ∀ x, siteMaxDist x y ≤ k → x ∈ moving) (hpt : thick {y} (k + 1) ⊆ patch)
    (hy' : y' ∈ thick {y} (k + 1)) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).Local := by
  refine ⟨hmp, fun r z x hx => ?_, fun r z e _ => e.elim, fun r r' hx _ => ⟨rfl, ?_, ?_, ?_⟩⟩
  · have hd : k ≤ siteMaxDist x y := by
      by_contra hc
      exact hx (hmv x (by omega))
    change flowMaps hn k t₀ y 1 z r.1 x = r.1 x
    exact flowMaps_far hn hk t₀ hd 1 z r.1
  · intro z
    exact weight_congr hy' (fun x h => hx x (hpt h)) δ h₀ b z
  · intro z x h
    change flowSphere hn _ z (r.1 x) = flowSphere hn _ z (r'.1 x)
    rw [hx x (hmp h)]
  · intro z e
    exact e.elim

theorem blockMaps_candidate :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).BlockMaps := by
  intro (z : Sph n)
  refine ⟨blockwise_flowTri hn k t₀ y 1 z, ?_⟩
  change Blockwise id noObs (flowTri hn k t₀ y 1 z).symm
  rw [flowTri_symm]
  exact blockwise_flowTri hn k t₀ y (-1) z

/-- The rotation of the direction of the flow. -/
@[expose] noncomputable def rotMark (a : Amb n ≃ₗᵢ[ℝ] Amb n) : Sph n ≃ₜ Sph n where
  toFun := rotSpin a
  invFun := rotSpin a.symm
  left_inv z := Subtype.ext (a.symm_apply_apply (z : Amb n))
  right_inv z := Subtype.ext (a.apply_symm_apply (z : Amb n))
  continuous_toFun := (a.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (a.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem rotationEquivariant_candidate :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).RotationEquivariant := by
  intro a
  refine ⟨rotMark a, Bg.SphereUniform.proof n a, fun r z => ⟨rfl, rfl, ?_, ?_⟩⟩
  · exact weight_rot a δ h₀ k b y y' z r.1
  · change (flowMaps hn k t₀ y 1 (rotSpin a z) (rotConfig a r.1), rotConfig a r.2) =
      (rotConfig a (flowMaps hn k t₀ y 1 z r.1), rotConfig a r.2)
    refine Prod.ext (funext fun x => ?_) rfl
    exact flowSphere_rot hn a _ z (r.1 x)

theorem smoothMaps_candidate {B : ℝ}
    (hj : ∀ (t : ℝ) (z : Sph n), |t| ≤ 1 →
      smoothBound (fun r x => (stateMap (flowTri hn k t₀ y t z) r x : Amb n)) 10 B)
    (hA : ∀ (t : ℝ) (z : Sph n), |t| ≤ 1 → ∀ q,
      B⁻¹ ≤ areaJac (stateMap (flowTri hn k t₀ y t z)) q ∧
        areaJac (stateMap (flowTri hn k t₀ y t z)) q ≤ B)
    (hm : ∀ m : ℕ, ∃ D : ℝ, ∀ (t : ℝ) (z : Sph n), |t| ≤ 1 →
      smoothBound (fun r x => (stateMap (flowTri hn k t₀ y t z) r x : Amb n)) m D) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).SmoothMaps B := by
  have h1 : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have h2 : |(-1 : ℝ)| ≤ 1 := by rw [abs_neg, abs_one]
  have hs : ∀ z : Sph n,
      ((candidate hn δ h₀ t₀ b k y y' centre moving patch).map z).symm =
        flowTri hn k t₀ y (-1) z := fun z => by
    rw [candidate_map, flowTri_symm]
  refine ⟨fun (z : Sph n) => ?_, fun m => ?_⟩
  · dsimp only
    rw [hs z, candidate_map]
    exact ⟨hj 1 z h1, hj (-1) z h2, fun q => ⟨(hA 1 z h1 q).1, (hA 1 z h1 q).2,
      (hA (-1) z h2 q).1, (hA (-1) z h2 q).2⟩⟩
  · obtain ⟨D, hD⟩ := hm m
    refine ⟨D, fun (z : Sph n) => ?_⟩
    rw [hs z, candidate_map]
    exact ⟨hD 1 z h1, hD (-1) z h2⟩

theorem weightBounds_candidate {B : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b)
    (h9 : ∀ z : Sph n, smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      weight δ h₀ k b y y' z fun x => r (.inl x)) 9 (B * b ^ B))
    (hm : ∀ m : ℕ, ∃ D : ℝ, ∀ z : Sph n, smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      weight δ h₀ k b y y' z fun x => r (.inl x)) m D) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).WeightBounds b B := by
  have hbB : (1 : ℝ) ≤ b ^ B := Real.one_le_rpow hb (by linarith)
  refine ⟨?_, fun r z => (weight_le_one _ _ _ _ _ _ _ _).trans hB, h9, hm⟩
  exact smoothBound_const 1 _ 9 (by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le hB hbB)

theorem pathMaps_candidate {B : ℝ} (hk : 2 ≤ k) (ht₀ : 0 ≤ t₀) (hB : 2 * t₀ ≤ B)
    (hmv : ∀ x, siteMaxDist x y ≤ k → x ∈ moving)
    (hA : ∀ (t : ℝ) (z : Sph n), |t| ≤ 1 → ∀ q,
      areaJac (stateMap (flowTri hn k t₀ y t z)) q ≤ B) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).PathMaps B := by
  have hfar : ∀ (x : Site R R), x ∉ moving → ∀ (t : ℝ) (z : Sph n) (q : Config (Site R R) n),
      flowMaps hn k t₀ y t z q x = q x := by
    intro x hx t z q
    have hd : k ≤ siteMaxDist x y := by
      by_contra hc
      exact hx (hmv x (by omega))
    exact flowMaps_far hn hk t₀ hd t z q
  refine ⟨fun (z : Sph n) r => ⟨?_, rfl⟩, fun (z : Sph n) t h0 h1 => ?_,
    fun (z : Sph n) r w => ?_, fun (z : Sph n) r s t _ _ _ _ w => ?_⟩
  · change (flowMaps hn k t₀ y 0 z r.1, r.2) = r
    rw [flowMaps_zero]
  · have ht : |t| ≤ 1 := by rwa [abs_of_nonneg h0]
    have ht' : |(-t)| ≤ 1 := by rwa [abs_neg]
    refine ⟨flowMaps hn k t₀ y t z, fun _ => Equiv.refl _, fun r => ⟨rfl, ?_,
      fun x hx => hfar x hx t z r.1, fun e _ => e.elim⟩, blockwise_flowTri hn k t₀ y t z, ?_,
      contDiffOn_flow hn k ht₀ ht y z, ?_, ?_⟩
    · change flowTri hn k t₀ y (-t) z r = (flowTri hn k t₀ y t z).symm r
      rw [flowTri_symm]
    · change Blockwise id noObs (flowTri hn k t₀ y t z).symm
      rw [flowTri_symm]
      exact blockwise_flowTri hn k t₀ y (-t) z
    · change ContDiffOn ℝ (⊤ : ℕ∞) (radialMap (stateMap (flowTri hn k t₀ y t z).symm)) _
      rw [flowTri_symm]
      exact contDiffOn_flow hn k ht₀ ht' y z
    · intro r
      change areaJac (stateMap (flowTri hn k t₀ y t z).symm) r ≤ B
      rw [flowTri_symm]
      exact hA (-t) z ht' r
  · cases w with
    | inl x =>
      have he : (fun t => (joinState ((candidate hn δ h₀ t₀ b k y y' centre moving patch).path
          z t r) (.inl x) : Amb n)) =
          fun t => projectedFlow (logMoveCutoff y k x * t₀) t z (r.1 x) := by
        funext t
        change (flowSphere hn (logMoveCutoff y k x * t₀ * t) z (r.1 x) : Amb n) = _
        rw [flowSphere_coe, projectedFlow_scale (logMoveCutoff y k x * t₀)]
      rw [he]
      exact contDiff_projectedFlow _ _ _
    | inr e => exact e.elim
  · cases w with
    | inl x =>
      have he : ∀ t, (joinState ((candidate hn δ h₀ t₀ b k y y' centre moving patch).path
          z t r) (.inl x) : Amb n) =
          projectedFlow (logMoveCutoff y k x * t₀) t z (r.1 x) := by
        intro t
        change (flowSphere hn (logMoveCutoff y k x * t₀ * t) z (r.1 x) : Amb n) = _
        rw [flowSphere_coe, projectedFlow_scale (logMoveCutoff y k x * t₀)]
      rw [he, he]
      refine projectedFlow_lipschitz (mul_nonneg (cutoff_nonneg y k x) ht₀) ?_ _ _ s t
      have := mul_le_of_le_one_left ht₀ (cutoff_le_one y k x)
      linarith
    | inr e => exact e.elim

/-! ### The tests -/

/-- On the closed support the weak tests hold. -/
theorem support_candidate (hR : 3 ≤ R) (hk : 2 ≤ k) (hh : 0 < h₀) (hb : 0 < b)
    {r : Config (Site R R) n × Config Empty n} {z : Sph n}
    (h : (r, (z : (candidate hn δ h₀ t₀ b k y y' centre moving patch).Mark)) ∈
      (candidate hn δ h₀ t₀ b k y y' centre moving patch).support) :
    flowFirst (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ b ^ (-1 / 2 : ℝ) ∧
      flowSecond (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ -2 * h₀ := by
  let S : Set ((Config (Site R R) n × Config Empty n) × Sph n) :=
    {w | localFirst y k w.2 w.1.1 ≤ b ^ (-1 / 2 : ℝ) ∧ localSecond y k w.2 w.1.1 ≤ -2 * h₀}
  have hc : Continuous fun w : (Config (Site R R) n × Config Empty n) × Sph n => (w.2, w.1.1) :=
    continuous_snd.prodMk (continuous_fst.comp continuous_fst)
  have hS : IsClosed S :=
    (isClosed_le ((continuous_localFirst y k).comp hc) continuous_const).inter
      (isClosed_le ((continuous_localSecond y k).comp hc) continuous_const)
  have hsub : {w : (Config (Site R R) n × Config Empty n) × Sph n |
      0 < weight δ h₀ k b y y' w.2 w.1.1} ⊆ S := fun w hw => weight_pos hh hb hw
  have hm : (r, z) ∈ S := closure_minimal hsub hS h
  rw [flowFirst_local hR y hk, flowSecond_local hR y hk]
  exact hm

/-- The certificate which the weak tests give along the flow, as in
`CompactInitialFlowTests`. -/
@[expose] def FlowDescent (y : Site R R) (k : ℕ) (b t₀ h₀ Cflow : ℝ) (n : ℕ) : Prop :=
  ∀ (q : Config (Site R R) n) (z : Sph n),
    flowFirst (logMoveCutoff y k) (torusEnergy 1) q z ≤ b ^ (-1 / 2 : ℝ) →
    flowSecond (logMoveCutoff y k) (torusEnergy 1) q z ≤ -2 * h₀ →
    ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath (logMoveCutoff y k) z q Q →
      (∀ t, 0 ≤ t → t ≤ 1 → torusEnergy 1 (Q (t₀ * t)) - torusEnergy 1 q ≤
        Cflow * b ^ (-1 / 2 : ℝ) * t - h₀ * t₀ ^ 2 / 2 * t ^ 2) ∧
      torusEnergy 1 (Q t₀) - torusEnergy 1 q ≤ -h₀ * t₀ ^ 2 / 4

omit [NeZero R] in
theorem flowMaps_eq_flowConfig (t : ℝ) (z : Sph n) (q : Config (Site R R) n) :
    flowMaps hn k t₀ y t z q = flowConfig (logMoveCutoff y k) z q (t₀ * t) := by
  funext x
  apply Subtype.ext
  change (flowSphere hn (logMoveCutoff y k x * t₀ * t) z (q x) : Amb n) =
    projectedFlow (logMoveCutoff y k x) (t₀ * t) z (q x)
  rw [flowSphere_coe, projectedFlow_scale (logMoveCutoff y k x), mul_assoc]

theorem descends_candidate (hR : 3 ≤ R) (hk : 2 ≤ k) (hh : 0 < h₀) (hb : 0 < b) {Cflow : ℝ}
    (hf : FlowDescent y k b t₀ h₀ Cflow n) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).Descends
      (fun r => torusEnergy 1 r.1) Set.univ (h₀ * t₀ ^ 2 / 4) := by
  intro r (z : Sph n) hs _
  refine ⟨mem_univ _, mem_univ _, ?_⟩
  obtain ⟨h1, h2⟩ := support_candidate hn hR hk hh hb hs
  have h := (hf r.1 z h1 h2 (flowConfig (logMoveCutoff y k) z r.1) fun _ _ => rfl).2
  change torusEnergy 1 (flowMaps hn k t₀ y 1 z r.1) - torusEnergy 1 r.1 ≤ _
  rw [flowMaps_eq_flowConfig, mul_one]
  linarith

theorem pathDescent_candidate (hR : 3 ≤ R) (hk : 2 ≤ k) (hh : 0 < h₀) (hb : 0 < b)
    {Cflow B : ℝ} (hB : Cflow ≤ B) (hf : FlowDescent y k b t₀ h₀ Cflow n) :
    (candidate hn δ h₀ t₀ b k y y' centre moving patch).PathDescent
      (fun r => torusEnergy 1 r.1) Set.univ b B (h₀ * t₀ ^ 2 / 2) := by
  intro r (z : Sph n) hs _ t h0 h1
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨h2, h3⟩ := support_candidate hn hR hk hh hb hs
  have h := (hf r.1 z h2 h3 (flowConfig (logMoveCutoff y k) z r.1) fun _ _ => rfl).1 t h0 h1
  change torusEnergy 1 (flowMaps hn k t₀ y t z r.1) - torusEnergy 1 r.1 ≤ _
  rw [flowMaps_eq_flowConfig]
  refine h.trans (sub_le_sub_right ?_ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hb.le _)) h0

theorem moved_candidate (hk : 2 ≤ k) (hmv : ∀ x, siteMaxDist x y ≤ k → x ∈ moving)
    (r : Config (Site R R) n × Config Empty n) (z : Sph n) :
    ∃ w ∈ moving, ∀ x ∉ ball w k,
      ((candidate hn δ h₀ t₀ b k y y' centre moving patch).map z r).1 x = r.1 x := by
  refine ⟨y, hmv y (by rw [siteMaxDist_self]; exact Nat.zero_le _), fun x hx => ?_⟩
  have hd : k ≤ siteMaxDist x y := by
    by_contra hc
    refine hx ((CompactPass.mem_ball_iff _ _ _).mpr ?_)
    rw [siteMaxDist_comm']
    omega
  exact flowMaps_far hn hk t₀ hd 1 z r.1

/-- The strict tests give the mass of the candidate, P2:L1736–1754. -/
theorem mass_candidate (hδ : 0 < δ) (hh : 0 < h₀) {m₀ : ℝ}
    (r : Config (Site R R) n × Config Empty n) (hR : 3 ≤ R) (hk : 2 ≤ k)
    (hc : 2 * δ ≤ ‖(r.1 y : Amb n) - r.1 y'‖)
    (hgood : let good : Set (Sph n) := {z |
      flowFirst (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ 0 ∧
        flowSecond (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ -4 * h₀}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) :
    m₀ ≤ (candidate hn δ h₀ t₀ b k y y' centre moving patch).mass r := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  obtain ⟨hmeas, hle⟩ := hgood
  set good : Set (Sph n) := {z |
    flowFirst (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ 0 ∧
      flowSecond (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ -4 * h₀}
  have h1 : m₀ ≤ (sphUnif n).real good :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hle
  have hint : Integrable (fun z : Sph n => weight δ h₀ k b y y' z r.1) (sphUnif n) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z => ?_)
    · exact ((continuous_weight δ h₀ k b y y').comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _ _ _ _ _ _)]
      exact weight_le_one _ _ _ _ _ _ _ _
  have h2 : ∫ z, good.indicator (fun _ => (1 : ℝ)) z ∂sphUnif n ≤
      ∫ z, weight δ h₀ k b y y' z r.1 ∂sphUnif n := by
    refine integral_mono ((integrable_const 1).indicator hmeas) hint fun z => ?_
    by_cases hz : z ∈ good
    · rw [indicator_of_mem hz]
      have hz' : flowFirst (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ 0 ∧
          flowSecond (logMoveCutoff y k) (torusEnergy 1) r.1 z ≤ -4 * h₀ := hz
      rw [flowFirst_local hR y hk, flowSecond_local hR y hk] at hz'
      exact (weight_eq_one hδ hh hc hz'.1 hz'.2).ge
    · rw [indicator_of_notMem hz]
      exact weight_nonneg _ _ _ _ _ _ _ _
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one] at h2
  exact h1.trans h2

end SigmaModel.MovesInitialSelectors
