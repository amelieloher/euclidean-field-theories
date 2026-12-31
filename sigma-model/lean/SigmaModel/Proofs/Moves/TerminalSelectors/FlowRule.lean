module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Setting
public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate

/-!
# The rule of one terminal flow (P2:L1586–1649, L1708–1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The marks are the directions of the sphere, the map is the projected flow about a site `y` with
the cutoff and the time of its kind, and the failure weight is any weight which reads the fields
in the patch. All the regularity clauses of a selector are proved here, with constants which do
not depend on the volume.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactTerminalSelectors

open SigmaModel.MovesInitialSelectors SigmaModel.MovesMixture SigmaModel.PairTrace

variable {n R : ℕ} [NeZero R]

/-! ### The maps -/

/-- The flow about `y` for the time `s`. -/
@[expose] noncomputable def flowAt (hn : 3 ≤ n) (P : Par) (high : Bool) (y : Site R R) (s : ℝ)
    (z : Sph n) : Config (Site R R) n ≃ Config (Site R R) n :=
  Equiv.piCongrRight fun x => flowSphere hn (P.eta high y x * s) z

/-- The same with the empty observation. -/
@[expose] noncomputable def flowPair (hn : 3 ≤ n) (P : Par) (high : Bool) (y : Site R R) (s : ℝ)
    (z : Sph n) : Config (Site R R) n × Config Empty n ≃ Config (Site R R) n × Config Empty n :=
  triangular (flowAt hn P high y s z) fun _ => Equiv.refl _

variable (hn : 3 ≤ n) (P : Par) (high : Bool) (y : Site R R)

omit [NeZero R] in
theorem flowAt_apply (s : ℝ) (z : Sph n) (q : Config (Site R R) n) :
    flowAt hn P high y s z q = P.phi hn high y z s q :=
  rfl

omit [NeZero R] in
theorem flowPair_apply (s : ℝ) (z : Sph n) (r : Config (Site R R) n × Config Empty n) :
    flowPair hn P high y s z r = (flowAt hn P high y s z r.1, r.2) :=
  rfl

omit [NeZero R] in
theorem flowAt_neg (s : ℝ) (z : Sph n) :
    flowAt hn P high y (-s) z = (flowAt hn P high y s z).symm := by
  refine Equiv.ext fun q => funext fun x => ?_
  change flowSphere hn (P.eta high y x * -s) z (q x) =
    (flowSphere hn (P.eta high y x * s) z).symm (q x)
  rw [flowSphere_symm, mul_neg]

omit [NeZero R] in
theorem flowPair_symm (s : ℝ) (z : Sph n) :
    (flowPair hn P high y s z).symm = flowPair hn P high y (-s) z := by
  refine Equiv.ext fun r => ?_
  rw [flowPair_apply, flowAt_neg]
  rfl

omit [NeZero R] in
theorem flowAt_zero (z : Sph n) (q : Config (Site R R) n) : flowAt hn P high y 0 z q = q := by
  funext x
  change flowSphere hn (P.eta high y x * 0) z (q x) = q x
  rw [mul_zero, flowSphere_zero]
  rfl

omit [NeZero R] in
theorem continuous_flowAt {α : Type*} [TopologicalSpace α] {s : α → ℝ} {z : α → Sph n}
    {q : α → Config (Site R R) n} (hs : Continuous s) (hz : Continuous z) (hq : Continuous q) :
    Continuous fun a => flowAt hn P high y (s a) (z a) (q a) :=
  continuous_pi fun x => continuous_flowSphere hn (continuous_const.mul hs) hz
    ((continuous_apply x).comp hq)

omit [NeZero R] in
theorem blockwise_flowPair (s : ℝ) (z : Sph n) :
    Blockwise id noObs (flowPair hn P high y s z) := by
  intro o r r' h _
  refine ⟨fun x hx => ?_, fun e _ => e.elim⟩
  change flowSphere hn _ z (r.1 x) = flowSphere hn _ z (r'.1 x)
  rw [h x hx]

/-! ### Jets and area Jacobians, uniformly in the volume -/

/-- The parameters of the sitewise family which give the flow. -/
@[expose] noncomputable def ruleParam (s : ℝ) (z : Sph n) : Site R R ⊕ Empty → ℝ × Amb n :=
  Sum.elim (fun x => (P.eta high y x * s, (z : Amb n))) Empty.elim

omit [NeZero R] in
theorem ruleParam_mem {T s : ℝ} (hs : |s| ≤ T) (z : Sph n) (w : Site R R ⊕ Empty) :
    ruleParam P high y s z w ∈ (flowFamily hn T).K := by
  cases w with
  | inl x =>
    refine flowFamily_mem hn ?_ z
    have h0 : 0 ≤ P.eta high y x := P.etaFun_nonneg _ _
    have h1 : P.eta high y x ≤ 1 := P.etaFun_le_one _ _
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hs
  | inr e => exact e.elim

omit [NeZero R] in
theorem stateMap_flowPair (T s : ℝ) (z : Sph n) (r : Config (Site R R ⊕ Empty) n)
    (w : Site R R ⊕ Empty) :
    stateMap (flowPair hn P high y s z) r w =
      (flowFamily hn T).g (ruleParam P high y s z w) (r w) := by
  cases w with
  | inl x =>
    change _ = (flowFamily hn T).g (P.eta high y x * s, (z : Amb n)) (r (.inl x))
    rw [flowFamily_g]
    rfl
  | inr e => exact e.elim

theorem exists_rule_jets (hn : 3 ≤ n) (T : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) [NeZero R] (P : Par) (high : Bool) (y : Site R R) (s : ℝ)
      (z : Sph n), |s| ≤ T →
      smoothBound (fun r x => (stateMap (flowPair hn P high y s z) r x : Amb n)) m D := by
  obtain ⟨C, hC, h⟩ := (flowFamily hn T).exists_smoothBound m
  exact ⟨C, hC, fun R _ P high y s z hs => h (Site R R ⊕ Empty) _ (ruleParam P high y s z)
    (ruleParam_mem hn P high y hs z) (stateMap_flowPair hn P high y T s z)⟩

theorem exists_rule_jac (hn : 3 ≤ n) (T : ℝ) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (R : ℕ) [NeZero R] (P : Par), P.Radii → P.k = k →
      ∀ (high : Bool) (y : Site R R) (s : ℝ) (z : Sph n), |s| ≤ T →
      ∀ q, A⁻¹ ≤ areaJac (stateMap (flowPair hn P high y s z)) q ∧
        areaJac (stateMap (flowPair hn P high y s z)) q ≤ A := by
  obtain ⟨C, hC, h⟩ := (flowFamily hn T).exists_areaJac_bounds
  refine ⟨C ^ ((2 * k + 1) ^ 2), one_le_pow₀ hC, fun R _ P hP hk high y s z hs q => ?_⟩
  refine h (Site R R ⊕ Empty) _ (ruleParam P high y s z) (ruleParam_mem hn P high y hs z)
    (stateMap_flowPair hn P high y T s z) ((ball y k).image Sum.inl) _ ?_ ?_ q
  · intro w hw
    cases w with
    | inl x =>
      have hx : x ∉ ball y k := fun hx => hw (Finset.mem_image_of_mem _ hx)
      have h0 : P.eta high y x = 0 := by
        refine P.etaFun_eq_zero hP high ?_
        rw [CompactPass.mem_ball_iff, siteMaxDist_comm'] at hx
        have := P.radius_le hP high
        omega
      change (flowFamily hn T).g (P.eta high y x * s, (z : Amb n)) = _
      rw [flowFamily_g, h0, zero_mul, flowSphere_zero]
    | inr e => exact e.elim
  · exact Finset.card_image_le.trans (card_ball_le y k)

theorem contDiffOn_rule {T s : ℝ} (hs : |s| ≤ T) (z : Sph n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialMap (stateMap (flowPair hn P high y s z)))
      (ambientChart Set.univ) :=
  (flowFamily hn T).contDiffOn_radialMap (ruleParam_mem hn P high y hs z)
    (stateMap_flowPair hn P high y T s z)

/-! ### The rule -/

/-- One terminal flow as a move rule. -/
@[expose] noncomputable def flowRule (centre : Site R R) (moving patch : Finset (Site R R))
    (weight : Config (Site R R) n → Sph n → ℝ) :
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
  fail w := weight w.1.1 w.2
  fineMap z := flowAt hn P high y (P.time high) z
  fibreMap _ _ := Equiv.refl _
  path z t r := (flowAt hn P high y (P.time high * t) z r.1, r.2)

variable {centre : Site R R} {moving patch : Finset (Site R R)}
  {weight : Config (Site R R) n → Sph n → ℝ}

omit [NeZero R] in
theorem flowRule_map (z : Sph n) :
    (flowRule hn P high y centre moving patch weight).map z =
      flowPair hn P high y (P.time high) z :=
  rfl

omit [NeZero R] in
theorem isSelector_flowRule (hm : Measurable fun w : Config (Site R R) n × Sph n => weight w.1 w.2)
    (h0 : ∀ q z, 0 ≤ weight q z) :
    (flowRule hn P high y centre moving patch weight).IsSelector := by
  have hsymm : Continuous fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
      (flowPair hn P high y (P.time high) w.1).symm w.2 := by
    have he : (fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
        (flowPair hn P high y (P.time high) w.1).symm w.2) =
        fun w => (flowAt hn P high y (-P.time high) w.1 w.2.1, w.2.2) := by
      funext w
      rw [flowPair_symm, flowPair_apply]
    rw [he]
    exact (continuous_flowAt hn P high y continuous_const continuous_fst
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hmap : Continuous fun w : Sph n × (Config (Site R R) n × Config Empty n) =>
      (flowAt hn P high y (P.time high) w.1 w.2.1, w.2.2) :=
    (continuous_flowAt hn P high y continuous_const continuous_fst
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hpath : Continuous fun w : Sph n × ℝ × (Config (Site R R) n × Config Empty n) =>
      (flowAt hn P high y (P.time high * w.2.1) w.1 w.2.2.1, w.2.2.2) :=
    (continuous_flowAt hn P high y (continuous_const.mul (continuous_fst.comp continuous_snd))
      continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hfail : Measurable fun w : (Config (Site R R) n × Config Empty n) × Sph n =>
      weight w.1.1 w.2 :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hreg : (flowRule hn P high y centre moving patch weight).MarkRegular :=
    ⟨inferInstanceAs (CompactSpace (Sph n)), hsymm, fun _ h => MoveKind.noConfusion h⟩
  refine ⟨fun _ => rfl, isProbabilityMeasure_sphUnif (by omega),
    inferInstanceAs (BorelSpace (Sph n)), hreg, ?_, ?_, ?_, ?_, fun w => ?_⟩
  · exact hfail
  · exact hmap.measurable
  · exact hsymm.measurable
  · exact hpath.measurable
  · exact h0 _ _

omit [NeZero R] in
theorem flowAt_far (hP : P.Radii) {x : Site R R} (h : P.radius high ≤ siteMaxDist x y) (s : ℝ)
    (z : Sph n) (q : Config (Site R R) n) : flowAt hn P high y s z q x = q x :=
  P.phi_far hn hP high h z s q

omit [NeZero R] in
theorem local_flowRule (hP : P.Radii) (hmp : moving ⊆ patch)
    (hmv : ∀ x, siteMaxDist x y < P.radius high → x ∈ moving)
    (hw : ∀ q q' : Config (Site R R) n, (∀ x ∈ patch, q x = q' x) →
      ∀ z, weight q z = weight q' z) :
    (flowRule hn P high y centre moving patch weight).Local := by
  refine ⟨hmp, fun r z x hx => ?_, fun r z e _ => e.elim, fun r r' hx _ => ⟨rfl, ?_, ?_, ?_⟩⟩
  · have hd : P.radius high ≤ siteMaxDist x y := not_lt.mp fun h => hx (hmv x h)
    exact flowAt_far hn P high y hP hd _ z r.1
  · exact fun z => hw _ _ hx z
  · intro z x h
    change flowSphere hn _ z (r.1 x) = flowSphere hn _ z (r'.1 x)
    rw [hx x (hmp h)]
  · intro z e
    exact e.elim

omit [NeZero R] in
theorem blockMaps_flowRule :
    (flowRule hn P high y centre moving patch weight).BlockMaps := by
  intro (z : Sph n)
  refine ⟨blockwise_flowPair hn P high y (P.time high) z, ?_⟩
  change Blockwise id noObs (flowPair hn P high y (P.time high) z).symm
  rw [flowPair_symm]
  exact blockwise_flowPair hn P high y _ z

omit [NeZero R] in
theorem rotationEquivariant_flowRule
    (hw : ∀ (a : Amb n ≃ₗᵢ[ℝ] Amb n) q z, weight (rotConfig a q) (rotSpin a z) = weight q z) :
    (flowRule hn P high y centre moving patch weight).RotationEquivariant := by
  intro a
  refine ⟨rotMark a, Bg.SphereUniform.proof n a, fun r z => ⟨rfl, rfl, ?_, ?_⟩⟩
  · exact hw a r.1 z
  · change (flowAt hn P high y (P.time high) (rotSpin a z) (rotConfig a r.1), rotConfig a r.2) =
      (rotConfig a (flowAt hn P high y (P.time high) z r.1), rotConfig a r.2)
    refine Prod.ext (funext fun x => ?_) rfl
    exact flowSphere_rot hn a _ z (r.1 x)

theorem smoothMaps_flowRule {B T : ℝ} (hT : |P.time high| ≤ T)
    (hj : ∀ (s : ℝ) (z : Sph n), |s| ≤ T →
      smoothBound (fun r x => (stateMap (flowPair hn P high y s z) r x : Amb n)) 10 B)
    (hA : ∀ (s : ℝ) (z : Sph n), |s| ≤ T → ∀ q,
      B⁻¹ ≤ areaJac (stateMap (flowPair hn P high y s z)) q ∧
        areaJac (stateMap (flowPair hn P high y s z)) q ≤ B)
    (hm : ∀ m : ℕ, ∃ D : ℝ, ∀ (s : ℝ) (z : Sph n), |s| ≤ T →
      smoothBound (fun r x => (stateMap (flowPair hn P high y s z) r x : Amb n)) m D) :
    (flowRule hn P high y centre moving patch weight).SmoothMaps B := by
  have hT' : |(-P.time high)| ≤ T := by rwa [abs_neg]
  have hs : ∀ z : Sph n,
      ((flowRule hn P high y centre moving patch weight).map z).symm =
        flowPair hn P high y (-P.time high) z := fun z => by
    rw [flowRule_map, flowPair_symm]
  refine ⟨fun (z : Sph n) => ?_, fun m => ?_⟩
  · dsimp only
    rw [hs z, flowRule_map]
    exact ⟨hj _ z hT, hj _ z hT', fun q => ⟨(hA _ z hT q).1, (hA _ z hT q).2,
      (hA _ z hT' q).1, (hA _ z hT' q).2⟩⟩
  · obtain ⟨D, hD⟩ := hm m
    refine ⟨D, fun (z : Sph n) => ?_⟩
    rw [hs z, flowRule_map]
    exact ⟨hD _ z hT, hD _ z hT'⟩

theorem weightBounds_flowRule {b B : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b) (h1 : ∀ q z, weight q z ≤ 1)
    (h9 : ∀ z : Sph n, smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      weight (fun x => r (.inl x)) z) 9 (B * b ^ B))
    (hm : ∀ m : ℕ, ∃ D : ℝ, ∀ z : Sph n, smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      weight (fun x => r (.inl x)) z) m D) :
    (flowRule hn P high y centre moving patch weight).WeightBounds b B := by
  have hbB : (1 : ℝ) ≤ b ^ B := Real.one_le_rpow hb (by linarith)
  refine ⟨?_, fun r z => (h1 _ _).trans hB, h9, hm⟩
  exact smoothBound_const 1 _ 9 (by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le hB hbB)

theorem pathMaps_flowRule {B T : ℝ} (hP : P.Radii) (h0T : 0 ≤ P.time high)
    (hT : P.time high ≤ T) (hB : 2 * P.time high ≤ B)
    (hmv : ∀ x, siteMaxDist x y < P.radius high → x ∈ moving)
    (hA : ∀ (s : ℝ) (z : Sph n), |s| ≤ T → ∀ q,
      areaJac (stateMap (flowPair hn P high y s z)) q ≤ B) :
    (flowRule hn P high y centre moving patch weight).PathMaps B := by
  have hfar : ∀ (x : Site R R), x ∉ moving → ∀ (s : ℝ) (z : Sph n) (q : Config (Site R R) n),
      flowAt hn P high y s z q x = q x := by
    intro x hx s z q
    exact flowAt_far hn P high y hP (not_lt.mp fun h => hx (hmv x h)) s z q
  have hts : ∀ t : ℝ, |t| ≤ 1 → |P.time high * t| ≤ T := by
    intro t ht
    rw [abs_mul, abs_of_nonneg h0T]
    exact (mul_le_of_le_one_right h0T ht).trans hT
  refine ⟨fun (z : Sph n) r => ⟨?_, ?_⟩, fun (z : Sph n) t h0 h1 => ?_,
    fun (z : Sph n) r w => ?_, fun (z : Sph n) r s t _ _ _ _ w => ?_⟩
  · change (flowAt hn P high y (P.time high * 0) z r.1, r.2) = r
    rw [mul_zero, flowAt_zero]
  · change (flowAt hn P high y (P.time high * 1) z r.1, r.2) =
      (flowAt hn P high y (P.time high) z r.1, r.2)
    rw [mul_one]
  · have ht : |t| ≤ 1 := by rwa [abs_of_nonneg h0]
    have h1' := hts t ht
    have h2' : |(-(P.time high * t))| ≤ T := by rwa [abs_neg]
    refine ⟨flowAt hn P high y (P.time high * t) z, fun _ => Equiv.refl _, fun r => ⟨rfl, ?_,
      fun x hx => hfar x hx _ z r.1, fun e _ => e.elim⟩, blockwise_flowPair hn P high y _ z, ?_,
      contDiffOn_rule hn P high y h1' z, ?_, ?_⟩
    · change (flowAt hn P high y (P.time high * -t) z r.1, r.2) =
        (flowPair hn P high y (P.time high * t) z).symm r
      rw [flowPair_symm, mul_neg]
      rfl
    · change Blockwise id noObs (flowPair hn P high y (P.time high * t) z).symm
      rw [flowPair_symm]
      exact blockwise_flowPair hn P high y _ z
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (radialMap (stateMap (flowPair hn P high y (P.time high * t) z).symm)) _
      rw [flowPair_symm]
      exact contDiffOn_rule hn P high y h2' z
    · intro r
      change areaJac (stateMap (flowPair hn P high y (P.time high * t) z).symm) r ≤ B
      rw [flowPair_symm]
      exact hA _ z h2' r
  all_goals
    have he : ∀ (x : Site R R) (t : ℝ) (r : Config (Site R R) n × Config Empty n),
        (joinState ((flowRule hn P high y centre moving patch weight).path z t r) (.inl x) :
          Amb n) = projectedFlow (P.eta high y x * P.time high) t z (r.1 x) := by
      intro x t r
      change (flowSphere hn (P.eta high y x * (P.time high * t)) z (r.1 x) : Amb n) = _
      rw [flowSphere_coe, projectedFlow_scale (P.eta high y x * P.time high), mul_assoc]
  · cases w with
    | inl x =>
      simp only [he]
      exact contDiff_projectedFlow _ _ _
    | inr e => exact e.elim
  · cases w with
    | inl x =>
      rw [he, he]
      have h1 : 0 ≤ P.eta high y x := P.etaFun_nonneg _ _
      have h2 : P.eta high y x ≤ 1 := P.etaFun_le_one _ _
      refine projectedFlow_lipschitz (mul_nonneg h1 h0T) ?_ _ _ s t
      have := mul_le_of_le_one_left h0T h2
      linarith
    | inr e => exact e.elim

end SigmaModel.CompactTerminalSelectors
