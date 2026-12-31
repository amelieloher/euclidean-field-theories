module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Pairs
public import SigmaModel.Proofs.Moves.TerminalSelectors.IndicatorWeight
public import SigmaModel.Proofs.Moves.TerminalSelectors.FlowEnergy
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The weights of the computed tests (P2:L1686–1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The set of the pairs of a field on the read set and a direction which pass the computed test is
closed. The weight of a direction is the smoothed indicator of this set. The switch of the
ordinary candidates is the smoothed indicator of a bound on the truncated weighted sum.
-/

public section

open SigmaModel.Compact SigmaModel.CapSmooth Set

namespace SigmaModel.CompactTerminalSelectors

variable {n R : ℕ} [NeZero R]

/-! ### Fields on a set of sites -/

/-- A field on a set of sites, completed by one spin. -/
@[expose] def lift (B : Finset (Site R R)) (z : Sph n) (p : Config B n) : Config (Site R R) n :=
  fun x => if h : x ∈ B then p ⟨x, h⟩ else z

omit [NeZero R] in
theorem lift_mem {B : Finset (Site R R)} {z : Sph n} {p : Config B n} (a : B) :
    lift B z p a.val = p a := dite_eq_left a.2

omit [NeZero R] in
theorem continuous_lift (B : Finset (Site R R)) :
    Continuous fun u : Config B n × Sph n => lift B u.2 u.1 := by
  refine continuous_pi fun x => ?_
  unfold lift
  by_cases h : x ∈ B
  · simp only [dite_eq_left h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [dite_eq_right h]
    exact continuous_snd

omit [NeZero R] in
theorem lift_rot (B : Finset (Site R R)) (a : Amb n ≃ₗᵢ[ℝ] Amb n) (z : Sph n) (p : Config B n) :
    lift B (rotSpin a z) (rotConfig a p) = rotConfig a (lift B z p) := by
  funext x
  by_cases h : x ∈ B
  · change lift B (rotSpin a z) (rotConfig a p) x = rotSpin a (lift B z p x)
    simp only [lift, dite_eq_left h]
    rfl
  · change lift B (rotSpin a z) (rotConfig a p) x = rotSpin a (lift B z p x)
    simp only [lift, dite_eq_right h]

/-! ### Continuity of the quantities read by the tests -/

variable (P : Par)

theorem core_subset_readSet (y : Site R R) :
    neighbourhood (ball y P.k) P.r ⊆ P.readSet y := by
  intro x hx
  obtain ⟨a, ha, h⟩ := MovesMixture.mem_nbhd.mp hx
  refine MovesMixture.mem_nbhd.mpr ⟨a, ?_, h.trans (Nat.le_succ _)⟩
  rw [CompactPass.mem_ball_iff] at ha ⊢
  omega

omit [NeZero R] in
theorem phi_disp (hn : 3 ≤ n) (high : Bool) (y x : Site R R) (z : Sph n) (t : ℝ)
    (p : Config (Site R R) n) : ‖(P.phi hn high y z t p x : Amb n) - p x‖ ≤ 2 * |t| := by
  rw [P.phi_coe]
  refine (flow_disp _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h0 := P.etaFun_nonneg high (siteMaxDist x y)
  have h1 := P.etaFun_le_one high (siteMaxDist x y)
  have : |P.eta high y x| ≤ 1 := by
    rw [Par.eta, abs_of_nonneg h0]
    exact h1
  linarith

/-- For short times the field and the flowed field are a pair the computed increment reads. -/
theorem incrementPairs_phi (hP : P.Radii) (hR : 3 ≤ R) (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (high : Bool) (y : Site R R) (z : Sph n) {t : ℝ} (ht : |t| ≤ τ / 48)
    {p : Config (Site R R) n}
    (hch : ∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y, siteDist a c = 1 →
      ‖(p a : Amb n) - p c‖ ≤ τ / 24) :
    (p, P.phi hn high y z t p) ∈ IncrementPairs (n := n) τ (ball y P.k) P.r := by
  refine ⟨fun x hx => ?_, fun e h1 h2 => ?_⟩
  · refine (P.phi_far hn hP high ?_ z t p).symm
    rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm'] at hx
    have := P.radius_le hP high
    omega
  · have hc := hch _ (core_subset_readSet P y h1) _ (core_subset_readSet P y h2)
      (siteDist_ends hR e)
    refine ⟨hc.trans_lt (by linarith), ?_⟩
    have d1 := phi_disp P hn high y e.1 z t p
    have d2 := phi_disp P hn high y e.tip z t p
    have key := norm_sub_le_norm_sub_add_norm_sub (P.phi hn high y z t p e.1 : Amb n) (p e.1)
      (P.phi hn high y z t p e.tip)
    have key' := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip)
      (P.phi hn high y z t p e.tip)
    rw [norm_sub_rev (p e.tip : Amb n)] at key'
    unfold chord
    linarith

/-- A computed increment is continuous along continuous pairs. -/
theorem continuousOn_increment {τ C agr : ℝ} {s l r : ℕ} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement τ C agr s l r U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) {α : Type*} [TopologicalSpace α] {K : Set α}
    {f g : α → Config (Site R R) n} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ v ∈ K, (f v, g v) ∈ IncrementPairs (n := n) τ A r) :
    ContinuousOn (fun v => Δ A (f v) (g v)) K := by
  have hsm := (hΔ A y hA).2.2.1.continuousOn
  set W : α → Config (Site R R ⊕ Site R R) n := fun v => Sum.elim (f v) (g v) with hW
  have hrep : ∀ v ∈ K, replaceOn A (W v) = (f v, g v) := by
    intro v hv
    refine Prod.ext rfl (funext fun x => ?_)
    change (if x ∈ A then g v x else f v x) = g v x
    split
    · rfl
    · next hx => exact (h v hv).1 x hx
  have hcont : ContinuousOn (fun v => fun i => (W v i : Amb n)) K := by
    refine continuousOn_pi.mpr fun i => ?_
    refine continuous_subtype_val.comp_continuousOn ?_
    rcases i with x | x
    · exact (continuous_apply x).comp_continuousOn hf
    · exact (continuous_apply x).comp_continuousOn hg
  have hmaps : MapsTo (fun v => fun i => (W v i : Amb n)) K
      (ambientChart {w | replaceOn A w ∈ IncrementPairs τ A r}) := by
    intro v hv
    refine ⟨fun i => CompactLocalCentres.spin_ne_zero (W v i), ?_⟩
    have he : (fun i => unitSpin (W v i : Amb n) (CompactLocalCentres.spin_ne_zero (W v i))) =
        W v := funext fun i => CompactLocalCentres.unitSpin_coe _ _
    rw [he]
    change replaceOn A (W v) ∈ IncrementPairs τ A r
    rw [hrep v hv]
    exact h v hv
  refine (hsm.comp hcont hmaps).congr fun v hv => ?_
  rw [Function.comp_apply, CompactLocalCentres.normalizedExtension_coe, hrep v hv]

omit [NeZero R] in
theorem continuous_power (y : Site R R) (m : ℕ) :
    Continuous fun q : Config (Site R R) n => Par.power q y m := by
  unfold Par.power Par.pairSum
  refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => ?_).div_const _
  split
  · refine Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num [Compact.p])
    exact ((continuous_subtype_val.comp (continuous_apply a)).sub
      (continuous_subtype_val.comp (continuous_apply c))).norm
  · exact continuous_const

theorem continuous_vloc (d : Tests) (y : Site R R) :
    Continuous (P.vloc d y : Config (Site R R) n → ℝ) := by
  unfold Par.vloc Par.pairSum
  refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => ?_).div_const _
  split
  · dsimp only
    split
    · refine continuous_const.mul ((CompactLaws.continuous_penalty d.penProfile d.δ).comp ?_)
      exact ((continuous_subtype_val.comp (continuous_apply a)).sub
        (continuous_subtype_val.comp (continuous_apply c))).norm
    · exact continuous_const
  · exact continuous_const

/-! ### The computed test is closed -/

theorem continuous_phi_lift (hn : 3 ≤ n) (high : Bool) (y : Site R R) (t : ℝ) :
    Continuous fun v : Config (P.readSet y) n × Sph n =>
      P.phi hn high y v.2 t (lift (P.readSet y) v.2 v.1) :=
  continuous_pi fun x => MovesInitialSelectors.continuous_flowSphere hn continuous_const
    continuous_snd ((continuous_apply x).comp (continuous_lift _))

/-- The pairs of a field on the read set and a direction which pass the computed test. -/
@[expose] def testSet (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) : Set (Config (P.readSet y) n × Sph n) :=
  {v | P.Good hn d Δ high y (lift (P.readSet y) v.2 v.1) v.2}

theorem isClosed_testSet (hP : P.Radii) (hR : 3 ≤ R) (hn : 3 ≤ n) {d : Tests} (hτ : 0 < d.τ)
    (hh : |P.h| ≤ d.τ / 48) {C agr : ℝ} {s : ℕ} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement d.τ C agr s P.k P.r U Δ) (high : Bool) (y : Site R R) :
    IsClosed (testSet P hn d Δ high y) := by
  set L : Config (P.readSet y) n × Sph n → Config (Site R R) n :=
    fun v => lift (P.readSet y) v.2 v.1 with hLdef
  have hL : Continuous L := continuous_lift _
  have hval : ∀ x : Site R R, Continuous fun v => (L v x : Amb n) := fun x =>
    continuous_subtype_val.comp ((continuous_apply x).comp hL)
  set K : Set (Config (P.readSet y) n × Sph n) := {v | ∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y,
    siteDist a c = 1 → ‖(L v a : Amb n) - L v c‖ ≤ d.τ / 24} with hKdef
  have hK : IsClosed K := by
    have e : K = ⋂ a ∈ P.readSet y, ⋂ c ∈ P.readSet y, ⋂ (_ : siteDist a c = 1),
        {v | ‖(L v a : Amb n) - L v c‖ ≤ d.τ / 24} := by
      ext v
      simp [hKdef]
    rw [e]
    exact isClosed_biInter fun a _ => isClosed_biInter fun c _ => isClosed_iInter fun _ =>
      isClosed_le ((hval a).sub (hval c)).norm continuous_const
  set D : Set (Config (P.readSet y) n × Sph n) := {v | ∀ x,
    ‖(P.phi hn high y v.2 (P.time high) (L v) x : Amb n) - L v x‖ ≤ d.τ / 48} with hDdef
  have hD : IsClosed D := by
    rw [hDdef, ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le (Continuous.norm ?_) continuous_const
    exact (continuous_subtype_val.comp ((continuous_apply x).comp
      (continuous_phi_lift P hn high y _))).sub (hval x)
  have hgam : ∀ t : ℝ, |t| ≤ d.τ / 48 →
      ContinuousOn (fun v => P.gamma hn d Δ high y v.2 (L v) t) K := by
    intro t ht
    unfold Par.gamma
    have h1 := continuousOn_increment hΔ (A := ball y P.k) (y := y) subset_rfl (K := K)
      hL.continuousOn (continuous_phi_lift P hn high y t).continuousOn
      fun v hv => incrementPairs_phi P hP hR hn hτ high y v.2 ht hv
    exact (h1.add ((continuous_vloc P d y).comp
      (continuous_phi_lift P hn high y t)).continuousOn).sub
        ((continuous_vloc P d y).comp hL).continuousOn
  have hh' : |-P.h| ≤ d.τ / 48 := by rwa [abs_neg]
  have h0 : |(0 : ℝ)| ≤ d.τ / 48 := by
    rw [abs_zero]
    positivity
  have hs : ContinuousOn (fun v => P.lam high * P.slope hn d Δ high y v.2 (L v)) K := by
    unfold Par.slope
    exact continuousOn_const.mul (((hgam _ hh).sub (hgam _ hh')).div_const _)
  have hc : ContinuousOn (fun v => P.lam high * P.curv hn d Δ high y v.2 (L v)) K := by
    unfold Par.curv
    exact continuousOn_const.mul ((((hgam _ hh).add (hgam _ hh')).sub
      (continuousOn_const.mul (hgam _ h0))).div_const _)
  have hlv : Continuous fun v => -3 * P.level high y (L v) := by
    unfold Par.level
    refine continuous_const.mul ?_
    cases high
    · exact continuous_const
    · exact continuous_const.mul ((continuous_power y _).comp hL)
  set M : Set (Config (P.readSet y) n × Sph n) := {v | high = true →
    3 * P.amin / 4 ≤ Par.power (L v) y P.l ∧ Par.power (L v) y P.l ≤ 11 * d.T ∧
      Par.power (L v) y (4 * P.l) ≤ 3 / 2 * P.Λ * Par.power (L v) y P.l} with hMdef
  have hM : IsClosed M := by
    have hp : ∀ m, Continuous fun v => Par.power (L v) y m := fun m =>
      (continuous_power y m).comp hL
    rw [hMdef]
    cases high
    · simp
    · simp only [forall_const]
      exact (isClosed_le continuous_const (hp _)).inter
        ((isClosed_le (hp _) continuous_const).inter
          (isClosed_le (hp _) (continuous_const.mul (hp _))))
  have e : testSet P hn d Δ high y =
      D ∩ M ∩ {v ∈ K | P.lam high * P.slope hn d Δ high y v.2 (L v) ≤
        P.b ^ (-1 / 2 : ℝ) / 2} ∩
      {v ∈ K | P.lam high * P.curv hn d Δ high y v.2 (L v) ≤ -3 * P.level high y (L v)} := by
    ext v
    constructor
    · intro hg
      exact ⟨⟨⟨hg.disp, hg.mass⟩, hg.chord, hg.slope_le⟩, hg.chord, hg.curv_le⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩
      exact ⟨h3, h1, h4, h5, h2⟩
  rw [e]
  exact ((hD.inter hM).inter (hK.isClosed_le hs continuousOn_const)).inter
    (hK.isClosed_le hc hlv.continuousOn)

/-! ### The weight of a direction -/

/-- The weight of the direction `z` for the candidate. -/
@[expose] noncomputable def dirWeight (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (q : Config (Site R R) n) (z : Sph n) : ℝ :=
  testWeight P.w (Subtype.val : P.readSet y → Site R R) (testSet P hn d Δ high y) q z

/-- A field near the read values passes the computed test. -/
theorem exists_good_of_near (hn : 3 ≤ n) {d : Tests}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ} {high : Bool}
    {y : Site R R} {q : Config (Site R R) n} {z : Sph n}
    (h : Near P.w (Subtype.val : P.readSet y → Site R R) (testSet P hn d Δ high y) q z) :
    ∃ p : Config (Site R R) n, (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) ∧
      P.Good hn d Δ high y p z := by
  obtain ⟨p, hp, hpq⟩ := h
  refine ⟨lift (P.readSet y) z p, fun a ha => ?_, hp⟩
  rw [lift_mem ⟨a, ha⟩]
  exact hpq ⟨a, ha⟩

/-! ### The switch -/

/-- The sites read by the switch over `I`. -/
@[expose] def switchRead (d : Tests) (I : Finset (Site R R)) : Finset (Site R R) :=
  neighbourhood I (d.rcut + 2)

theorem switchSet_subset (d : Tests) {I : Finset (Site R R)} {x : Site R R} (hx : x ∈ I) :
    switchSet d x ⊆ switchRead d I := by
  intro a ha
  obtain ⟨c, hc, h⟩ := MovesMixture.mem_nbhd.mp ha
  rw [Finset.mem_singleton] at hc
  subst hc
  exact MovesMixture.mem_nbhd.mpr ⟨_, hx, h⟩

omit [NeZero R] in
theorem ezeroPair_congr [NeZero R] (d : Tests) (x : Site R R) {q q' : Config (Site R R) n}
    (h : ∀ a ∈ switchSet d x, q a = q' a) : ezeroPair d x q = ezeroPair d x q' := by
  unfold ezeroPair Par.pairSum
  refine congrArg (· / 2) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_)
  dsimp only
  rw [h a ha, h c hc]

/-- The fields on the sites near `I` whose truncated weighted sums on `I` are at most `7T/2`. -/
@[expose] def switchTest (d : Tests) (base : Sph n) (I : Finset (Site R R)) :
    Set (Config (switchRead d I) n × PUnit.{1}) :=
  {v | ∀ x ∈ I, ezeroPair d x (lift (switchRead d I) base v.1) ≤ 7 / 2 * d.T}

theorem continuous_ezeroPair (d : Tests) (x : Site R R) :
    Continuous fun q : Config (Site R R) n => ezeroPair d x q := by
  unfold ezeroPair Par.pairSum ezeroTerm
  refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ => ?_).div_const _
  split
  · dsimp only
    split
    · refine continuous_const.mul ((continuous_gcut d).comp ?_)
      exact ((continuous_subtype_val.comp (continuous_apply a)).sub
        (continuous_subtype_val.comp (continuous_apply c))).norm
    · exact continuous_const
  · exact continuous_const

theorem isClosed_switchTest (d : Tests) (base : Sph n) (I : Finset (Site R R)) :
    IsClosed (switchTest d base I) := by
  have e : switchTest d base I =
      ⋂ x ∈ I, {v | ezeroPair d x (lift (switchRead d I) base v.1) ≤ 7 / 2 * d.T} := by
    ext v
    simp [switchTest]
  rw [e]
  exact isClosed_biInter fun x _ => isClosed_le ((continuous_ezeroPair d x).comp
    ((continuous_lift _).comp (continuous_fst.prodMk continuous_const))) continuous_const

/-- The switch over `I`. -/
@[expose] noncomputable def switchWeight (w : ℝ) (d : Tests) (base : Sph n)
    (I : Finset (Site R R)) (q : Config (Site R R) n) : ℝ :=
  testWeight w (Subtype.val : switchRead d I → Site R R) (switchTest d base I) q PUnit.unit

variable {w : ℝ} {d : Tests} {base : Sph n} {I : Finset (Site R R)} {q : Config (Site R R) n}

theorem switchWeight_nonneg (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) :
    0 ≤ switchWeight w d base I q :=
  testWeight_nonneg hn hw hw1 _ _

theorem switchWeight_le_one (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) :
    switchWeight w d base I q ≤ 1 :=
  testWeight_le_one hn hw hw1 (isClosed_switchTest d base I) _ _

/-- Where the switch is on, the truncated sums are below `3.8 T`. -/
theorem ezero_le_of_switch {E : ℝ}
    (hE : ∀ x (q q' : Config (Site R R) n), (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ E)
    (hET : E ≤ d.T / 4)
    (h : Near w (Subtype.val : switchRead d I → Site R R) (switchTest d base I) q PUnit.unit) :
    ∀ x ∈ I, ezeroPair d x q ≤ (3.8 : ℝ) * d.T := by
  intro x hx
  obtain ⟨p, hp, hpq⟩ := h
  have h1 := hE x q (lift (switchRead d I) base p) fun a ha => by
    have ha' := switchSet_subset d hx ha
    rw [lift_mem ⟨a, ha'⟩, norm_sub_rev]
    exact hpq ⟨a, ha'⟩
  have h2 : ezeroPair d x (lift (switchRead d I) base p) ≤ 7 / 2 * d.T := hp x hx
  have h3 := (abs_le.mp h1).2
  have h4 : 0 ≤ E := (abs_nonneg _).trans h1
  linarith

/-- Where the truncated sums are at most `3T` the switch is one. -/
theorem switchWeight_eq_one (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) {E : ℝ}
    (hE : ∀ x (q q' : Config (Site R R) n), (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ E)
    (hET : E ≤ d.T / 4) (h : ∀ x ∈ I, ezeroPair d x q ≤ 3 * d.T) :
    switchWeight w d base I q = 1 := by
  refine testWeight_eq_one hn hw hw1 fun p hp x hx => ?_
  have h1 := hE x (lift (switchRead d I) base p) q fun a ha => by
    have ha' := switchSet_subset d hx ha
    rw [lift_mem ⟨a, ha'⟩]
    exact hp ⟨a, ha'⟩
  have h3 := (abs_le.mp h1).2
  have h4 : 0 ≤ E := (abs_nonneg _).trans h1
  have h5 := h x hx
  change ezeroPair d x (lift (switchRead d I) base p) ≤ 7 / 2 * d.T
  linarith

end SigmaModel.CompactTerminalSelectors
