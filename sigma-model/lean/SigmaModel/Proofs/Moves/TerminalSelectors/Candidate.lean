module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Compare
public import SigmaModel.Proofs.Moves.TerminalSelectors.FlowRule
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSmooth
public import SigmaModel.Proofs.Moves.Flow.PowerCertificate

/-!
# One terminal candidate and its certificates (P2:L1686–1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The selection weight is the weight of the direction times the switch over a set `I`. On the
closed support the computed test holds near the field and the truncated weighted sums on `I` are
below `3.8 T`. This gives the chord margin, the descent, the descent along the path and the spin
certificate of the rule.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.CapSmooth Set

namespace SigmaModel.CompactTerminalSelectors

open SigmaModel.MovesInitialSelectors SigmaModel.MovesMixture

variable {n R : ℕ} [NeZero R]

/-- The selection weight of a candidate. -/
@[expose] noncomputable def candWeight (P : Par) (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (base : Sph n)
    (high : Bool) (y : Site R R) (I : Finset (Site R R)) (q : Config (Site R R) n)
    (z : Sph n) : ℝ :=
  dirWeight P hn d Δ high y q z * switchWeight P.w d base I q

/-- What the closed support of a candidate says of the field and the direction. -/
structure Supported (P : Par) (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (I : Finset (Site R R)) (q : Config (Site R R) n) (z : Sph n) : Prop where
  good : ∃ p : Config (Site R R) n, (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) ∧
    P.Good hn d Δ high y p z
  ezero : ∀ x ∈ I, ezeroPair d x q ≤ (3.8 : ℝ) * d.T

/-- The conclusions of the weak tests along the flow about `y`. -/
@[expose] def WeakConclusion (P : Par) (hn : 3 ≤ n) (d : Tests)
    (U : Config (Site R R) n → ℝ) (Cflow hpath : ℝ) (high : Bool) (y : Site R R) (z : Sph n)
    (q : Config (Site R R) n) : Prop :=
  (∀ t, 0 ≤ t → t ≤ 1 →
    spinEnergy d U (P.phi hn high y z (P.time high * t) q) - spinEnergy d U q ≤
      Cflow * P.b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2 ∧
    ∀ x, ‖(P.phi hn high y z (P.time high * t) q x : Amb n) - q x‖ ≤ d.τ / 64) ∧
  spinEnergy d U (P.phi hn high y z (P.time high) q) - spinEnergy d U q ≤ -hpath / 2 ∧
  PathRise d q (fun t => P.phi hn high y z (P.time high * t) q) ∧
  if high then
    decreasesCertificate d.rate (2 * P.radius high + 1) (ball y (P.radius high)) q
      (P.phi hn high y z (P.time high) q)
  else localPowerVariation q (P.phi hn high y z (P.time high) q) (ball y (P.radius high)) ≤
    d.T / 8

/-- The descent of the power certificate applies to every full weighted energy. -/
theorem weighted_decrease (hR : 3 ≤ R) {rate : ℝ} (hrate : 0 ≤ rate) {y : Site R R} {k : ℕ}
    {q q' : Config (Site R R) n} (hfix : ∀ x ∉ ball y k, q' x = q x)
    (hcert : decreasesCertificate rate (2 * k + 1) (ball y k) q q') :
    ∀ x, weightedEnergy rate q' x ≤ weightedEnergy rate q x := by
  apply CompactPowerCertificate.proof n R hR rate (2 * k + 1) hrate q q' (ball y k) y
  · exact fun x hx => (hfix x hx).symm
  · intro e he
    have ht := siteDist_ends hR e
    have h₁ := Bg.PathGeometry.dist_triangle y e.1 e.tip
    have h₂ := Bg.PathGeometry.dist_triangle y e.tip e.1
    rw [Bg.PathGeometry.dist_comm e.tip e.1] at h₂
    have hmax (x : Site R R) (hx : x ∈ ball y k) : siteDist y x ≤ 2 * k := by
      have h := (CompactPass.mem_ball_iff y x k).mp hx
      exact (siteDist_le_two_mul y x).trans (by omega)
    unfold bondDistance
    rcases he with he | he <;> have := hmax _ he <;> omega
  · exact hcert

variable {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s) (base : Sph n) (high : Bool)
  (y : Site R R) (I : Finset (Site R R))
include S

/-! ### The weight -/

theorem Setup.h_abs : |P.h| ≤ d.τ / 48 := by
  rw [abs_of_nonneg (by rw [S.h_eq]; exact (Real.exp_pos _).le)]
  exact S.h_tau.trans (by have := S.tau_pos; linarith)

theorem Setup.closed_testSet : IsClosed (testSet P S.dim d Δ high y) :=
  isClosed_testSet P S.radii S.side S.dim S.tau_pos S.h_abs S.inc high y

theorem Setup.w_le_one : P.w ≤ 1 :=
  S.w_tau.trans (by have := S.tau_lt; have := S.tau_pos; linarith)

theorem candWeight_nonneg (q : Config (Site R R) n) (z : Sph n) :
    0 ≤ candWeight P S.dim d Δ base high y I q z := by
  have hn0 : 0 < n := by have := S.dim; omega
  exact mul_nonneg (testWeight_nonneg hn0 S.w_pos S.w_le_one _ _)
    (switchWeight_nonneg hn0 S.w_pos S.w_le_one)

theorem candWeight_le_one (q : Config (Site R R) n) (z : Sph n) :
    candWeight P S.dim d Δ base high y I q z ≤ 1 := by
  have hn0 : 0 < n := by have := S.dim; omega
  exact (mul_le_mul (testWeight_le_one hn0 S.w_pos S.w_le_one (S.closed_testSet high y) _ _)
    (switchWeight_le_one hn0 S.w_pos S.w_le_one) (switchWeight_nonneg hn0 S.w_pos S.w_le_one)
    zero_le_one).trans_eq (one_mul 1)

theorem measurable_candWeight :
    Measurable fun u : Config (Site R R) n × Sph n =>
      candWeight P S.dim d Δ base high y I u.1 u.2 := by
  have hn0 : 0 < n := by have := S.dim; omega
  unfold candWeight dirWeight switchWeight
  exact (measurable_testWeight hn0 (S.closed_testSet high y)).mul
    ((measurable_testWeight_at hn0 (isClosed_switchTest d base I) PUnit.unit).comp
      measurable_fst)

omit S in
theorem candWeight_congr (hn : 3 ≤ n) {q q' : Config (Site R R) n}
    (h1 : ∀ a ∈ P.readSet y, q a = q' a) (h2 : ∀ a ∈ switchRead d I, q a = q' a) (z : Sph n) :
    candWeight P hn d Δ base high y I q z = candWeight P hn d Δ base high y I q' z := by
  unfold candWeight dirWeight switchWeight
  rw [testWeight_congr (fun a => h1 a.val a.2) z,
    testWeight_congr (ι := (Subtype.val : switchRead d I → Site R R)) (q := q) (q' := q')
      (fun a => h2 a.val a.2)]

/-! ### Rotations -/

theorem good_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) {p : Config (Site R R) n} {z : Sph n}
    (hg : P.Good S.dim d Δ high y p z) :
    P.Good S.dim d Δ high y (rotConfig a p) (rotSpin a z) := by
  have hτ := S.tau_pos
  have hcoe : ∀ (f : Config (Site R R) n) (x y' : Site R R),
      ‖(rotConfig a f x : Amb n) - rotConfig a f y'‖ = ‖(f x : Amb n) - f y'‖ := by
    intro f x y'
    change ‖a (f x) - a (f y')‖ = _
    rw [← map_sub, a.norm_map]
  have hphi : ∀ t, P.phi S.dim high y (rotSpin a z) t (rotConfig a p) =
      rotConfig a (P.phi S.dim high y z t p) := fun t => P.phi_rot S.dim high y a z t p
  have hpow : ∀ m, Par.power (rotConfig a p) y m = Par.power p y m := by
    intro m
    unfold Par.power
    simp only [hcoe]
  have hvloc : ∀ f : Config (Site R R) n, P.vloc d y (rotConfig a f) = P.vloc d y f := by
    intro f
    unfold Par.vloc
    simp only [hcoe]
  have hgam : ∀ t : ℝ, |t| ≤ d.τ / 48 →
      P.gamma S.dim d Δ high y (rotSpin a z) (rotConfig a p) t =
        P.gamma S.dim d Δ high y z p t := by
    intro t ht
    unfold Par.gamma
    have hmem : (p, P.phi S.dim high y z t p) ∈
        IncrementPairs (n := n) d.τ (ball y P.k) P.r :=
      incrementPairs_phi P S.radii S.side S.dim hτ high y z ht hg.chord
    rw [hphi, hvloc, hvloc, (S.inc (ball y P.k) y subset_rfl).2.1 _ hmem a]
  have h0 : |(0 : ℝ)| ≤ d.τ / 48 := by
    rw [abs_zero]
    positivity
  have h1 := S.h_abs
  have h2 : |-P.h| ≤ d.τ / 48 := by rwa [abs_neg]
  have hsl : P.slope S.dim d Δ high y (rotSpin a z) (rotConfig a p) =
      P.slope S.dim d Δ high y z p := by
    unfold Par.slope
    rw [hgam _ h1, hgam _ h2]
  have hcu : P.curv S.dim d Δ high y (rotSpin a z) (rotConfig a p) =
      P.curv S.dim d Δ high y z p := by
    unfold Par.curv
    rw [hgam _ h1, hgam _ h2, hgam _ h0]
  have hlv : P.level high y (rotConfig a p) = P.level high y p := by
    unfold Par.level
    rw [hpow]
  refine ⟨fun x hx y' hy' h => ?_, fun x => ?_, ?_, ?_, fun hh => ?_⟩
  · rw [hcoe]
    exact hg.chord x hx y' hy' h
  · rw [hphi]
    change ‖a (P.phi S.dim high y z (P.time high) p x) - a (p x)‖ ≤ _
    rw [← map_sub, a.norm_map]
    exact hg.disp x
  · rw [hsl]
    exact hg.slope_le
  · rw [hcu, hlv]
    exact hg.curv_le
  · rw [hpow, hpow]
    exact hg.mass hh

theorem candWeight_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) (z : Sph n) :
    candWeight P S.dim d Δ base high y I (rotConfig a q) (rotSpin a z) =
      candWeight P S.dim d Δ base high y I q z := by
  have hn0 : 0 < n := by have := S.dim; omega
  unfold candWeight
  congr 1
  · refine testWeight_rot hn0 (S.closed_testSet high y) a (fun p => ?_) q
    change P.Good S.dim d Δ high y (lift (P.readSet y) (rotSpin a z) (rotConfig a p))
      (rotSpin a z) ↔ P.Good S.dim d Δ high y (lift (P.readSet y) z p) z
    rw [lift_rot]
    refine ⟨fun h => ?_, fun h => good_rot S high y a h⟩
    have h' := good_rot S high y a.symm h
    have e1 : rotConfig a.symm (rotConfig a (lift (P.readSet y) z p)) =
        lift (P.readSet y) z p :=
      funext fun x => Subtype.ext (a.symm_apply_apply _)
    have e2 : rotSpin a.symm (rotSpin a z) = z := Subtype.ext (a.symm_apply_apply _)
    rwa [e1, e2] at h'
  · unfold switchWeight
    refine testWeight_rot hn0 (isClosed_switchTest d base I) a (fun p => ?_) q
    have key : ∀ x ∈ I, ezeroPair d x (lift (switchRead d I) base (rotConfig a p)) =
        ezeroPair d x (lift (switchRead d I) base p) := by
      intro x hx
      have h2 : ∀ f : Config (Site R R) n, ezeroPair d x (rotConfig a f) = ezeroPair d x f := by
        intro f
        have hcoe : ∀ u v : Site R R,
            ‖(rotConfig a f u : Amb n) - rotConfig a f v‖ = ‖(f u : Amb n) - f v‖ := by
          intro u v
          change ‖a (f u) - a (f v)‖ = _
          rw [← map_sub, a.norm_map]
        unfold ezeroPair
        simp only [hcoe]
      rw [← h2 (lift (switchRead d I) base p)]
      refine ezeroPair_congr d x fun u hu => ?_
      have hu' := switchSet_subset d hx hu
      change lift (switchRead d I) base (rotConfig a p) u =
        rotSpin a (lift (switchRead d I) base p u)
      rw [lift_mem ⟨u, hu'⟩, lift_mem ⟨u, hu'⟩]
      rfl
    change (∀ x ∈ I, ezeroPair d x (lift (switchRead d I) base (rotConfig a p)) ≤ 7 / 2 * d.T) ↔
      ∀ x ∈ I, ezeroPair d x (lift (switchRead d I) base p) ≤ 7 / 2 * d.T
    exact forall₂_congr fun x hx => by rw [key x hx]

/-! ### The jets of the weight -/

omit S [NeZero R] in
theorem exists_candWeight_jets {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (R : ℕ) [NeZero R] (P : Par) (d : Tests) {U : Config (Site R R) n → ℝ}
      {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
      {C CG c agr : ℝ} {s : ℕ} (_ : Setup P d U Δ C CG c agr s) (base : Sph n) (high : Bool)
      (y : Site R R) (I : Finset (Site R R)) (z : Sph n),
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
          candWeight P hn d Δ base high y I (fun x => r (.inl x)) z) m
        (2 ^ m * ((((P.readSet y).card : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m *
          ((((switchRead d I).card : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m) := by
  obtain ⟨E, hE, h⟩ := exists_testWeight_jets (n := n) (by omega) m
  refine ⟨E, hE, fun R _ P d U Δ C CG c agr s S base high y I z => ?_⟩
  have hw := S.w_pos
  have h1 := h (Site R R ⊕ Empty) (P.readSet y) (Sph n) P.w hw S.w_le_one
    (fun x => .inl x.val) (testSet P S.dim d Δ high y) (S.closed_testSet high y) z
  have h2 := h (Site R R ⊕ Empty) (switchRead d I) PUnit.{1} P.w hw S.w_le_one
    (fun x => .inl x.val) (switchTest d base I) (isClosed_switchTest d base I) PUnit.unit
  rw [Fintype.card_coe] at h1 h2
  have hpos : ∀ a : ℝ, 0 ≤ a → 0 ≤ ((a + 1) * (E / P.w ^ (n + 2))) ^ m := fun a ha =>
    pow_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) (pow_nonneg hw.le _))) _
  exact MovesMixture.smoothBound_mul h1 h2 (hpos _ (Nat.cast_nonneg _))
    (hpos _ (Nat.cast_nonneg _))

/-! ### The closed support -/

variable {centre : Site R R} {moving patch : Finset (Site R R)}

theorem supported_of_mem_support {E : ℝ}
    (hE : ∀ x (q q' : Config (Site R R) n), (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ P.w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ E)
    (hET : E ≤ d.T / 4) {r : Config (Site R R) n × Config Empty n} {z : Sph n}
    (h : (r, (z : (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).Mark)) ∈
      (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).support) :
    Supported P S.dim d Δ high y I r.1 z := by
  have hn0 : 0 < n := by have := S.dim; omega
  have h' : (r, z) ∈ closure {u : (Config (Site R R) n × Config Empty n) × Sph n |
      0 < candWeight P S.dim d Δ base high y I u.1.1 u.2} := h
  have hq : Continuous fun u : (Config (Site R R) n × Config Empty n) × Sph n => u.1.1 :=
    continuous_fst.comp continuous_fst
  have hpos : ∀ u : (Config (Site R R) n × Config Empty n) × Sph n,
      0 < candWeight P S.dim d Δ base high y I u.1.1 u.2 →
      0 < dirWeight P S.dim d Δ high y u.1.1 u.2 ∧ 0 < switchWeight P.w d base I u.1.1 := by
    intro u hu
    have h1 : 0 ≤ dirWeight P S.dim d Δ high y u.1.1 u.2 :=
      testWeight_nonneg hn0 S.w_pos S.w_le_one _ _
    have h2 : 0 ≤ switchWeight P.w d base I u.1.1 :=
      switchWeight_nonneg hn0 S.w_pos S.w_le_one
    exact ⟨pos_of_mul_pos_left hu h2, pos_of_mul_pos_right hu h1⟩
  constructor
  · have hd : (r, z) ∈ closure {u : (Config (Site R R) n × Config Empty n) × Sph n |
        0 < testWeight P.w (Subtype.val : P.readSet y → Site R R) (testSet P S.dim d Δ high y)
          u.1.1 u.2} := closure_mono (fun u hu => (hpos u hu).1) h'
    have hnear := near_of_mem_closure S.w_pos (S.closed_testSet high y) hq continuous_snd hd
    exact exists_good_of_near P S.dim hnear
  · have hs : (r, z) ∈ closure {u : (Config (Site R R) n × Config Empty n) × Sph n |
        0 < testWeight P.w (Subtype.val : switchRead d I → Site R R) (switchTest d base I)
          u.1.1 PUnit.unit} := closure_mono (fun u hu => (hpos u hu).2) h'
    have hnear := near_of_mem_closure S.w_pos (isClosed_switchTest d base I) hq
      (z := fun _ => PUnit.unit.{1}) continuous_const hs
    exact ezero_le_of_switch hE hET hnear

theorem chords_of_supported {z : Sph n} {q : Config (Site R R) n}
    (h : Supported P S.dim d Δ high y I q z) {e : Bond R} (h1 : e.1 ∈ P.readSet y)
    (h2 : e.tip ∈ P.readSet y) : chord q e ≤ d.τ / 24 + 2 * P.w := by
  obtain ⟨p, hpq, hg⟩ := h.good
  have h3 := hg.chord _ h1 _ h2 (siteDist_ends S.side e)
  have h4 := hpq _ h1
  have h5 := hpq _ h2
  unfold chord
  have k1 := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb n) (p e.1) (q e.tip)
  have k2 := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip) (q e.tip)
  rw [norm_sub_rev (q e.1 : Amb n) (p e.1)] at k1
  linarith

theorem disp_of_supported (hw : (Real.exp (2 * |P.time high|) + 1) * P.w ≤ d.τ / 96)
    {z : Sph n} {q : Config (Site R R) n} (h : Supported P S.dim d Δ high y I q z)
    (x : Site R R) : ‖(P.phi S.dim high y z (P.time high) q x : Amb n) - q x‖ ≤ d.τ / 32 := by
  have hτ := S.tau_pos
  by_cases hx : P.radius high ≤ siteMaxDist x y
  · rw [P.phi_far S.dim S.radii high hx, sub_self, norm_zero]
    linarith
  · have hxr : x ∈ P.readSet y := by
      refine P.ball_subset_readSet y (m := P.k) (by omega) ?_
      rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
      have := P.radius_le S.radii high
      omega
    obtain ⟨p, hpq, hg⟩ := h.good
    have h1 := hg.disp x
    have h2 := hpq x hxr
    have h3 : ‖(P.phi S.dim high y z (P.time high) q x : Amb n) -
        P.phi S.dim high y z (P.time high) p x‖ ≤ Real.exp (2 * |P.time high|) * P.w := by
      rw [P.phi_coe, P.phi_coe]
      refine (flow_lip_exp _ _ _ _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
        (Real.exp_pos _).le)
      · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        have k1 : 0 ≤ P.eta high y x := P.etaFun_nonneg _ _
        have k2 : P.eta high y x ≤ 1 := P.etaFun_le_one _ _
        rw [abs_mul, abs_of_nonneg k1]
        exact mul_le_of_le_one_left (abs_nonneg _) k2
      · rw [norm_sub_rev]
        exact h2
    have k1 := norm_sub_le_norm_sub_add_norm_sub
      (P.phi S.dim high y z (P.time high) q x : Amb n)
      (P.phi S.dim high y z (P.time high) p x) (q x)
    have k2 := norm_sub_le_norm_sub_add_norm_sub
      (P.phi S.dim high y z (P.time high) p x : Amb n) (p x) (q x)
    linarith

/-! ### The certificates -/

theorem chordMargin_cand (hw : (Real.exp (2 * |P.time high|) + 1) * P.w ≤ d.τ / 96)
    (hsup : ∀ (r : Config (Site R R) n × Config Empty n) (z : Sph n),
      (r, (z : (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).Mark)) ∈
        (flowRule S.dim P high y centre moving patch
          (candWeight P S.dim d Δ base high y I)).support →
      Supported P S.dim d Δ high y I r.1 z) :
    (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).ChordMargin d.τ := by
  intro r (z : Sph n) hs e
  have h := hsup r z hs
  change (r.1 e.1 = P.phi S.dim high y z (P.time high) r.1 e.1 ∧
      r.1 e.tip = P.phi S.dim high y z (P.time high) r.1 e.tip) ∨
    (chord r.1 e ≤ d.τ / 8 ∧ chord (P.phi S.dim high y z (P.time high) r.1) e ≤ d.τ / 8)
  by_cases he : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
  · right
    have hr := ends_mem_readSet P S.side y e he
    have h1 := chords_of_supported S high y I h hr.1 hr.2
    have h2 := disp_of_supported S high y I hw h e.1
    have h3 := disp_of_supported S high y I hw h e.tip
    have hτ := S.tau_pos
    have hwτ := S.w_tau
    refine ⟨h1.trans (by linarith), ?_⟩
    unfold chord at h1 ⊢
    have k1 := norm_sub_le_norm_sub_add_norm_sub
      (P.phi S.dim high y z (P.time high) r.1 e.1 : Amb n) (r.1 e.1)
      (P.phi S.dim high y z (P.time high) r.1 e.tip)
    have k2 := norm_sub_le_norm_sub_add_norm_sub (r.1 e.1 : Amb n) (r.1 e.tip)
      (P.phi S.dim high y z (P.time high) r.1 e.tip)
    rw [norm_sub_rev (r.1 e.tip : Amb n)] at k2
    linarith
  · left
    have h1 := not_or.mp he
    exact ⟨(phi_off P S.radii S.dim high h1.1 z _ r.1).symm,
      (phi_off P S.radii S.dim high h1.2 z _ r.1).symm⟩

omit S [NeZero R] in
theorem mem_chart_iff_of_margin {τ : ℝ} (hτ : 0 < τ) {q q' : Config (Site R R) n}
    (h : ∀ e : Bond R, (q e.1 = q' e.1 ∧ q e.tip = q' e.tip) ∨
      (chord q e ≤ τ / 8 ∧ chord q' e ≤ τ / 8)) : q ∈ chart τ ↔ q' ∈ chart τ := by
  refine forall_congr' fun e => ?_
  rcases h e with h | h
  · unfold chord
    rw [h.1, h.2]
  · exact ⟨fun _ => h.2.trans_lt (by linarith), fun _ => h.1.trans_lt (by linarith)⟩

variable {Cflow hpath : ℝ}

theorem descends_cand
    (hsup : ∀ (r : Config (Site R R) n × Config Empty n) (z : Sph n),
      (r, (z : (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).Mark)) ∈
        (flowRule S.dim P high y centre moving patch
          (candWeight P S.dim d Δ base high y I)).support →
      Supported P S.dim d Δ high y I r.1 z)
    (hcm : (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).ChordMargin d.τ)
    (hweak : ∀ (q : Config (Site R R) n) (z : Sph n), q ∈ chart d.τ →
      Supported P S.dim d Δ high y I q z →
      WeakConclusion P S.dim d U Cflow hpath high y z q) :
    (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).Descends (spinEnergy d U ∘ Prod.fst)
      {r | r.1 ∈ chart d.τ} (hpath / 2) := by
  intro r (z : Sph n) hs hr
  have hiff := mem_chart_iff_of_margin S.tau_pos (hcm r z hs)
  have h1 : r.1 ∈ chart d.τ := hr.elim id hiff.mpr
  refine ⟨h1, hiff.mp h1, ?_⟩
  have key := (hweak r.1 z h1 (hsup r z hs)).2.1
  change spinEnergy d U (P.phi S.dim high y z (P.time high) r.1) - spinEnergy d U r.1 ≤
    -(hpath / 2)
  linarith

theorem pathDescent_cand
    (hsup : ∀ (r : Config (Site R R) n × Config Empty n) (z : Sph n),
      (r, (z : (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).Mark)) ∈
        (flowRule S.dim P high y centre moving patch
          (candWeight P S.dim d Δ base high y I)).support →
      Supported P S.dim d Δ high y I r.1 z)
    (hcm : (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).ChordMargin d.τ)
    (hweak : ∀ (q : Config (Site R R) n) (z : Sph n), q ∈ chart d.τ →
      Supported P S.dim d Δ high y I q z →
      WeakConclusion P S.dim d U Cflow hpath high y z q)
    {B : ℝ} (hB : Cflow ≤ B) (hb : 0 ≤ P.b) :
    (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).PathDescent (spinEnergy d U ∘ Prod.fst)
      {r | r.1 ∈ chart d.τ} P.b B hpath := by
  intro r (z : Sph n) hs hr t h0 h1
  have hiff := mem_chart_iff_of_margin S.tau_pos (hcm r z hs)
  have hq : r.1 ∈ chart d.τ := hr.elim id hiff.mpr
  have h := hsup r z hs
  have key := (hweak r.1 z hq h).1 t h0 h1
  change P.phi S.dim high y z (P.time high * t) r.1 ∈ chart d.τ ∧
    spinEnergy d U (P.phi S.dim high y z (P.time high * t) r.1) - spinEnergy d U r.1 ≤
      B * P.b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2
  refine ⟨fun e => ?_, key.1.trans (sub_le_sub_right ?_ _)⟩
  · by_cases he : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
    · have hr' := ends_mem_readSet P S.side y e he
      have c1 := chords_of_supported S high y I h hr'.1 hr'.2
      have c2 := key.2 e.1
      have c3 := key.2 e.tip
      have hτ := S.tau_pos
      have hwτ := S.w_tau
      unfold chord at c1 ⊢
      have k1 := norm_sub_le_norm_sub_add_norm_sub
        (P.phi S.dim high y z (P.time high * t) r.1 e.1 : Amb n) (r.1 e.1)
        (P.phi S.dim high y z (P.time high * t) r.1 e.tip)
      have k2 := norm_sub_le_norm_sub_add_norm_sub (r.1 e.1 : Amb n) (r.1 e.tip)
        (P.phi S.dim high y z (P.time high * t) r.1 e.tip)
      rw [norm_sub_rev (r.1 e.tip : Amb n)] at k2
      linarith
    · have h2 := not_or.mp he
      unfold chord
      rw [phi_off P S.radii S.dim high h2.1, phi_off P S.radii S.dim high h2.2]
      exact hq e
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hb _)) h0

theorem spinMoves_cand
    (hsup : ∀ (r : Config (Site R R) n × Config Empty n) (z : Sph n),
      (r, (z : (flowRule S.dim P high y centre moving patch
        (candWeight P S.dim d Δ base high y I)).Mark)) ∈
        (flowRule S.dim P high y centre moving patch
          (candWeight P S.dim d Δ base high y I)).support →
      Supported P S.dim d Δ high y I r.1 z)
    (hweak : ∀ (q : Config (Site R R) n) (z : Sph n), q ∈ chart d.τ →
      Supported P S.dim d Δ high y I q z →
      WeakConclusion P S.dim d U Cflow hpath high y z q)
    {kf Dsw : ℕ} (hkf : P.k ≤ kf) (hy : y ∈ moving) (hrate : 0 ≤ d.rate)
    (hI : high = false → ∀ x, siteDist x y ≤ Dsw → x ∈ I) :
    (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).SpinMoves d U kf Dsw (hpath / 2) true := by
  intro r (z : Sph n) hs hq _
  have h := hsup r z hs
  obtain ⟨w1, w2, w3, w4⟩ := hweak r.1 z hq h
  have hrad := P.radius_le S.radii high
  have hfix : ∀ x ∉ ball y (P.radius high),
      P.phi S.dim high y z (P.time high) r.1 x = r.1 x := by
    intro x hx
    refine P.phi_far S.dim S.radii high ?_ z _ r.1
    rw [CompactPass.mem_ball_iff, siteMaxDist_comm'] at hx
    omega
  refine ⟨y, hy, ⟨P.radius high, hrad.trans hkf, fun x hx => (hfix x hx).symm, fun e he => ?_,
    ?_, ?_⟩, fun _ => w3⟩
  · have he' : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k := by
      have hsub : ball y (P.radius high) ⊆ ball y P.k := fun x hx => by
        rw [CompactPass.mem_ball_iff] at hx ⊢
        exact hx.trans hrad
      exact he.imp (fun h => hsub h) fun h => hsub h
    have hr' := ends_mem_readSet P S.side y e he'
    have c1 := chords_of_supported S high y I h hr'.1 hr'.2
    have c2 := (w1 1 zero_le_one le_rfl).2 e.1
    have c3 := (w1 1 zero_le_one le_rfl).2 e.tip
    rw [mul_one] at c2 c3
    have hτ := S.tau_pos
    have hwτ := S.w_tau
    refine ⟨c1.trans (by linarith), ?_⟩
    change chord (P.phi S.dim high y z (P.time high) r.1) e ≤ 3 * d.τ / 32
    unfold chord at c1 ⊢
    have k1 := norm_sub_le_norm_sub_add_norm_sub
      (P.phi S.dim high y z (P.time high) r.1 e.1 : Amb n) (r.1 e.1)
      (P.phi S.dim high y z (P.time high) r.1 e.tip)
    have k2 := norm_sub_le_norm_sub_add_norm_sub (r.1 e.1 : Amb n) (r.1 e.tip)
      (P.phi S.dim high y z (P.time high) r.1 e.tip)
    rw [norm_sub_rev (r.1 e.tip : Amb n)] at k2
    linarith
  · change spinEnergy d U (P.phi S.dim high y z (P.time high) r.1) - spinEnergy d U r.1 ≤
      -(hpath / 2)
    linarith
  · change (((∀ x, siteDist x y ≤ Dsw → d.Ezero r.1 x ≤ (3.8 : ℝ) * d.T) ∧
      ∀ x, weightedEnergy d.rate (P.phi S.dim high y z (P.time high) r.1) x ≤
        weightedEnergy d.rate r.1 x + d.T / 4) ∨
      ∀ x, weightedEnergy d.rate (P.phi S.dim high y z (P.time high) r.1) x ≤
        weightedEnergy d.rate r.1 x)
    cases hh : high
    · left
      refine ⟨fun x hx => ?_, fun x => ?_⟩
      · rw [ezero_eq S.side]
        exact h.ezero x (hI hh x hx)
      · have := w3 1 zero_le_one le_rfl x
        dsimp only at this
        rwa [mul_one, hh] at this
    · right
      subst hh
      simp only [ite_true] at w4
      exact weighted_decrease S.side hrate hfix w4

/-! ### The mass -/

/-- The mass of a candidate is at least the switch times the measure of a set of directions which
pass the computed test near the field. -/
theorem mass_cand {r : Config (Site R R) n × Config Empty n} {good : Set (Sph n)} {m₀ a : ℝ}
    (hgood : MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good)
    (hall : ∀ z ∈ good, ∀ p : Config (Site R R) n,
      (∀ x ∈ P.readSet y, ‖(p x : Amb n) - r.1 x‖ ≤ P.w) → P.Good S.dim d Δ high y p z)
    (ha : 0 ≤ a) (hsw : a ≤ switchWeight P.w d base I r.1) :
    a * m₀ ≤ (flowRule S.dim P high y centre moving patch
      (candWeight P S.dim d Δ base high y I)).mass r := by
  have hn0 : 0 < n := by have := S.dim; omega
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn0
  change a * m₀ ≤ ∫ z, candWeight P S.dim d Δ base high y I r.1 z ∂sphUnif n
  obtain ⟨hmeas, hle⟩ := hgood
  have h1 : m₀ ≤ (sphUnif n).real good :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hle
  have hint : Integrable (fun z : Sph n => candWeight P S.dim d Δ base high y I r.1 z)
      (sphUnif n) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z => ?_)
    · exact ((measurable_candWeight S base high y I).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (candWeight_nonneg S base high y I _ _)]
      exact candWeight_le_one S base high y I _ _
  have h2 : ∫ z, good.indicator (fun _ => a) z ∂sphUnif n ≤
      ∫ z, candWeight P S.dim d Δ base high y I r.1 z ∂sphUnif n := by
    refine integral_mono ((integrable_const a).indicator hmeas) hint fun z => ?_
    by_cases hz : z ∈ good
    · rw [indicator_of_mem hz]
      have h3 : dirWeight P S.dim d Δ high y r.1 z = 1 := by
        refine testWeight_eq_one hn0 S.w_pos S.w_le_one fun p hp => ?_
        refine hall z hz (lift (P.readSet y) z p) fun x hx => ?_
        rw [lift_mem ⟨x, hx⟩]
        exact hp ⟨x, hx⟩
      unfold candWeight
      rwa [h3, one_mul]
    · rw [indicator_of_notMem hz]
      exact candWeight_nonneg S base high y I _ _
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm] at h2
  exact (mul_le_mul_of_nonneg_left h1 ha).trans h2

end SigmaModel.CompactTerminalSelectors
