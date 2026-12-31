module

public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry
public import SigmaModel.Statements.Moves.Increment

/-!
# The computed tests of one terminal flow (P2:L1686–1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

A candidate is a site `y` and a kind (ordinary or high mass). Its test of a direction `z` at a
field `p` reads `p` on `readSet y` only, and uses the computed increment `Δ` in place of the
energy. The set of pairs which pass is closed, and it is carried over by any bijection of the
read sets which preserves adjacency and the distance to the centre.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactTerminalSelectors

open SigmaModel.MovesInitialSelectors

/-- The constants of the computed tests. The first line comes from the flow tests, the second
line from the scale `b`. -/
structure Par where
  k : ℕ
  rOrd : ℕ
  l : ℕ
  tOrd : ℝ
  tHigh : ℝ
  hOrd : ℝ
  κ : ℝ
  amin : ℝ
  Λ : ℝ
  S : ℝ
  r : ℕ
  w : ℝ
  h : ℝ
  b : ℝ

namespace Par

variable (P : Par)

/-- The cutoff of a flow as a function of the distance from its centre. -/
@[expose] noncomputable def etaFun (high : Bool) (m : ℕ) : ℝ :=
  if high then max 0 (min 1 (2 - (m : ℝ) / P.l))
  else max 0 (min 1 (1 - Real.log (max 1 m : ℕ) / Real.log P.rOrd))

/-- The duration of a flow. -/
@[expose] def time (high : Bool) : ℝ := if high then P.tHigh else P.tOrd

/-- The radius of the support of a flow. -/
@[expose] def radius (high : Bool) : ℕ := if high then 2 * P.l else P.rOrd

/-- The scale of the energy of a flow. -/
@[expose] def lam (high : Bool) : ℝ := if high then P.S else 1

theorem etaFun_nonneg (high : Bool) (m : ℕ) : 0 ≤ P.etaFun high m := by
  unfold etaFun
  split <;> exact le_max_left _ _

theorem etaFun_le_one (high : Bool) (m : ℕ) : P.etaFun high m ≤ 1 := by
  unfold etaFun
  split <;> exact max_le zero_le_one (min_le_left _ _)

/-- The order relations between the radii. -/
structure Radii (P : Par) : Prop where
  two_le : 2 ≤ P.rOrd
  one_le : 1 ≤ P.l
  ord_le : P.rOrd ≤ P.k
  high_le : 2 * P.l ≤ P.k

theorem radius_le (h : P.Radii) (high : Bool) : P.radius high ≤ P.k := by
  unfold radius
  split
  · exact h.high_le
  · exact h.ord_le

theorem two_le_radius (h : P.Radii) (high : Bool) : 2 ≤ P.radius high := by
  unfold radius
  split
  · have := h.one_le
    omega
  · exact h.two_le

theorem etaFun_eq_zero (h : P.Radii) (high : Bool) {m : ℕ} (hm : P.radius high ≤ m) :
    P.etaFun high m = 0 := by
  unfold etaFun
  unfold radius at hm
  cases high
  · simp only [Bool.false_eq_true, ite_false] at hm ⊢
    have h2 := h.two_le
    have hm1 : max 1 m = m := by omega
    have h1 : (1 : ℝ) ≤ Real.log m / Real.log P.rOrd := by
      rw [one_le_div₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < P.rOrd)))]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < P.rOrd)) (by exact_mod_cast hm)
    rw [hm1, max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  · simp only [ite_true] at hm ⊢
    have h1 := h.one_le
    have h2 : (2 : ℝ) ≤ (m : ℝ) / P.l := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P.l))]
      exact_mod_cast hm
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)

variable {R R' n : ℕ}

/-- The cutoff of the flow about `y`. -/
@[expose] noncomputable def eta (high : Bool) (y x : Site R R) : ℝ :=
  P.etaFun high (siteMaxDist x y)

theorem eta_high (y x : Site R R) : P.eta true y x = massMoveCutoff y P.l x := by
  simp only [eta, etaFun, ite_true, massMoveCutoff]

theorem eta_ord (y x : Site R R) : P.eta false y x = logMoveCutoff y P.rOrd x := by
  simp only [eta, etaFun, Bool.false_eq_true, ite_false, logMoveCutoff]

/-- The flow of the field `p` for the time `t`. -/
@[expose] noncomputable def phi (hn : 3 ≤ n) (high : Bool) (y : Site R R) (z : Sph n) (t : ℝ)
    (p : Config (Site R R) n) : Config (Site R R) n :=
  fun x => flowSphere hn (P.eta high y x * t) z (p x)

theorem phi_coe (hn : 3 ≤ n) (high : Bool) (y : Site R R) (z : Sph n) (t : ℝ)
    (p : Config (Site R R) n) (x : Site R R) :
    (P.phi hn high y z t p x : Amb n) = projectedFlow (P.eta high y x) t z (p x) := by
  rw [phi, flowSphere_coe]
  simp [projectedFlow]

theorem phi_far (hn : 3 ≤ n) (hP : P.Radii) (high : Bool) {y x : Site R R}
    (h : P.radius high ≤ siteMaxDist x y) (z : Sph n) (t : ℝ) (p : Config (Site R R) n) :
    P.phi hn high y z t p x = p x := by
  rw [phi, eta, P.etaFun_eq_zero hP high h, zero_mul, flowSphere_zero]
  rfl

theorem phi_rot (hn : 3 ≤ n) (high : Bool) (y : Site R R) (a : Amb n ≃ₗᵢ[ℝ] Amb n) (z : Sph n)
    (t : ℝ) (p : Config (Site R R) n) :
    P.phi hn high y (rotSpin a z) t (rotConfig a p) = rotConfig a (P.phi hn high y z t p) :=
  funext fun x => flowSphere_rot hn a _ z (p x)

variable [NeZero R] [NeZero R']

/-- The sites read by the tests about `y`. -/
@[expose] def readSet (y : Site R R) : Finset (Site R R) :=
  neighbourhood (ball y (4 * P.k + 1)) (P.r + 1)

/-- The sites read by the computed increment about `y`. -/
@[expose] def core (y : Site R R) : Finset (Site R R) := neighbourhood (ball y P.k) P.r

/-- The sum over the adjacent pairs of sites of `B`. -/
@[expose] noncomputable def pairSum (B : Finset (Site R R)) (F : Site R R → Site R R → ℝ) : ℝ :=
  ∑ a ∈ B, ∑ c ∈ B, if siteDist a c = 1 then F a c else 0

/-- The chord power of the square of radius `m` about `y`. -/
@[expose] noncomputable def power (p : Config (Site R R) n) (y : Site R R) (m : ℕ) : ℝ :=
  pairSum (ball y m) (fun a c => ‖(p a : Amb n) - p c‖ ^ Compact.p) / 2

/-- The penalty on the bonds which meet the moving square. -/
@[expose] noncomputable def vloc (d : Tests) (y : Site R R) (q : Config (Site R R) n) : ℝ :=
  pairSum (P.readSet y) (fun a c => if a ∈ ball y P.k ∨ c ∈ ball y P.k then
    d.ζ * d.B d.δ ‖(q a : Amb n) - q c‖ else 0) / 2

/-- The computed increment of the energy along the flow. -/
@[expose] noncomputable def gamma (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (z : Sph n) (q : Config (Site R R) n) (t : ℝ) : ℝ :=
  Δ (ball y P.k) q (P.phi hn high y z t q) + P.vloc d y (P.phi hn high y z t q) - P.vloc d y q

/-- The computed first derivative. -/
@[expose] noncomputable def slope (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (z : Sph n) (q : Config (Site R R) n) : ℝ :=
  (P.gamma hn d Δ high y z q P.h - P.gamma hn d Δ high y z q (-P.h)) / (2 * P.h)

/-- The computed second derivative. -/
@[expose] noncomputable def curv (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (z : Sph n) (q : Config (Site R R) n) : ℝ :=
  (P.gamma hn d Δ high y z q P.h + P.gamma hn d Δ high y z q (-P.h) -
    2 * P.gamma hn d Δ high y z q 0) / P.h ^ 2

/-- The threshold of the second derivative. -/
@[expose] noncomputable def level (high : Bool) (y : Site R R) (q : Config (Site R R) n) : ℝ :=
  if high then P.κ * power q y P.l else P.hOrd

/-- The computed test of the direction `z` at the field `q`. -/
structure Good (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (q : Config (Site R R) n) (z : Sph n) : Prop where
  chord : ∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y, siteDist a c = 1 →
    ‖(q a : Amb n) - q c‖ ≤ d.τ / 24
  disp : ∀ x, ‖(P.phi hn high y z (P.time high) q x : Amb n) - q x‖ ≤ d.τ / 48
  slope_le : P.lam high * P.slope hn d Δ high y z q ≤ P.b ^ (-1 / 2 : ℝ) / 2
  curv_le : P.lam high * P.curv hn d Δ high y z q ≤ -3 * P.level high y q
  mass : high = true → 3 * P.amin / 4 ≤ power q y P.l ∧ power q y P.l ≤ 11 * d.T ∧
    power q y (4 * P.l) ≤ 3 / 2 * P.Λ * power q y P.l

/-! ### Transport -/

omit [NeZero R] [NeZero R'] in
theorem eta_congr {high : Bool} {K : ℕ} (hP : P.Radii) (hK : P.k < K) {y x : Site R R}
    {y' x' : Site R' R'} (h : min (siteMaxDist x' y') K = min (siteMaxDist x y) K) :
    P.eta high y' x' = P.eta high y x := by
  have hr := P.radius_le hP high
  unfold eta
  rcases Nat.lt_or_ge (siteMaxDist x y) K with h1 | h1
  · rw [show siteMaxDist x' y' = siteMaxDist x y by omega]
  · rw [P.etaFun_eq_zero hP high (by omega : P.radius high ≤ siteMaxDist x' y'),
      P.etaFun_eq_zero hP high (by omega : P.radius high ≤ siteMaxDist x y)]

theorem mem_ball_congr {K m : ℕ} (hm : m < K) {y x : Site R R} {y' x' : Site R' R'}
    (h : min (siteMaxDist x' y') K = min (siteMaxDist x y) K) :
    x' ∈ ball y' m ↔ x ∈ ball y m := by
  rw [CompactPass.mem_ball_iff, CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm' y',
    MovesMixture.siteMaxDist_comm' y]
  omega

theorem ball_subset_readSet (y : Site R R) {m : ℕ} (hm : m ≤ 4 * P.k + 1) :
    ball y m ⊆ P.readSet y := by
  intro x hx
  refine MovesMixture.mem_nbhd.mpr ⟨x, ?_, ?_⟩
  · rw [CompactPass.mem_ball_iff] at hx ⊢
    exact hx.trans hm
  · have : siteDist x x = 0 := by simp [siteDist]
    omega

/-- A bijection of the read sets which preserves adjacency and the distance to the centre. -/
structure Carry (y : Site R R) (y' : Site R' R')
    (β : P.readSet y ≃ P.readSet y') : Prop where
  adj : ∀ a c, siteDist (β a).val (β c).val = 1 ↔ siteDist a.val c.val = 1
  dist : ∀ a, min (siteMaxDist (β a).val y') (4 * P.k + 2) =
    min (siteMaxDist a.val y) (4 * P.k + 2)

variable {P} {y : Site R R} {y' : Site R' R'} {β : P.readSet y ≃ P.readSet y'}

theorem Carry.symm (h : P.Carry y y' β) : P.Carry y' y β.symm :=
  ⟨fun a c => by simpa using (h.adj (β.symm a) (β.symm c)).symm,
    fun a => by simpa using (h.dist (β.symm a)).symm⟩

theorem Carry.mem_ball (h : P.Carry y y' β) {m : ℕ} (hm : m ≤ 4 * P.k + 1)
    (a : P.readSet y) : (β a).val ∈ ball y' m ↔ a.val ∈ ball y m :=
  mem_ball_congr (by omega) (h.dist a)

theorem Carry.pairSum_eq (h : P.Carry y y' β) {B : Finset (Site R R)}
    {B' : Finset (Site R' R')} (hB : B ⊆ P.readSet y) (hB' : B' ⊆ P.readSet y')
    (hmem : ∀ a : P.readSet y, (β a).val ∈ B' ↔ a.val ∈ B)
    {F : Site R R → Site R R → ℝ} {F' : Site R' R' → Site R' R' → ℝ}
    (hF : ∀ a c : P.readSet y, F' (β a).val (β c).val = F a.val c.val) :
    pairSum B' F' = pairSum B F := by
  have hmem' : ∀ a : P.readSet y', (β.symm a).val ∈ B ↔ a.val ∈ B' := fun a => by
    rw [← hmem, β.apply_symm_apply]
  have key : ∀ (G : Site R R → ℝ) (G' : Site R' R' → ℝ),
      (∀ a : P.readSet y, G' (β a).val = G a.val) → ∑ a ∈ B', G' a = ∑ a ∈ B, G a := by
    intro G G' hG
    symm
    refine Finset.sum_bij' (fun a ha => (β ⟨a, hB ha⟩).val)
      (fun a ha => (β.symm ⟨a, hB' ha⟩).val) (fun a ha => (hmem ⟨a, hB ha⟩).mpr ha)
      (fun a ha => (hmem' ⟨a, hB' ha⟩).mpr ha) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => (hG ⟨a, hB ha⟩).symm)
    · simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  unfold pairSum
  refine key (fun a => ∑ c ∈ B, if siteDist a c = 1 then F a c else 0)
    (fun a => ∑ c ∈ B', if siteDist a c = 1 then F' a c else 0) fun a => ?_
  refine key (fun c => if siteDist a.val c = 1 then F a.val c else 0)
    (fun c => if siteDist (β a).val c = 1 then F' (β a).val c else 0) fun c => ?_
  simp only [h.adj, hF]

theorem Carry.power_eq (h : P.Carry y y' β) {q : Config (Site R R) n}
    {q' : Config (Site R' R') n} (hq : ∀ a : P.readSet y, q' (β a).val = q a.val) {m : ℕ}
    (hm : m ≤ 4 * P.k + 1) : power q' y' m = power q y m := by
  unfold power
  rw [h.pairSum_eq (F := fun a c => ‖(q a : Amb n) - q c‖ ^ Compact.p)
    (B := ball y m) (P.ball_subset_readSet y hm) (P.ball_subset_readSet y' hm)
    (h.mem_ball hm) (fun a c => by simp only [hq])]

theorem Carry.vloc_eq (h : P.Carry y y' β) (d : Tests) {q : Config (Site R R) n}
    {q' : Config (Site R' R') n} (hq : ∀ a : P.readSet y, q' (β a).val = q a.val) :
    P.vloc d y' q' = P.vloc d y q := by
  unfold vloc
  rw [h.pairSum_eq (B := P.readSet y) (B' := P.readSet y') subset_rfl subset_rfl
    (F := fun a c => if a ∈ ball y P.k ∨ c ∈ ball y P.k then
      d.ζ * d.B d.δ ‖(q a : Amb n) - q c‖ else 0)
    (fun a => ⟨fun _ => a.2, fun _ => (β a).2⟩)
    (fun a c => by simp only [h.mem_ball (by omega : P.k ≤ 4 * P.k + 1), hq])]

theorem Carry.phi_eq (h : P.Carry y y' β) (hP : P.Radii) (hn : 3 ≤ n) (high : Bool) (z : Sph n)
    (t : ℝ) {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ a : P.readSet y, q' (β a).val = q a.val) (a : P.readSet y) :
    P.phi hn high y' z t q' (β a).val = P.phi hn high y z t q a.val := by
  unfold phi
  rw [P.eta_congr hP (by omega : P.k < 4 * P.k + 2) (h.dist a), hq]

/-- The test is carried over if the computed increments agree. -/
theorem Carry.good (h : P.Carry y y' β) (hP : P.Radii) {hn : 3 ≤ n} {d : Tests}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}
    {high : Bool} {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ a : P.readSet y, q' (β a).val = q a.val) {z : Sph n}
    (hΔ : (∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y, siteDist a c = 1 →
        ‖(q a : Amb n) - q c‖ ≤ d.τ / 24) → ∀ t : ℝ, t = P.h ∨ t = -P.h ∨ t = 0 →
      Δ' (ball y' P.k) q' (P.phi hn high y' z t q') =
        Δ (ball y P.k) q (P.phi hn high y z t q))
    (hg : P.Good hn d Δ high y q z) : P.Good hn d Δ' high y' q' z := by
  have hgam : ∀ t : ℝ, t = P.h ∨ t = -P.h ∨ t = 0 →
      P.gamma hn d Δ' high y' z q' t = P.gamma hn d Δ high y z q t := by
    intro t ht
    unfold gamma
    rw [hΔ hg.chord t ht, h.vloc_eq d hq, h.vloc_eq d (q := P.phi hn high y z t q)
      (q' := P.phi hn high y' z t q') (h.phi_eq hP hn high z t hq)]
  have hs : P.slope hn d Δ' high y' z q' = P.slope hn d Δ high y z q := by
    unfold slope
    rw [hgam _ (Or.inl rfl), hgam _ (Or.inr (Or.inl rfl))]
  have hc : P.curv hn d Δ' high y' z q' = P.curv hn d Δ high y z q := by
    unfold curv
    rw [hgam _ (Or.inl rfl), hgam _ (Or.inr (Or.inl rfl)), hgam _ (Or.inr (Or.inr rfl))]
  have hr := P.radius_le hP high
  have h4 : 4 * P.l ≤ 4 * P.k + 1 := by
    have := hP.high_le
    omega
  have hpw : ∀ m, m ≤ 4 * P.k + 1 → power q' y' m = power q y m := fun m hm =>
    h.power_eq hq hm
  have hlv : P.level high y' q' = P.level high y q := by
    unfold level
    rw [hpw _ (by omega)]
  refine ⟨fun a ha c hc' hac => ?_, fun x => ?_, ?_, ?_, fun hh => ?_⟩
  · have h1 := hg.chord _ (β.symm ⟨a, ha⟩).2 _ (β.symm ⟨c, hc'⟩).2
      ((h.symm.adj ⟨a, ha⟩ ⟨c, hc'⟩).mpr hac)
    rw [← hq, ← hq] at h1
    simpa only [β.apply_symm_apply] using h1
  · by_cases hx : P.radius high ≤ siteMaxDist x y'
    · rw [P.phi_far hn hP high hx, sub_self, norm_zero]
      have h0 := hg.disp y
      exact (norm_nonneg _).trans h0
    · have hxm : x ∈ P.readSet y' := by
        refine P.ball_subset_readSet y' (m := P.k) (by omega) ?_
        rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm']
        omega
      have h1 := hg.disp (β.symm ⟨x, hxm⟩).val
      rw [← h.phi_eq hP hn high z _ hq, ← hq] at h1
      simpa only [β.apply_symm_apply] using h1
  · rw [hs]
    exact hg.slope_le
  · rw [hc, hlv]
    exact hg.curv_le
  · have := hg.mass hh
    rwa [hpw _ (by omega), hpw _ h4]

end Par
end SigmaModel.CompactTerminalSelectors
