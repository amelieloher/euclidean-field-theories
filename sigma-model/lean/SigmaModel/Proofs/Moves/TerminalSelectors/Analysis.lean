module

public import SigmaModel.Proofs.Moves.TerminalSelectors.TestWeights

/-!
# The computed derivatives are close to the exact ones (P2:L1726–1738, L1769)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

For a field `p` near `q` on the read set, the computed increment along the flow differs from the
increment of the energy of `q` by an error exponentially small in the range `s`. So the computed
slope and curvature are within `B h` of `flowFirst` and `flowSecond`, uniformly in the torus.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactTerminalSelectors

variable {n R : ℕ} [NeZero R] (P : Par)

/-! ### Flowed fields -/

theorem phi_off (hP : P.Radii) (hn : 3 ≤ n) (high : Bool) {y x : Site R R} (hx : x ∉ ball y P.k)
    (z : Sph n) (t : ℝ) (p : Config (Site R R) n) : P.phi hn high y z t p x = p x := by
  refine P.phi_far hn hP high ?_ z t p
  rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm'] at hx
  have := P.radius_le hP high
  omega

omit [NeZero R] in
theorem chord_phi_le (hn : 3 ≤ n) (high : Bool) (y : Site R R) (z : Sph n) (t : ℝ)
    (p : Config (Site R R) n) (e : Bond R) :
    chord (P.phi hn high y z t p) e ≤ chord p e + 4 * |t| := by
  have d1 := phi_disp P hn high y e.1 z t p
  have d2 := phi_disp P hn high y e.tip z t p
  have key := norm_sub_le_norm_sub_add_norm_sub (P.phi hn high y z t p e.1 : Amb n) (p e.1)
    (P.phi hn high y z t p e.tip)
  have key' := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip)
    (P.phi hn high y z t p e.tip)
  rw [norm_sub_rev (p e.tip : Amb n)] at key'
  unfold chord
  linarith

/-- The flowed field stays in the chart if the chords near the moving square have room. -/
theorem phi_mem_chart (hP : P.Radii) (hn : 3 ≤ n) (high : Bool) (y : Site R R) (z : Sph n)
    {τ t : ℝ} {p : Config (Site R R) n} (hp : p ∈ chart τ)
    (h : ∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord p e + 4 * |t| < τ) :
    P.phi hn high y z t p ∈ chart τ := by
  intro e
  by_cases he : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
  · exact (chord_phi_le P hn high y z t p e).trans_lt (h e he)
  · have h1 := not_or.mp he
    have : chord (P.phi hn high y z t p) e = chord p e := by
      unfold chord
      rw [phi_off P hP hn high h1.1, phi_off P hP hn high h1.2]
    rw [this]
    exact hp e

theorem ball_subset_core (y : Site R R) : ball y P.k ⊆ neighbourhood (ball y P.k) P.r := by
  intro x hx
  refine MovesMixture.mem_nbhd.mpr ⟨x, hx, ?_⟩
  have : siteDist x x = 0 := by simp [siteDist]
  omega

/-- A neighbour of a core site is read. -/
theorem adjacent_core_mem_readSet (y : Site R R) {a c : Site R R}
    (ha : a ∈ neighbourhood (ball y P.k) P.r) (h : siteDist c a = 1) : c ∈ P.readSet y := by
  obtain ⟨x, hx, hax⟩ := MovesMixture.mem_nbhd.mp ha
  refine MovesMixture.mem_nbhd.mpr ⟨x, ?_, ?_⟩
  · rw [CompactPass.mem_ball_iff] at hx ⊢
    omega
  · have := Bg.PathGeometry.dist_triangle c a x
    omega

/-- A bond with an end in the moving square lies in the core. -/
theorem ends_mem_core (hR : 3 ≤ R) (hr : 1 ≤ P.r) (y : Site R R) (e : Bond R)
    (h : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k) :
    e.1 ∈ neighbourhood (ball y P.k) P.r ∧ e.tip ∈ neighbourhood (ball y P.k) P.r := by
  have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
  have h2 : siteDist e.tip e.1 = 1 := by rw [MovesMixture.siteDist_comm', h1]
  rcases h with h | h
  · exact ⟨ball_subset_core P y h, MovesMixture.mem_nbhd.mpr ⟨e.1, h, by omega⟩⟩
  · exact ⟨MovesMixture.mem_nbhd.mpr ⟨e.tip, h, by omega⟩, ball_subset_core P y h⟩

theorem card_readSet_le (y : Site R R) :
    (P.readSet y).card ≤ (2 * (4 * P.k + P.r + 2) + 1) ^ 2 := by
  refine (Finset.card_le_card fun x hx => ?_).trans
    (MovesMixture.card_ball_le y (4 * P.k + P.r + 2))
  obtain ⟨a, ha, h⟩ := MovesMixture.mem_nbhd.mp hx
  rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm'] at ha ⊢
  have h1 := MovesMixture.siteMaxDist_triangle x a y
  have h2 := MovesMixture.siteMaxDist_le_siteDist x a
  omega

theorem card_core_le (y : Site R R) :
    (neighbourhood (ball y P.k) P.r).card ≤ (2 * (4 * P.k + P.r + 2) + 1) ^ 2 :=
  (Finset.card_le_card (core_subset_readSet P y)).trans (card_readSet_le P y)

/-! ### The third derivative of the energy along the flow -/

/-- The energy of `q` along the flow about `y`. -/
@[expose] noncomputable def along (hn : 3 ≤ n) (G : Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (z : Sph n) (q : Config (Site R R) n) (t : ℝ) : ℝ :=
  G (P.phi hn high y z t q)

omit [NeZero R] in
theorem along_eq_extension (hn : 3 ≤ n) (G : Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (z : Sph n) (q : Config (Site R R) n) :
    along P hn G high y z q =
      fun t => normalizedExtension G (fun x => projectedFlow (P.eta high y x) t z (q x)) := by
  funext t
  unfold along
  rw [← CompactLocalCentres.normalizedExtension_coe G (P.phi hn high y z t q)]
  simp only [P.phi_coe]

omit [NeZero R] in
theorem flowFirst_eq_deriv (hn : 3 ≤ n) (G : Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) [NeZero R] (z : Sph n) (q : Config (Site R R) n) :
    flowFirst (P.eta high y) G q z = deriv (along P hn G high y z q) 0 := by
  rw [along_eq_extension]
  rfl

omit [NeZero R] in
theorem flowSecond_eq_deriv (hn : 3 ≤ n) (G : Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) [NeZero R] (z : Sph n) (q : Config (Site R R) n) :
    flowSecond (P.eta high y) G q z = deriv (deriv (along P hn G high y z q)) 0 := by
  rw [along_eq_extension]
  rfl

theorem along_third (hP : P.Radii) (hn : 3 ≤ n) {τ C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hτ : 0 < τ) {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G) (high : Bool)
    (y : Site R R) (z : Sph n) {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hch : ∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord q e ≤ τ / 8)
    {tm : ℝ} (htm : tm ≤ τ / 64) :
    ContDiffOn ℝ 3 (along P hn G high y z q) (Ioo (-tm) tm) ∧
      ∀ t ∈ Ioo (-tm) tm, |deriv (deriv (deriv (along P hn G high y z q))) t| ≤
        6 * ((((2 * P.k + 1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 * C * 64 := by
  set S := ball y P.k with hS
  set w : Site R R → Amb n := fun x => (q x : Amb n) with hw
  set γ : ℝ → S → Amb n := fun t v => projectedFlow (P.eta high y v.val) t z (q v.val) with hγ
  have hγc : ∀ v : S, ContDiff ℝ (3 : ℕ) fun t => γ t v := fun v =>
    (MovesInitialSelectors.contDiff_projectedFlow _ z (q v.val)).of_le
      (show ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top)
  have hγ3 : ContDiff ℝ (3 : ℕ) γ := contDiff_pi.mpr hγc
  have hext : ∀ t, extendOn S w (γ t) = fun x => (P.phi hn high y z t q x : Amb n) := by
    intro t
    funext x
    unfold extendOn
    split
    · rw [P.phi_coe]
    · next hx => rw [phi_off P hP hn high hx]
  have hmem : ∀ t ∈ Ioo (-tm) tm, ∃ q' : Config (Site R R) n, q' ∈ chart τ ∧
      extendOn S w (γ t) = fun x => (q' x : Amb n) := by
    intro t ht
    have ht' : |t| ≤ τ / 64 := (abs_lt.mpr ht).le.trans htm
    refine ⟨_, phi_mem_chart P hP hn high y z hq (fun e he => ?_), hext t⟩
    have := hch e he
    linarith
  have hK : ∀ t ∈ Ioo (-tm) tm, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i γ t‖ ≤ 4 ^ i := by
    intro t _ i hi hi3
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun v => ?_
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) v
      ).iteratedFDeriv_comp_left (x := t) (hγ3.contDiffAt) (i := i)
      (by exact_mod_cast hi3)
    have h2 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) v) ∘ γ =
        fun t => γ t v := rfl
    rw [h2] at h1
    have h3 : iteratedFDeriv ℝ i γ t m v = iteratedFDeriv ℝ i (fun t => γ t v) t m := by
      rw [h1]
      rfl
    rw [h3]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine flow_jets ?_ _ _ _ i hi hi3
    rw [Par.eta, abs_of_nonneg (P.etaFun_nonneg _ _)]
    exact P.etaFun_le_one _ _
  obtain ⟨hfc, hfd⟩ := path_jets hG hC hc S w isOpen_Ioo (le_refl 3) hγ3.contDiffOn hmem hK
  have he : restricted G S w ∘ γ = along P hn G high y z q := by
    funext t
    rw [Function.comp_apply, restricted, hext, CompactLocalCentres.normalizedExtension_coe]
    rfl
  rw [he] at hfc hfd
  refine ⟨hfc, fun t ht => ?_⟩
  have h := hfd t ht 3 (by norm_num) le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one] at h
  refine h.trans ?_
  have hcard : (S.card : ℝ) ≤ (((2 * P.k + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast MovesMixture.card_ball_le y P.k
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by
    norm_num [Nat.factorial]
  rw [h6, show (4 : ℝ) ^ 3 = 64 by norm_num, ← mul_assoc 6]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hC) (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

/-! ### The computed increment -/

/-- The computed increment is close to the increment of the energy of a field near the read
values. -/
theorem gamma_close (hP : P.Radii) (hR : 3 ≤ R) (hr : 1 ≤ P.r) (hn : 3 ≤ n)
    {τ C CG c agr : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hCG : 0 ≤ CG) (hc : 0 ≤ c)
    {s : ℕ} {d : Tests} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement τ C agr s P.k P.r U Δ)
    (hG : IsRegularEnergy τ CG c (spinEnergy d U)) (high : Bool) (y : Site R R) (z : Sph n)
    {p q : Config (Site R R) n} (hq : q ∈ chart τ)
    (hw : 0 ≤ P.w) (hwτ : P.w ≤ τ / 48)
    (hpq : ∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w)
    (hch : ∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
      ‖(p a : Amb n) - p c'‖ ≤ τ / 24)
    {t : ℝ} (ht : |t| ≤ τ / 64) :
    |P.gamma hn d Δ high y z p t -
        (along P hn (spinEnergy d U) high y z q t - along P hn (spinEnergy d U) high y z q 0)| ≤
      C * (ball y P.k).card * Real.exp (-agr * s) +
        16 * ((((neighbourhood (ball y P.k) P.r).card : ℝ) + 1) ^ 3 * CG) * P.w := by
  set M := ball y P.k with hM
  set N := neighbourhood M P.r with hN
  have hMN : M ⊆ N := ball_subset_core P y
  have hNr : N ⊆ P.readSet y := core_subset_readSet P y
  have ht8 : |t| ≤ 1 / 8 := by linarith
  set p' : Config (Site R R) n := fun x => if x ∈ N then p x else q x with hp'
  have hin : ∀ x ∈ N, p' x = p x := fun x hx => ite_eq_left hx
  have hout : ∀ x ∉ N, p' x = q x := fun x hx => ite_eq_right hx
  have hadj : ∀ e : Bond R, e.1 ∈ N → e.tip ∈ N → chord p e ≤ τ / 24 := fun e h1 h2 =>
    hch _ (hNr h1) _ (hNr h2) (siteDist_ends hR e)
  have hp'c : p' ∈ chart τ := by
    intro e
    have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
    have h2 : siteDist e.tip e.1 = 1 := by rw [MovesMixture.siteDist_comm', h1]
    unfold chord
    by_cases ha : e.1 ∈ N <;> by_cases hb : e.tip ∈ N
    · rw [hin _ ha, hin _ hb]
      exact (hadj e ha hb).trans_lt (by linarith)
    · rw [hin _ ha, hout _ hb]
      have hbr := adjacent_core_mem_readSet P y ha h2
      have h3 := hch _ (hNr ha) _ hbr h1
      have h4 := hpq _ hbr
      have h5 := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip) (q e.tip)
      linarith
    · rw [hout _ ha, hin _ hb]
      have har := adjacent_core_mem_readSet P y hb h1
      have h3 := hch _ har _ (hNr hb) h1
      have h4 := hpq _ har
      have h5 := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb n) (p e.1) (p e.tip)
      rw [norm_sub_rev (q e.1 : Amb n) (p e.1)] at h5
      linarith
    · rw [hout _ ha, hout _ hb]
      exact hq e
  have hphi_in : ∀ x ∈ N, P.phi hn high y z t p' x = P.phi hn high y z t p x := by
    intro x hx
    unfold Par.phi
    rw [hin x hx]
  have hoffM : ∀ x ∉ M, P.phi hn high y z t p' x = p' x := fun x hx =>
    phi_off P hP hn high hx z t p'
  have hp'm : ∀ e : Bond R, e.1 ∈ M ∨ e.tip ∈ M → chord p' e + 4 * |t| < τ := by
    intro e he
    have h := ends_mem_core P hR hr y e he
    have : chord p' e = chord p e := by
      unfold chord
      rw [hin _ h.1, hin _ h.2]
    rw [this]
    have := hadj e h.1 h.2
    linarith
  have hp't : P.phi hn high y z t p' ∈ chart τ := phi_mem_chart P hP hn high y z hp'c hp'm
  have hΔeq : Δ M p (P.phi hn high y z t p) = Δ M p' (P.phi hn high y z t p') := by
    have hz : (p, P.phi hn high y z t p) ∈ IncrementPairs (n := n) τ M P.r :=
      incrementPairs_phi P hP hR hn hτ high y z (by linarith) hch
    have hz' : (p', P.phi hn high y z t p') ∈ IncrementPairs (n := n) τ M P.r :=
      ⟨fun x hx => (hoffM x hx).symm, fun e _ _ => ⟨hp'c e, hp't e⟩⟩
    exact (hΔ M y subset_rfl).1 _ hz _ hz' fun x hx => ⟨(hin x hx).symm, (hphi_in x hx).symm⟩
  have hv : P.vloc d y (P.phi hn high y z t p) - P.vloc d y p =
      d.V (P.phi hn high y z t p') - d.V p' := by
    have key : ∀ f g : Config (Site R R) n, (∀ x ∈ N, f x = g x) →
        P.vloc d y f = P.vloc d y g := by
      intro f g h
      rw [vloc_eq_sum P hR, vloc_eq_sum P hR]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
      · have h' := ends_mem_core P hR hr y e he
        have : chord f e = chord g e := by
          unfold chord
          rw [h _ h'.1, h _ h'.2]
        rw [this]
      · rw [ite_eq_right he, ite_eq_right he]
    rw [← key _ _ hphi_in, ← key p' p hin]
    exact vloc_sub P hR d y hoffM
  have hgam : P.gamma hn d Δ high y z p t =
      Δ M p' (P.phi hn high y z t p') + (d.V (P.phi hn high y z t p') - d.V p') := by
    unfold Par.gamma
    rw [← hΔeq, ← hv]
    ring
  have herr : |Δ M p' (P.phi hn high y z t p') - (U (P.phi hn high y z t p') - U p')| ≤
      C * M.card * Real.exp (-agr * s) :=
    (hΔ M y subset_rfl).2.2.2 p' hp'c _ hp't fun x hx => (hoffM x hx).symm
  have hlip : ∀ u : ℝ, |u| ≤ τ / 64 →
      |spinEnergy d U (P.phi hn high y z u p') - spinEnergy d U (P.phi hn high y z u q)| ≤
        8 * (((N.card : ℝ) + 1) ^ 3 * CG) * P.w := by
    intro u hu
    have hqu : P.phi hn high y z u q ∈ chart τ := by
      refine phi_mem_chart P hP hn high y z hq fun e he => ?_
      have h := ends_mem_core P hR hr y e he
      have h3 := hadj e h.1 h.2
      have h4 := hpq _ (hNr h.1)
      have h5 := hpq _ (hNr h.2)
      have h6 : chord q e ≤ chord p e + 2 * P.w := by
        unfold chord
        have k1 := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb n) (p e.1) (q e.tip)
        have k2 := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip) (q e.tip)
        rw [norm_sub_rev (q e.1 : Amb n) (p e.1)] at k1
        linarith
      linarith
    refine energy_lip hG hCG hc N _ _ (fun v hv => ?_) (by linarith) (by linarith)
      (fun v => ?_) hqu (fun e he => ?_)
    · have hvM : v ∉ M := fun h => hv (hMN h)
      rw [phi_off P hP hn high hvM, phi_off P hP hn high hvM, hout v hv]
    · by_cases hvN : v ∈ N
      · have h1 : |P.eta high y v * u| ≤ 1 / 8 := by
          rw [abs_mul, Par.eta, abs_of_nonneg (P.etaFun_nonneg _ _)]
          have := mul_le_mul_of_nonneg_right (P.etaFun_le_one high (siteMaxDist v y))
            (abs_nonneg u)
          linarith
        rw [P.phi_coe, P.phi_coe, hin v hvN]
        refine (flow_lip _ _ h1 _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (hpq _ (hNr hvN)) zero_le_two
      · have hvM : v ∉ M := fun h => hvN (hMN h)
        rw [phi_off P hP hn high hvM, phi_off P hP hn high hvM, hout v hvN, sub_self, norm_zero]
        linarith
    · have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
      have h2 : siteDist e.tip e.1 = 1 := by rw [MovesMixture.siteDist_comm', h1]
      have hr12 : e.1 ∈ P.readSet y ∧ e.tip ∈ P.readSet y := by
        rcases he with he | he
        · exact ⟨hNr he, adjacent_core_mem_readSet P y he h2⟩
        · exact ⟨adjacent_core_mem_readSet P y he h1, hNr he⟩
      have h3 := hch _ hr12.1 _ hr12.2 h1
      have h4 := hpq _ hr12.1
      have h5 := hpq _ hr12.2
      have h6 : chord q e ≤ τ / 24 + 2 * P.w := by
        unfold chord
        have k1 := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb n) (p e.1) (q e.tip)
        have k2 := norm_sub_le_norm_sub_add_norm_sub (p e.1 : Amb n) (p e.tip) (q e.tip)
        rw [norm_sub_rev (q e.1 : Amb n) (p e.1)] at k1
        linarith
      have h7 := chord_phi_le P hn high y z u q e
      linarith
  have h0 : |(0 : ℝ)| ≤ τ / 64 := by
    rw [abs_zero]
    positivity
  have hzero : ∀ f : Config (Site R R) n, P.phi hn high y z 0 f = f := by
    intro f
    funext x
    unfold Par.phi
    rw [mul_zero, MovesInitialSelectors.flowSphere_zero]
    rfl
  have l1 := hlip t ht
  have l0 := hlip 0 h0
  rw [hzero, hzero] at l0
  have hsplit : P.gamma hn d Δ high y z p t -
      (along P hn (spinEnergy d U) high y z q t - along P hn (spinEnergy d U) high y z q 0) =
      (Δ M p' (P.phi hn high y z t p') - (U (P.phi hn high y z t p') - U p')) +
      (spinEnergy d U (P.phi hn high y z t p') - spinEnergy d U (P.phi hn high y z t q)) -
      (spinEnergy d U p' - spinEnergy d U q) := by
    rw [hgam]
    unfold along
    rw [hzero]
    unfold spinEnergy
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith

end SigmaModel.CompactTerminalSelectors
