module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Setting
public import SigmaModel.Proofs.Moves.InitialSelectors.Flow
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bond sums as sums over adjacent sites (P2:L1686–1706)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The energies read by the computed tests, written as sums over the adjacent pairs of a set of
sites, so that they are carried over by a bijection preserving adjacency.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactTerminalSelectors

open SigmaModel.MovesInitialSelectors

variable {n R : ℕ} [NeZero R]

omit [NeZero R] in
/-- The two ends of a bond are adjacent. -/
theorem siteDist_ends (hR : 3 ≤ R) (e : Bond R) : siteDist e.1 e.tip = 1 := by
  have h1 : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have h2 : e.tip ≠ e.1 := by
    have : Fact (1 < R) := ⟨by omega⟩
    intro h
    have h3 : e.1 + step R R e.2 = e.1 := h
    rw [add_eq_left] at h3
    rcases Fin.exists_fin_two.mp ⟨e.2, rfl⟩ with h4 | h4 <;> rw [h4] at h3
    · exact one_ne_zero (α := ZMod R) (by simpa [step] using congrArg Prod.fst h3)
    · exact one_ne_zero (α := ZMod R) (by simpa [step] using congrArg Prod.snd h3)
  have h5 : siteDist e.1 e.tip ≠ 0 := fun h =>
    h2 ((Bg.PathGeometry.dist_zero_iff _ _).mp h).symm
  omega

/-- A symmetric sum over the adjacent pairs of `B` is a sum over the bonds inside `B`. -/
theorem pairSum_bonds (hR : 3 ≤ R) (B : Finset (Site R R)) (F : Site R R → Site R R → ℝ)
    (hsym : ∀ a c, F a c = F c a) :
    Par.pairSum B F / 2 = ∑ e : Bond R, if e.1 ∈ B ∧ e.tip ∈ B then F e.1 e.tip else 0 := by
  have h : Par.pairSum B F = ∑ x, ∑ x', if siteDist x x' = 1 then
      (if x ∈ B ∧ x' ∈ B then F x x' else 0) else 0 := by
    unfold Par.pairSum
    rw [← Fintype.sum_ite_mem B]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx, ← Fintype.sum_ite_mem B]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx' : x' ∈ B <;> simp [hx, hx']
    · simp [hx]
  rw [h, sum_adjacent hR, Finset.sum_add_distrib]
  have h2 : (∑ e : Bond R, if e.tip ∈ B ∧ e.1 ∈ B then F e.tip e.1 else 0) =
      ∑ e : Bond R, if e.1 ∈ B ∧ e.tip ∈ B then F e.1 e.tip else 0 :=
    Finset.sum_congr rfl fun e _ => by rw [hsym]; simp only [and_comm]
  rw [h2]
  ring

theorem power_eq_squarePower (hR : 3 ≤ R) (q : Config (Site R R) n) (y : Site R R) (m : ℕ) :
    Par.power q y m = squarePower q y m :=
  pairSum_bonds hR (ball y m) (fun a c => ‖(q a : Amb n) - q c‖ ^ Compact.p) fun a c => by
    rw [norm_sub_rev]

omit [NeZero R] in
theorem power_nonneg' (q : Config (Site R R) n) (y : Site R R) (m : ℕ) :
    0 ≤ Par.power q y m := by
  unfold Par.power Par.pairSum
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => ?_) zero_le_two
  split
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-! ### The penalty on the bonds meeting the moving square -/

theorem ends_mem_readSet (P : Par) (hR : 3 ≤ R) (y : Site R R) (e : Bond R)
    (h : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k) :
    e.1 ∈ P.readSet y ∧ e.tip ∈ P.readSet y := by
  have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
  have h2 : siteDist e.tip e.1 = 1 := by rw [MovesMixture.siteDist_comm', h1]
  have key : ∀ a c : Site R R, siteDist c a = 1 → a ∈ ball y P.k → c ∈ P.readSet y := by
    intro a c hca ha
    refine P.ball_subset_readSet y (m := P.k + 1) (by omega) ?_
    rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm'] at ha ⊢
    have h3 := MovesMixture.siteMaxDist_triangle c a y
    have h4 := MovesMixture.siteMaxDist_le_siteDist c a
    omega
  have self : ∀ a : Site R R, a ∈ ball y P.k → a ∈ P.readSet y := fun a ha =>
    P.ball_subset_readSet y (by omega) ha
  rcases h with h | h
  · exact ⟨self _ h, key _ _ h2 h⟩
  · exact ⟨key _ _ h1 h, self _ h⟩

theorem vloc_eq_sum (P : Par) (hR : 3 ≤ R) (d : Tests) (y : Site R R)
    (q : Config (Site R R) n) :
    P.vloc d y q = ∑ e : Bond R, if e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k then
      d.ζ * d.B d.δ (chord q e) else 0 := by
  unfold Par.vloc
  rw [pairSum_bonds hR]
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
    · simp [ite_eq_left h, ite_eq_left (ends_mem_readSet P hR y e h), chord]
    · simp [ite_eq_right h]
  · intro a c
    rw [norm_sub_rev]
    simp only [or_comm]

/-- For fields agreeing off the moving square, the local penalty has the same differences as the
full penalty. -/
theorem vloc_sub (P : Par) (hR : 3 ≤ R) (d : Tests) (y : Site R R) {q q' : Config (Site R R) n}
    (h : ∀ x ∉ ball y P.k, q' x = q x) :
    P.vloc d y q' - P.vloc d y q = d.V q' - d.V q := by
  rw [vloc_eq_sum P hR, vloc_eq_sum P hR, Tests.V, Tests.V, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k
  · simp only [ite_eq_left he]
  · have h1 := not_or.mp he
    have hc : chord q' e = chord q e := by
      unfold chord
      rw [h _ h1.1, h _ h1.2]
    simp only [ite_eq_right he, hc, sub_self]

/-! ### The weighted sum truncated at the cutoff radius -/

/-- The power of a chord with the chord cutoff. -/
@[expose] noncomputable def gcut (d : Tests) (a : ℝ) : ℝ := a ^ Compact.p * (1 - d.chordCut.f a)

theorem continuous_gcut (d : Tests) : Continuous (gcut d) :=
  (continuous_id.rpow_const fun _ => Or.inr (by norm_num [Compact.p])).mul
    (continuous_const.sub d.chordCut.smooth.continuous)

theorem exists_gcut_lip (d : Tests) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
      |gcut d a - gcut d b| ≤ L * |a - b| := by
  have h : ContDiff ℝ 1 (gcut d) := by
    refine (contDiff_id.rpow_const_of_le (p := Compact.p) (m := 1)
      (by norm_num [Compact.p])).mul (contDiff_const.sub (d.chordCut.smooth.of_le ?_))
    exact WithTop.coe_le_coe.mpr le_top
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 2) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun a ha b hb => ?_⟩
  simpa [Real.dist_eq] using hK.dist_le_mul a ha b hb

/-- The sites read by the switch at `x`. -/
@[expose] def switchSet (d : Tests) (x : Site R R) : Finset (Site R R) :=
  neighbourhood {x} (d.rcut + 2)

/-- The term of the truncated weighted sum on a pair of adjacent sites. -/
@[expose] noncomputable def ezeroTerm (d : Tests) (x a c : Site R R) (t : ℝ) : ℝ :=
  if min (siteDist x a) (siteDist x c) ≤ d.rcut then
    Real.exp (-d.rate * (min (siteDist x a) (siteDist x c) : ℕ)) * gcut d t else 0

/-- The truncated weighted sum as a sum over adjacent sites. -/
@[expose] noncomputable def ezeroPair (d : Tests) (x : Site R R) (q : Config (Site R R) n) : ℝ :=
  Par.pairSum (switchSet d x) (fun a c => ezeroTerm d x a c ‖(q a : Amb n) - q c‖) / 2

theorem ezero_eq (hR : 3 ≤ R) (d : Tests) (x : Site R R) (q : Config (Site R R) n) :
    d.Ezero q x = ezeroPair d x q := by
  unfold ezeroPair
  rw [pairSum_bonds hR]
  swap
  · intro a c
    unfold ezeroTerm
    rw [norm_sub_rev, min_comm]
  unfold Tests.Ezero
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : bondDistance x e ≤ d.rcut
  · have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
    have h2 : siteDist e.tip e.1 = 1 := by rw [MovesMixture.siteDist_comm', h1]
    have hm : e.1 ∈ switchSet d x ∧ e.tip ∈ switchSet d x := by
      have t1 := Bg.PathGeometry.dist_triangle e.1 e.tip x
      have t2 := Bg.PathGeometry.dist_triangle e.tip e.1 x
      have c1 := MovesMixture.siteDist_comm' x e.1
      have c2 := MovesMixture.siteDist_comm' x e.tip
      unfold bondDistance at h
      constructor <;> refine MovesMixture.mem_nbhd.mpr ⟨x, Finset.mem_singleton_self _, ?_⟩ <;>
        omega
    have h' : min (siteDist x e.1) (siteDist x e.tip) ≤ d.rcut := h
    rw [ite_eq_left h, ite_eq_left hm, ezeroTerm, ite_eq_left h', gcut, chord, bondDistance,
      mul_assoc]
  · have h' : ¬min (siteDist x e.1) (siteDist x e.tip) ≤ d.rcut := h
    rw [ite_eq_right h, ezeroTerm, ite_eq_right h', ite_self]

omit [NeZero R] in
theorem chord_mem_Icc (a c : Sph n) : ‖(a : Amb n) - c‖ ∈ Icc (0 : ℝ) 2 := by
  refine ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  norm_num

theorem card_nbhd_le (x : Site R R) (s : ℕ) :
    (neighbourhood {x} s).card ≤ (2 * s + 1) ^ 2 := by
  refine (Finset.card_le_card fun a ha => ?_).trans (MovesMixture.card_ball_le x s)
  obtain ⟨c, hc, h⟩ := MovesMixture.mem_nbhd.mp ha
  rw [Finset.mem_singleton] at hc
  subst hc
  rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm']
  exact (MovesMixture.siteMaxDist_le_siteDist _ _).trans h

/-- The truncated weighted sum is Lipschitz in the sup norm, uniformly in the torus. -/
theorem exists_ezero_lip (d : Tests) (hrate : 0 ≤ d.rate) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (n : ℕ) (x : Site R R)
      (q q' : Config (Site R R) n) (w : ℝ), 0 ≤ w →
      (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ C * w := by
  obtain ⟨L, hL, hlip⟩ := exists_gcut_lip d
  set N : ℝ := (((2 * (d.rcut + 2) + 1) ^ 2 : ℕ) : ℝ) with hN
  refine ⟨N * N * L, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL,
    fun R _ n x q q' w hw h => ?_⟩
  set B := switchSet d x with hB
  have hcard : (B.card : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast card_nbhd_le x (d.rcut + 2)
  have hterm : ∀ a ∈ B, ∀ c ∈ B,
      |(if siteDist a c = 1 then ezeroTerm d x a c ‖(q a : Amb n) - q c‖ else 0) -
        (if siteDist a c = 1 then ezeroTerm d x a c ‖(q' a : Amb n) - q' c‖ else 0)| ≤
        L * (2 * w) := by
    intro a ha c hc
    have h0 : 0 ≤ L * (2 * w) := mul_nonneg hL (by positivity)
    unfold ezeroTerm
    split_ifs
    · rw [← mul_sub, abs_mul, Real.abs_exp]
      have he : Real.exp (-d.rate * (min (siteDist x a) (siteDist x c) : ℕ)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hrate (Nat.cast_nonneg _))
      refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
      refine (hlip _ (chord_mem_Icc _ _) _ (chord_mem_Icc _ _)).trans
        (mul_le_mul_of_nonneg_left ?_ hL)
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith [h a ha, h c hc]
    all_goals simpa using h0
  have hsum : |Par.pairSum B (fun a c => ezeroTerm d x a c ‖(q a : Amb n) - q c‖) -
      Par.pairSum B (fun a c => ezeroTerm d x a c ‖(q' a : Amb n) - q' c‖)| ≤
      N * (N * (L * (2 * w))) := by
    have h0 : 0 ≤ L * (2 * w) := mul_nonneg hL (by positivity)
    unfold Par.pairSum
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul B _ (N * (L * (2 * w))) fun a ha => ?_).trans ?_
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul B _ _ fun c hc => hterm a ha c hc).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard h0
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) h0)
  unfold ezeroPair
  rw [← hB, ← sub_div, abs_div, abs_two]
  refine (div_le_div_of_nonneg_right hsum zero_le_two).trans_eq ?_
  ring

end SigmaModel.CompactTerminalSelectors
