module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Analysis
public import SigmaModel.Statements.Moves.FlowTests

/-!
# Strict tests, computed tests, weak tests (P2:L1736–1738, L1769)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

A field near a running field with a direction passing the strict tests passes the computed test.
A field passing the computed test near a field `q` gives the weak tests of `q`, hence all its
certificates.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactTerminalSelectors

variable {n R : ℕ} [NeZero R]

/-- The weak tests of the two flows, in the constants of `P`. -/
@[expose] def WeakTests (P : Par) (n R : ℕ) [NeZero R] (d : Tests)
    (U : Config (Site R R) n → ℝ) (Cflow hpath : ℝ) : Prop :=
  ∀ q ∈ chart (n := n) (R := R) d.τ, ∀ (y : Site R R) (high : Bool),
    (∀ e : Bond R, e.1 ∈ ball y (P.radius high) ∨ e.tip ∈ ball y (P.radius high) →
      chord q e ≤ d.τ / 8) →
    (high = true → P.amin / 2 ≤ squarePower q y P.l ∧ squarePower q y P.l ≤ 12 * d.T ∧
      squarePower q y (4 * P.l) ≤ 2 * P.Λ * squarePower q y P.l) →
    ∀ z : Sph n,
      flowFirst (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤
        P.b ^ (-1 / 2 : ℝ) →
      flowSecond (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤
        -2 * (if high then P.κ * squarePower q y P.l else P.hOrd) →
    ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath (P.eta high y) z q Q →
      (∀ t, 0 ≤ t → t ≤ 1 →
        spinEnergy d U (Q (P.time high * t)) - spinEnergy d U q ≤
          Cflow * P.b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2 ∧
        ∀ x, ‖(Q (P.time high * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
      spinEnergy d U (Q (P.time high)) - spinEnergy d U q ≤ -hpath / 2 ∧
      PathRise d q (fun t => Q (P.time high * t)) ∧
      if high then
        decreasesCertificate d.rate (2 * P.radius high + 1) (ball y (P.radius high)) q
          (Q (P.time high))
      else localPowerVariation q (Q (P.time high)) (ball y (P.radius high)) ≤ d.T / 8

/-- What the computed tests need of the volume, the increment and the two small numbers. -/
structure Setup (P : Par) (d : Tests) (U : Config (Site R R) n → ℝ)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
    (C CG c agr : ℝ) (s : ℕ) : Prop where
  radii : P.Radii
  side : 3 ≤ R
  range : 1 ≤ P.r
  dim : 3 ≤ n
  tau_pos : 0 < d.τ
  tau_lt : d.τ < 1
  CG_nonneg : 0 ≤ CG
  c_nonneg : 0 ≤ c
  inc : LocalIncrement d.τ C agr s P.k P.r U Δ
  reg : IsRegularEnergy d.τ CG c (spinEnergy d U)
  h_eq : P.h = Real.exp (-agr * s / 3)
  w_pos : 0 < P.w
  w_exp : 16 * ((((2 * (4 * P.k + P.r + 2) + 1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 * P.w ≤
    Real.exp (-agr * s)
  w_tau : P.w ≤ d.τ / 192
  h_tau : P.h ≤ d.τ / 128
  lam_pos : ∀ high, 0 < P.lam high

/-- The computed slope and curvature are within `B h` of the exact derivatives. -/
theorem exists_deriv_close (C CG agr τ : ℝ) (k : ℕ) (hC : 0 ≤ C) (hCG : 0 ≤ CG)
    (hagr : 0 < agr) (hτ : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n R : ℕ) [NeZero R] (P : Par) (d : Tests)
      (U : Config (Site R R) n → ℝ)
      (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (c : ℝ) (s : ℕ)
      (S : Setup P d U Δ C CG c agr s), P.k = k → d.τ = τ →
      ∀ (high : Bool) (y : Site R R) (z : Sph n) (p q : Config (Site R R) n), q ∈ chart d.τ →
      (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) →
      (∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
        ‖(p a : Amb n) - p c'‖ ≤ d.τ / 24) →
      (∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord q e ≤ d.τ / 8) →
      |P.slope S.dim d Δ high y z p -
          flowFirst (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h ∧
      |P.curv S.dim d Δ high y z p -
          flowSecond (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h := by
  set M0 : ℝ := (((2 * k + 1) ^ 2 : ℕ) : ℝ) with hM0
  have hM00 : 0 ≤ M0 := Nat.cast_nonneg _
  set E : ℝ := max (6 * (M0 + 1) ^ 3 * CG * 64) (C * M0 + CG) + 1 with hE
  have hE0 : 0 < E := by
    have h1 : 0 ≤ C * M0 + CG := add_nonneg (mul_nonneg hC hM00) hCG
    have h2 := le_max_right (6 * (M0 + 1) ^ 3 * CG * 64) (C * M0 + CG)
    linarith
  obtain ⟨B, hB, h⟩ := CompactIncrementDifferences.proof E agr (τ / 64) hE0 hagr
    (by positivity)
  refine ⟨B, hB, ?_⟩
  intro n R _ P d U Δ c s S hk hdτ high y z p q hq hpq hch hqch
  have hτd : 0 < d.τ := S.tau_pos
  obtain ⟨hf3, hf3b⟩ := along_third P S.radii S.dim S.CG_nonneg S.c_nonneg hτd S.reg high y z
    hq hqch (tm := d.τ / 64) le_rfl
  have hclose : ∀ t ∈ Ioo (-(τ / 64)) (τ / 64),
      |P.gamma S.dim d Δ high y z p t -
        (along P S.dim (spinEnergy d U) high y z q t -
          along P S.dim (spinEnergy d U) high y z q 0)| ≤ E * Real.exp (-agr * s) := by
    intro t ht
    have ht' : |t| ≤ d.τ / 64 := by
      rw [hdτ]
      exact (abs_lt.mpr ht).le
    have h1 := gamma_close P S.radii S.side S.range S.dim hτd S.tau_lt S.CG_nonneg S.c_nonneg
      S.inc S.reg high y z hq S.w_pos.le (S.w_tau.trans (by linarith)) hpq hch ht'
    refine h1.trans ?_
    have hcard : ((ball y P.k).card : ℝ) ≤ M0 := by
      rw [hM0, ← hk]
      exact_mod_cast MovesMixture.card_ball_le y P.k
    have hcore : 16 * ((((neighbourhood (ball y P.k) P.r).card : ℝ) + 1) ^ 3 * CG) * P.w ≤
        CG * Real.exp (-agr * s) := by
      have hN : ((neighbourhood (ball y P.k) P.r).card : ℝ) ≤
          (((2 * (4 * P.k + P.r + 2) + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast card_core_le P y
      have h2 := pow_le_pow_left₀ (by positivity) (add_le_add hN (le_refl (1 : ℝ))) 3
      have h3 := mul_le_mul_of_nonneg_right h2 S.w_pos.le
      have h4 := mul_le_mul_of_nonneg_left S.w_exp S.CG_nonneg
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
        S.CG_nonneg)
      linarith
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC)
      (Real.exp_pos (-agr * s)).le
    have h7 := mul_le_mul_of_nonneg_right
      (show C * M0 + CG ≤ E from (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
      (Real.exp_pos (-agr * s)).le
    linarith
  have hthird : ∀ t ∈ Ioo (-(τ / 64)) (τ / 64),
      |deriv (deriv (deriv (along P S.dim (spinEnergy d U) high y z q))) t| ≤ E := by
    intro t ht
    rw [← hdτ] at ht
    refine (hf3b t ht).trans ?_
    rw [hk, ← hM0]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hlt : Real.exp (-agr * s / 3) < τ / 64 := by
    rw [← S.h_eq]
    refine S.h_tau.trans_lt ?_
    rw [hdτ]
    linarith
  rw [hdτ] at hf3
  have key := h s _ _ hf3 hthird hclose hlt
  rw [flowFirst_eq_deriv P S.dim, flowSecond_eq_deriv P S.dim, Par.slope, Par.curv, S.h_eq]
  exact key

/-! ### Adjacent sites and sums of powers -/

omit [NeZero R] in
/-- Adjacent sites are the two ends of a bond. -/
theorem exists_bond_of_adjacent [NeZero R] (hR : 3 ≤ R) {a c : Site R R}
    (h : siteDist a c = 1) : ∃ e : Bond R, (e.1 = a ∧ e.tip = c) ∨ (e.1 = c ∧ e.tip = a) := by
  have h1 : c ∈ Finset.univ.filter fun x => siteDist a x = 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [MovesInitialSelectors.adjacent_eq hR] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1 | h1 | h1
  · exact ⟨(a, 0), Or.inl ⟨rfl, h1.symm⟩⟩
  · exact ⟨(a, 1), Or.inl ⟨rfl, h1.symm⟩⟩
  · refine ⟨(c, 0), Or.inr ⟨rfl, ?_⟩⟩
    change c + step R R 0 = a
    rw [h1, sub_add_cancel]
  · refine ⟨(c, 1), Or.inr ⟨rfl, ?_⟩⟩
    change c + step R R 1 = a
    rw [h1, sub_add_cancel]

theorem exists_rpow_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
    |a ^ Compact.p - b ^ Compact.p| ≤ L * |a - b| := by
  have h : ContDiff ℝ 1 (fun a : ℝ => a ^ Compact.p) :=
    contDiff_id.rpow_const_of_le (p := Compact.p) (m := 1) (by norm_num [Compact.p])
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 2) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun a ha b hb => ?_⟩
  simpa [Real.dist_eq] using hK.dist_le_mul a ha b hb

omit [NeZero R] in
/-- The chord power of a square is Lipschitz in the sup norm on the square. -/
theorem abs_power_sub_le {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
      |a ^ Compact.p - b ^ Compact.p| ≤ L * |a - b|)
    (q q' : Config (Site R R) n) (y : Site R R) {m M : ℕ} (hm : m ≤ M) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ a ∈ ball y m, ‖(q a : Amb n) - q' a‖ ≤ w) :
    |Par.power q y m - Par.power q' y m| ≤
      (((2 * M + 1) ^ 2 : ℕ) : ℝ) * (((2 * M + 1) ^ 2 : ℕ) : ℝ) * L * w := by
  set N : ℝ := (((2 * M + 1) ^ 2 : ℕ) : ℝ) with hN
  have hcard : ((ball y m).card : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast (MovesMixture.card_ball_le y m).trans (Nat.pow_le_pow_left (by omega) 2)
  have h0 : 0 ≤ L * (2 * w) := mul_nonneg hL (by positivity)
  have hterm : ∀ a ∈ ball y m, ∀ c ∈ ball y m,
      |(if siteDist a c = 1 then ‖(q a : Amb n) - q c‖ ^ Compact.p else 0) -
        (if siteDist a c = 1 then ‖(q' a : Amb n) - q' c‖ ^ Compact.p else 0)| ≤
        L * (2 * w) := by
    intro a ha c hc
    split
    · refine (hlip _ (chord_mem_Icc _ _) _ (chord_mem_Icc _ _)).trans
        (mul_le_mul_of_nonneg_left ?_ hL)
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith [h a ha, h c hc]
    · simpa using h0
  have hsum : |Par.pairSum (ball y m) (fun a c => ‖(q a : Amb n) - q c‖ ^ Compact.p) -
      Par.pairSum (ball y m) (fun a c => ‖(q' a : Amb n) - q' c‖ ^ Compact.p)| ≤
      N * (N * (L * (2 * w))) := by
    unfold Par.pairSum
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * (L * (2 * w))) fun a ha => ?_).trans ?_
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun c hc => hterm a ha c hc).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard h0
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) h0)
  unfold Par.power
  rw [← sub_div, abs_div, abs_two]
  refine (div_le_div_of_nonneg_right hsum zero_le_two).trans_eq ?_
  ring

/-! ### The two implications -/

omit [NeZero R] in
theorem flowFirst_const_mul (η : Site R R → ℝ) [NeZero R] (a : ℝ)
    (F : Config (Site R R) n → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    flowFirst η (fun x => a * F x) q z = a * flowFirst η F q z := by
  unfold flowFirst
  rw [← deriv_const_mul_field a]
  congr 1
  funext t
  unfold normalizedExtension
  split
  · rfl
  · rw [mul_zero]

omit [NeZero R] in
theorem flowSecond_const_mul (η : Site R R → ℝ) [NeZero R] (a : ℝ)
    (F : Config (Site R R) n → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    flowSecond η (fun x => a * F x) q z = a * flowSecond η F q z := by
  unfold flowSecond
  have h : (fun t => normalizedExtension (fun x => a * F x)
      (fun x => projectedFlow (η x) t z (q x))) =
      fun t => a * normalizedExtension F (fun x => projectedFlow (η x) t z (q x)) := by
    funext t
    unfold normalizedExtension
    split
    · rfl
    · rw [mul_zero]
  rw [h]
  have h' : deriv (fun t => a * normalizedExtension F (fun x => projectedFlow (η x) t z (q x))) =
      fun t => a * deriv (fun t => normalizedExtension F
        (fun x => projectedFlow (η x) t z (q x))) t :=
    funext fun t => deriv_const_mul_field a
  rw [h', deriv_const_mul_field a]

omit [NeZero R] in
theorem phi_isProjectedPath (P : Par) (hn : 3 ≤ n) (high : Bool) (y : Site R R) (z : Sph n)
    (q : Config (Site R R) n) :
    IsProjectedPath (P.eta high y) z q (fun t => P.phi hn high y z t q) :=
  fun t x => P.phi_coe hn high y z t q x

section

variable {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s)
include S

/-- What the computed test says of the weak tests of a field near the tested one. -/
theorem weak_of_good {B e L Cflow hpath : ℝ}
    (hderiv : ∀ (high : Bool) (y : Site R R) (z : Sph n) (p q : Config (Site R R) n),
      q ∈ chart d.τ → (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) →
      (∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
        ‖(p a : Amb n) - p c'‖ ≤ d.τ / 24) →
      (∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord q e ≤ d.τ / 8) →
      |P.slope S.dim d Δ high y z p - flowFirst (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h ∧
      |P.curv S.dim d Δ high y z p - flowSecond (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h)
    (hW : WeakTests P n R d U Cflow hpath)
    (hL : 0 ≤ L)
    (hlip : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
      |a ^ Compact.p - b ^ Compact.p| ≤ L * |a - b|)
    (he : (((2 * (4 * P.k) + 1) ^ 2 : ℕ) : ℝ) * (((2 * (4 * P.k) + 1) ^ 2 : ℕ) : ℝ) * L * P.w ≤ e)
    (he1 : e ≤ P.amin / 4) (he2 : e ≤ d.T) (he3 : (3 / 2 * P.Λ + 1) * e ≤ P.Λ * P.amin / 4)
    (he4 : 3 * P.κ * e + P.lam true * B * P.h ≤ P.κ * P.amin / 2)
    (hOrd : B * P.h ≤ P.hOrd)
    (hb : ∀ high, P.lam high * B * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2)
    (hΛ : 0 < P.Λ) (hκ : 0 < P.κ)
    {high : Bool} {y : Site R R} {z : Sph n} {p q : Config (Site R R) n} (hq : q ∈ chart d.τ)
    (hpq : ∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w)
    (hg : P.Good S.dim d Δ high y p z) :
    (∀ e' : Bond R, e'.1 ∈ P.readSet y → e'.tip ∈ P.readSet y →
      chord q e' ≤ d.τ / 24 + 2 * P.w) ∧
    (∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (P.phi S.dim high y z (P.time high * t) q) - spinEnergy d U q ≤
        Cflow * P.b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2 ∧
      ∀ x, ‖(P.phi S.dim high y z (P.time high * t) q x : Amb n) - q x‖ ≤ d.τ / 64) ∧
    spinEnergy d U (P.phi S.dim high y z (P.time high) q) - spinEnergy d U q ≤ -hpath / 2 ∧
    PathRise d q (fun t => P.phi S.dim high y z (P.time high * t) q) ∧
    if high then
      decreasesCertificate d.rate (2 * P.radius high + 1) (ball y (P.radius high)) q
        (P.phi S.dim high y z (P.time high) q)
    else localPowerVariation q (P.phi S.dim high y z (P.time high) q) (ball y (P.radius high)) ≤
      d.T / 8 := by
  have hchq : ∀ e' : Bond R, e'.1 ∈ P.readSet y → e'.tip ∈ P.readSet y →
      chord q e' ≤ d.τ / 24 + 2 * P.w := by
    intro e' h1 h2
    have h3 := hg.chord _ h1 _ h2 (siteDist_ends S.side e')
    have h4 := hpq _ h1
    have h5 := hpq _ h2
    unfold chord
    have k1 := norm_sub_le_norm_sub_add_norm_sub (q e'.1 : Amb n) (p e'.1) (q e'.tip)
    have k2 := norm_sub_le_norm_sub_add_norm_sub (p e'.1 : Amb n) (p e'.tip) (q e'.tip)
    rw [norm_sub_rev (q e'.1 : Amb n) (p e'.1)] at k1
    linarith
  have hτ := S.tau_pos
  have hwτ := S.w_tau
  have hch8 : ∀ m ≤ P.k, ∀ e' : Bond R, e'.1 ∈ ball y m ∨ e'.tip ∈ ball y m →
      chord q e' ≤ d.τ / 8 := by
    intro m hm e' he'
    have h1 : e'.1 ∈ ball y P.k ∨ e'.tip ∈ ball y P.k := by
      have hsub : ball y m ⊆ ball y P.k := fun x hx => by
        rw [CompactPass.mem_ball_iff] at hx ⊢
        exact hx.trans hm
      exact he'.imp (fun h => hsub h) fun h => hsub h
    have h2 := ends_mem_readSet P S.side y e' h1
    exact (hchq e' h2.1 h2.2).trans (by linarith)
  have hrad := P.radius_le S.radii high
  obtain ⟨hd1, hd2⟩ := hderiv high y z p q hq hpq hg.chord (hch8 P.k le_rfl)
  have h4l : 4 * P.l ≤ 4 * P.k := by
    have := S.radii.high_le
    omega
  have hpow : ∀ m ≤ 4 * P.k, |Par.power p y m - Par.power q y m| ≤ e := by
    intro m hm
    refine (abs_power_sub_le hL hlip p q y hm S.w_pos.le fun a ha => hpq a ?_).trans he
    exact P.ball_subset_readSet y (by omega) ha
  have hmass : high = true → P.amin / 2 ≤ squarePower q y P.l ∧
      squarePower q y P.l ≤ 12 * d.T ∧
      squarePower q y (4 * P.l) ≤ 2 * P.Λ * squarePower q y P.l ∧
      squarePower q y P.l - e ≤ Par.power p y P.l := by
    intro hh
    obtain ⟨m1, m2, m3⟩ := hg.mass hh
    have a1 := abs_le.mp (hpow P.l (by omega))
    have a4 := abs_le.mp (hpow (4 * P.l) h4l)
    rw [← power_eq_squarePower S.side, ← power_eq_squarePower S.side]
    have h1 : P.amin / 2 ≤ Par.power q y P.l := by linarith [a1.2]
    refine ⟨h1, by linarith [a1.1], ?_, by linarith [a1.1]⟩
    have h2 : Par.power p y P.l ≤ Par.power q y P.l + e := by linarith [a1.2]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 / 2 * P.Λ)
    have h4 := mul_le_mul_of_nonneg_left h1 hΛ.le
    linarith [a4.1]
  have hlam := S.lam_pos high
  have hbh := hb high
  have h1 : flowFirst (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤
      P.b ^ (-1 / 2 : ℝ) := by
    rw [flowFirst_const_mul]
    have h2 := hg.slope_le
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hd1).1 hlam.le
    linarith
  have h2 : flowSecond (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤
      -2 * (if high then P.κ * squarePower q y P.l else P.hOrd) := by
    rw [flowSecond_const_mul]
    have h3 := hg.curv_le
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hd2).1 hlam.le
    have h5 : P.lam high * flowSecond (P.eta high y) (spinEnergy d U) q z ≤
        -3 * P.level high y p + P.lam high * B * P.h := by linarith
    refine h5.trans ?_
    unfold Par.level
    cases hhigh : high
    · have h6 : P.lam false = 1 := rfl
      simp only [Bool.false_eq_true, ite_false, h6, one_mul]
      linarith
    · obtain ⟨m1, -, -, m4⟩ := hmass hhigh
      simp only [ite_true]
      have h6 := mul_le_mul_of_nonneg_left m4 hκ.le
      have h7 := mul_le_mul_of_nonneg_left m1 hκ.le
      linarith
  have key := hW q hq y high (hch8 _ hrad)
    (fun hh => ⟨(hmass hh).1, (hmass hh).2.1, (hmass hh).2.2.1⟩) z h1 h2 _
    (phi_isProjectedPath P S.dim high y z q)
  exact ⟨hchq, key⟩

/-- A field near a running field passes the computed test in every strict direction. -/
theorem good_of_strict {B e L Cflow hpath : ℝ}
    (hderiv : ∀ (high : Bool) (y : Site R R) (z : Sph n) (p q : Config (Site R R) n),
      q ∈ chart d.τ → (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) →
      (∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
        ‖(p a : Amb n) - p c'‖ ≤ d.τ / 24) →
      (∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord q e ≤ d.τ / 8) →
      |P.slope S.dim d Δ high y z p - flowFirst (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h ∧
      |P.curv S.dim d Δ high y z p - flowSecond (P.eta high y) (spinEnergy d U) q z| ≤ B * P.h)
    (hW : WeakTests P n R d U Cflow hpath)
    (hL : 0 ≤ L)
    (hlip : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
      |a ^ Compact.p - b ^ Compact.p| ≤ L * |a - b|)
    (he : (((2 * (4 * P.k) + 1) ^ 2 : ℕ) : ℝ) * (((2 * (4 * P.k) + 1) ^ 2 : ℕ) : ℝ) * L * P.w ≤ e)
    (he1 : e ≤ P.amin / 4) (he2 : e ≤ d.T) (he3 : (P.Λ + 1) * e ≤ P.Λ * P.amin / 4)
    (he4 : 3 * P.κ * e + 2 * P.lam true * B * P.h ≤ P.κ * P.amin / 2)
    (hOrd : 2 * B * P.h ≤ P.hOrd)
    (hb : ∀ high, P.lam high * B * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2)
    (hΛ : 0 < P.Λ) (hκ : 0 < P.κ) (hamin : 0 < P.amin) (hT : 0 < d.T)
    {high : Bool} {y : Site R R} {z : Sph n} {q : Config (Site R R) n}
    (hqc : ∀ e' : Bond R, chord q e' ≤ d.τ / 32)
    (hmass : high = true → P.amin ≤ squarePower q y P.l ∧ squarePower q y P.l ≤ 10 * d.T ∧
      squarePower q y (4 * P.l) ≤ P.Λ * squarePower q y P.l)
    (h1 : flowFirst (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤ 0)
    (h2 : flowSecond (P.eta high y) (fun x => P.lam high * spinEnergy d U x) q z ≤
      -4 * (if high then P.κ * squarePower q y P.l else P.hOrd))
    {p : Config (Site R R) n} (hpq : ∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) :
    P.Good S.dim d Δ high y p z := by
  have hτ := S.tau_pos
  have hwτ := S.w_tau
  set p' : Config (Site R R) n := fun x => if x ∈ P.readSet y then p x else q x with hp'
  have hin : ∀ x ∈ P.readSet y, p' x = p x := fun x hx => ite_eq_left hx
  have hout : ∀ x ∉ P.readSet y, p' x = q x := fun x hx => ite_eq_right hx
  have hp'q : ∀ x, ‖(p' x : Amb n) - q x‖ ≤ P.w := by
    intro x
    by_cases hx : x ∈ P.readSet y
    · rw [hin x hx]
      exact hpq x hx
    · rw [hout x hx, sub_self, norm_zero]
      exact S.w_pos.le
  have hp'e : ∀ e' : Bond R, chord p' e' ≤ d.τ / 24 := by
    intro e'
    have h3 := hp'q e'.1
    have h4 := hp'q e'.tip
    have h5 := hqc e'
    unfold chord at h5 ⊢
    have k1 := norm_sub_le_norm_sub_add_norm_sub (p' e'.1 : Amb n) (q e'.1) (p' e'.tip)
    have k2 := norm_sub_le_norm_sub_add_norm_sub (q e'.1 : Amb n) (q e'.tip) (p' e'.tip)
    rw [norm_sub_rev (q e'.tip : Amb n) (p' e'.tip)] at k2
    linarith
  have hp'c : p' ∈ chart d.τ := fun e' => (hp'e e').trans_lt (by linarith)
  have hqch : q ∈ chart d.τ := fun e' => (hqc e').trans_lt (by linarith)
  have hadj : ∀ u : Config (Site R R) n, (∀ e' : Bond R, chord u e' ≤ d.τ / 24) →
      ∀ a c' : Site R R, siteDist a c' = 1 → ‖(u a : Amb n) - u c'‖ ≤ d.τ / 24 := by
    intro u hu a c' hac
    obtain ⟨e', h | h⟩ := exists_bond_of_adjacent S.side hac
    · rw [← h.1, ← h.2]
      exact hu e'
    · rw [← h.1, ← h.2, norm_sub_rev]
      exact hu e'
  have hp'ch : ∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
      ‖(p' a : Amb n) - p' c'‖ ≤ d.τ / 24 := fun a _ c' _ h => hadj p' hp'e a c' h
  have hp'w : ∀ a ∈ P.readSet y, ‖(p' a : Amb n) - q a‖ ≤ P.w := fun a _ => hp'q a
  have hqch8 : ∀ e' : Bond R, e'.1 ∈ ball y P.k ∨ e'.tip ∈ ball y P.k →
      chord q e' ≤ d.τ / 8 := fun e' _ => (hqc e').trans (by linarith)
  have hp'ch8 : ∀ e' : Bond R, e'.1 ∈ ball y P.k ∨ e'.tip ∈ ball y P.k →
      chord p' e' ≤ d.τ / 8 := fun e' _ => (hp'e e').trans (by linarith)
  obtain ⟨a1, a2⟩ := hderiv high y z p' q hqch hp'w hp'ch hqch8
  obtain ⟨b1, b2⟩ := hderiv high y z p' p' hp'c
    (fun a _ => by rw [sub_self, norm_zero]; exact S.w_pos.le) hp'ch hp'ch8
  have h4l : 4 * P.l ≤ 4 * P.k := by
    have := S.radii.high_le
    omega
  have hpow : ∀ m ≤ 4 * P.k, |Par.power p' y m - Par.power q y m| ≤ e := fun m _ => by
    refine (abs_power_sub_le hL hlip p' q y ‹_› S.w_pos.le fun a _ => hp'q a).trans he
  have hmp : high = true → 3 * P.amin / 4 ≤ Par.power p' y P.l ∧
      Par.power p' y P.l ≤ 11 * d.T ∧
      Par.power p' y (4 * P.l) ≤ 3 / 2 * P.Λ * Par.power p' y P.l := by
    intro hh
    obtain ⟨m1, m2, m3⟩ := hmass hh
    rw [← power_eq_squarePower S.side] at m1 m2
    rw [← power_eq_squarePower S.side, ← power_eq_squarePower S.side] at m3
    have c1 := abs_le.mp (hpow P.l (by omega))
    have c4 := abs_le.mp (hpow (4 * P.l) h4l)
    have k1 : 3 * P.amin / 4 ≤ Par.power p' y P.l := by linarith [c1.1]
    refine ⟨k1, by linarith [c1.2], ?_⟩
    have k2 : Par.power q y P.l ≤ Par.power p' y P.l + e := by linarith [c1.1]
    have k3 := mul_le_mul_of_nonneg_left k2 hΛ.le
    have k4 := mul_le_mul_of_nonneg_left k1 hΛ.le
    have k5 := mul_pos hΛ hamin
    linarith [c4.2]
  have hlam := S.lam_pos high
  have hbh := hb high
  have hs : P.lam high * P.slope S.dim d Δ high y z p' ≤ P.b ^ (-1 / 2 : ℝ) / 2 := by
    rw [flowFirst_const_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp a1).2 hlam.le
    linarith
  have hc : P.lam high * P.curv S.dim d Δ high y z p' ≤
      P.lam high * flowSecond (P.eta high y) (spinEnergy d U) q z + P.lam high * B * P.h := by
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp a2).2 hlam.le
    linarith
  rw [flowSecond_const_mul] at h2
  have hcurv : P.lam high * P.curv S.dim d Δ high y z p' ≤ -3 * P.level high y p' := by
    refine hc.trans ((add_le_add h2 le_rfl).trans ?_)
    unfold Par.level
    cases hhigh : high
    · have h6 : P.lam false = 1 := rfl
      simp only [Bool.false_eq_true, ite_false, h6, one_mul]
      have h7 : 0 ≤ B * P.h := (abs_nonneg _).trans a1
      linarith
    · obtain ⟨m1, -, -⟩ := hmass hhigh
      simp only [ite_true]
      have c1 := abs_le.mp (hpow P.l (by omega))
      rw [← power_eq_squarePower S.side] at m1 ⊢
      have h6 := mul_le_mul_of_nonneg_left
        (show Par.power p' y P.l ≤ Par.power q y P.l + e by linarith [c1.2]) hκ.le
      have h7 := mul_le_mul_of_nonneg_left m1 hκ.le
      have h8 : 0 ≤ P.lam true * B * P.h := by
        rw [mul_assoc]
        exact mul_nonneg (S.lam_pos true).le ((abs_nonneg _).trans a1)
      have h9 := mul_pos hκ hamin
      linarith
  have hweak1 : flowFirst (P.eta high y) (fun x => P.lam high * spinEnergy d U x) p' z ≤
      P.b ^ (-1 / 2 : ℝ) := by
    rw [flowFirst_const_mul]
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp b1).1 hlam.le
    linarith
  have hweak2 : flowSecond (P.eta high y) (fun x => P.lam high * spinEnergy d U x) p' z ≤
      -2 * (if high then P.κ * squarePower p' y P.l else P.hOrd) := by
    rw [flowSecond_const_mul]
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp b2).1 hlam.le
    have h4 : P.lam high * flowSecond (P.eta high y) (spinEnergy d U) p' z ≤
        -3 * P.level high y p' + P.lam high * B * P.h := by linarith
    refine h4.trans ?_
    unfold Par.level
    cases hhigh : high
    · have h6 : P.lam false = 1 := rfl
      simp only [Bool.false_eq_true, ite_false, h6, one_mul]
      have h7 : 0 ≤ B * P.h := (abs_nonneg _).trans a1
      linarith
    · obtain ⟨m1, -, -⟩ := hmp hhigh
      simp only [ite_true]
      rw [← power_eq_squarePower S.side]
      have h6 := mul_le_mul_of_nonneg_left m1 hκ.le
      have h7 : 0 ≤ 3 * P.κ * e := by
        have : 0 ≤ e := (abs_nonneg _).trans (hpow 0 (by omega))
        positivity
      have h8 : 0 ≤ P.lam true * B * P.h := by
        rw [mul_assoc]
        exact mul_nonneg (S.lam_pos true).le ((abs_nonneg _).trans a1)
      have h9 := mul_pos hκ hamin
      linarith
  have hweakm : high = true → P.amin / 2 ≤ squarePower p' y P.l ∧
      squarePower p' y P.l ≤ 12 * d.T ∧
      squarePower p' y (4 * P.l) ≤ 2 * P.Λ * squarePower p' y P.l := by
    intro hh
    obtain ⟨m1, m2, m3⟩ := hmp hh
    rw [← power_eq_squarePower S.side, ← power_eq_squarePower S.side]
    have hp0 := power_nonneg' p' y P.l
    have k := mul_nonneg hΛ.le hp0
    exact ⟨by linarith, by linarith, by linarith⟩
  have key := hW p' hp'c y high
    (fun e' _ => (hp'e e').trans (by linarith)) hweakm z hweak1 hweak2 _
    (phi_isProjectedPath P S.dim high y z p')
  have hdisp : ∀ x, ‖(P.phi S.dim high y z (P.time high) p' x : Amb n) - p' x‖ ≤ d.τ / 64 := by
    intro x
    have := (key.1 1 zero_le_one le_rfl).2 x
    rwa [mul_one] at this
  have hΔ : ∀ t : ℝ, |t| ≤ d.τ / 48 →
      Δ (ball y P.k) p (P.phi S.dim high y z t p) =
        Δ (ball y P.k) p' (P.phi S.dim high y z t p') := by
    intro t ht
    have hz : (p', P.phi S.dim high y z t p') ∈ IncrementPairs (n := n) d.τ (ball y P.k) P.r :=
      incrementPairs_phi P S.radii S.side S.dim hτ high y z ht hp'ch
    have hz' : (p, P.phi S.dim high y z t p) ∈ IncrementPairs (n := n) d.τ (ball y P.k) P.r := by
      refine incrementPairs_phi P S.radii S.side S.dim hτ high y z ht fun a ha c' hc' h => ?_
      have := hp'ch a ha c' hc' h
      rwa [hin a ha, hin c' hc'] at this
    refine (S.inc (ball y P.k) y subset_rfl).1 _ hz' _ hz fun x hx => ?_
    have hx' := core_subset_readSet P y hx
    refine ⟨(hin x hx').symm, ?_⟩
    dsimp only [Par.phi]
    rw [hin x hx']
  have hsame : ∀ t : ℝ, |t| ≤ d.τ / 48 →
      P.gamma S.dim d Δ high y z p t = P.gamma S.dim d Δ high y z p' t := by
    intro t ht
    unfold Par.gamma
    have hv : ∀ f g : Config (Site R R) n, (∀ x ∈ P.readSet y, f x = g x) →
        P.vloc d y f = P.vloc d y g := by
      intro f g h
      unfold Par.vloc Par.pairSum
      refine congrArg (· / 2) (Finset.sum_congr rfl fun a ha =>
        Finset.sum_congr rfl fun c' hc' => ?_)
      dsimp only
      rw [h a ha, h c' hc']
    rw [hΔ t ht, hv p p' fun x hx => (hin x hx).symm,
      hv (P.phi S.dim high y z t p) (P.phi S.dim high y z t p') fun x hx => by
        dsimp only [Par.phi]
        rw [hin x hx]]
  have hh48 : |P.h| ≤ d.τ / 48 := by
    rw [abs_of_nonneg (by rw [S.h_eq]; exact (Real.exp_pos _).le)]
    exact S.h_tau.trans (by linarith)
  have hsl : P.slope S.dim d Δ high y z p = P.slope S.dim d Δ high y z p' := by
    unfold Par.slope
    rw [hsame _ hh48, hsame _ (by rwa [abs_neg])]
  have hcu : P.curv S.dim d Δ high y z p = P.curv S.dim d Δ high y z p' := by
    unfold Par.curv
    rw [hsame _ hh48, hsame _ (by rwa [abs_neg]), hsame 0 (by rw [abs_zero]; positivity)]
  have hpw : ∀ m ≤ 4 * P.k + 1, Par.power p y m = Par.power p' y m := by
    intro m hm
    unfold Par.power Par.pairSum
    refine congrArg (· / 2) (Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun c' hc' => ?_)
    dsimp only
    rw [hin a (P.ball_subset_readSet y hm ha), hin c' (P.ball_subset_readSet y hm hc')]
  have hlv : P.level high y p = P.level high y p' := by
    unfold Par.level
    rw [hpw _ (by have := S.radii.high_le; omega)]
  refine ⟨fun a ha c' hc' h => ?_, fun x => ?_, ?_, ?_, fun hh => ?_⟩
  · have := hp'ch a ha c' hc' h
    rwa [hin a ha, hin c' hc'] at this
  · by_cases hx : x ∈ ball y P.k
    · have hx' : x ∈ P.readSet y := P.ball_subset_readSet y (by omega) hx
      have e1 : P.phi S.dim high y z (P.time high) p x =
          P.phi S.dim high y z (P.time high) p' x := by
        unfold Par.phi
        rw [hin x hx']
      rw [e1, ← hin x hx']
      exact (hdisp x).trans (by linarith)
    · rw [phi_off P S.radii S.dim high hx, sub_self, norm_zero]
      linarith
  · rw [hsl]
    exact hs
  · rw [hcu, hlv]
    exact hcurv
  · rw [hpw _ (by have := S.radii.high_le; omega), hpw _ (by omega)]
    exact hmp hh

end

end SigmaModel.CompactTerminalSelectors
