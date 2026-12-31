module

public import SigmaModel.Proofs.Loc.Score.Kinetic
public import SigmaModel.Proofs.Loc.Score.KineticChart
public import SigmaModel.Proofs.Loc.Score.PolyAction
public import SigmaModel.Proofs.Loc.Score.Smooth

/-! Kinetic, polynomial and smooth terms of the restored score action, L3050–L3070. -/

public section

namespace SigmaModel.LocScore

private theorem polyOrders_indices (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3 := by
  rcases p with ⟨j, h⟩
  simp [polyOrders] at hp
  rcases hp with h | h | h | h | h <;> omega

private theorem polyScale_bound {p : ℕ × ℕ} (hp : p ∈ polyOrders) {b U D d : ℝ}
    (hb : 1 ≤ b) (hD : 1 ≤ D) (hU : 0 ≤ U) (_hd : 0 ≤ d)
    (hVel : d ≤ U / Real.sqrt b) :
    b ^ ((p.2 : ℤ) - p.1) * (8 * (p.2 : ℝ) *
      ((D / Real.sqrt b) ^ 2) ^ (p.2 - 1) * (D / Real.sqrt b) * d) ≤
      24 * D ^ 5 * U * b⁻¹ := by
  obtain ⟨hj, hh, hh3⟩ := polyOrders_indices p hp
  have hb0 := zero_lt_one.trans_le hb
  have hs := Real.sqrt_pos.2 hb0
  have hProd : (D / Real.sqrt b) * (U / Real.sqrt b) = (D * U) / b := by
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hb0.le]
  have hD2 : (D / Real.sqrt b) ^ 2 = D ^ 2 / b := by rw [div_pow, Real.sq_sqrt hb0.le]
  have hcancel :
      b ^ ((p.2 : ℤ) - p.1) *
        (8 * (p.2 : ℝ) * (D ^ 2 / b) ^ (p.2 - 1) * (D * U / b)) =
      8 * (p.2 : ℝ) * D ^ (2 * (p.2 - 1) + 1) * U * (b ^ p.1)⁻¹ := by
    rw [zpow_sub₀ hb0.ne', zpow_natCast, zpow_natCast, div_pow, ← pow_mul, pow_add]
    have hpow : b ^ p.2 = b ^ (p.2 - 1) * b :=
      (congrArg (fun k : ℕ => b ^ k) (Nat.sub_add_cancel hh).symm).trans (pow_succ _ _)
    rw [hpow]
    field_simp [hb0.ne']
  calc
    _ ≤ b ^ ((p.2 : ℤ) - p.1) * (8 * (p.2 : ℝ) *
      ((D / Real.sqrt b) ^ 2) ^ (p.2 - 1) * (D / Real.sqrt b) * (U / Real.sqrt b)) := by
        gcongr
    _ = 8 * (p.2 : ℝ) * D ^ (2 * (p.2 - 1) + 1) * U * (b ^ p.1)⁻¹ := by
      rw [hD2, mul_assoc (8 * _ * _), hProd, hcancel]
    _ ≤ _ := by
      have hp₁ : b ≤ b ^ p.1 := by
        have h := pow_le_pow_right₀ hb hj
        rwa [pow_one] at h
      have hinv : (b ^ p.1)⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 hp₁
      have hpow : D ^ (2 * (p.2 - 1) + 1) ≤ D ^ 5 := pow_le_pow_right₀ hD (by omega)
      have hh3' : (p.2 : ℝ) ≤ 3 := by exact_mod_cast hh3
      rw [show (24 : ℝ) = 8 * 3 by norm_num]
      gcongr

theorem polyRestored_deriv_bound {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) {σ : ℕ → ℕ → ℝ} {C b u r U D : ℝ}
    (hcoef : CoefBound (K.poly i) σ C) (hSym : K.sym = Finset.univ)
    (hb : 1 ≤ b) (hr : 0 ≤ r) (hD : 1 ≤ D) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (q : Config G n) (j : G) (R : Amb n →L[ℝ] Amb n) (hR : Bg.SpinSkew R)
    (hVel : ‖R‖ ≤ U / Real.sqrt b)
    (hchord : ∀ x y, (T.graphDist j x : ℝ) ≤ r → (T.graphDist j y : ℝ) ≤ r →
      ‖(q x : Amb n) - q y‖ ≤ D / Real.sqrt b) :
    ∃ v, HasDerivAt (fun t => ∑ p ∈ polyOrders,
      b ^ ((p.2 : ℤ) - p.1) * retainedPolyOrder T K i u r p q (siteCurve j R q t)) v 0 ∧
      |v| ≤ 120 * (2 * r + 1) ^ 2 * C * D ^ 5 * U * b⁻¹ := by
  classical
  have hd (p : ℕ × ℕ) (hp : p ∈ polyOrders) :=
    retainedPolyOrder_bound T K i p hp (u := u) hcoef hSym hr
    (by positivity : 0 ≤ D / Real.sqrt b) q j R hR hchord
  choose v hv hvb using hd
  let f p := deriv (fun t => retainedPolyOrder T K i u r p q (siteCurve j R q t)) 0
  have hDer (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      HasDerivAt (fun t => retainedPolyOrder T K i u r p q (siteCurve j R q t)) (f p) 0 :=
    (hv p hp).congr_deriv (hv p hp).deriv.symm
  refine ⟨∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * f p,
    HasDerivAt.fun_sum fun p hp => (hDer p hp).const_mul _, ?_⟩
  have hb0 := zero_lt_one.trans_le hb
  have hc (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      |b ^ ((p.2 : ℤ) - p.1) * f p| ≤
        (2 * r + 1) ^ 2 * C * (24 * D ^ 5 * U * b⁻¹) := by
    have hF : f p = v p hp := (hv p hp).deriv
    rw [hF, abs_mul, abs_of_nonneg (zpow_nonneg hb0.le _)]
    refine (mul_le_mul_of_nonneg_left (hvb p hp) (zpow_nonneg hb0.le _)).trans ?_
    rw [show b ^ ((p.2 : ℤ) - p.1) *
      ((2 * r + 1) ^ 2 * C *
       (8 * (p.2 : ℝ) * ((D / Real.sqrt b) ^ 2) ^ (p.2 - 1) * (D / Real.sqrt b) * ‖R‖)) =
      (2 * r + 1) ^ 2 * C * (b ^ ((p.2 : ℤ) - p.1) *
       (8 * (p.2 : ℝ) * ((D / Real.sqrt b) ^ 2) ^ (p.2 - 1) * (D / Real.sqrt b) * ‖R‖)) by ring]
    exact mul_le_mul_of_nonneg_left (polyScale_bound hp hb hD hU (norm_nonneg _) hVel)
      (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hc).trans_eq ?_)
  have hcard : polyOrders.card = 5 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num
  ring

theorem restoredAction_eq {A : ℕ → ℝ} {F : FormClass}
    (φ : ℝ → ℝ) {L : ℕ} [NeZero L] (K : StepRules) {C_L : ℝ}
    (hK : K.geom.IsValid φ L C_L) (hg : (ordinaryGrid φ L).IsRegular A)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hC : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (i a c : ℕ) [NeZero a] [NeZero c] (ha : 3 ≤ a) {n : ℕ}
    (b u r : ℝ) (f : TermFamily ℝ n (Site a c)) (base q : Config (Site a c) n) :
    let T := Periods.square a c
    (-locExponent T K i b u f true r base q) =
      b / 2 * (∑ x, inner ℝ (q x : Amb n)
        (∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y • (q y : Amb n))) +
      (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * retainedPolyOrder T K i u r p base q) +
      smoothAction (T := T) f u r base q := by
  classical
  intro T
  have he := rectangleKineticVector φ L K.geom hK hg κ C hκ hκ₀ hC i a c ha q
  rw [← he]
  unfold locExponent
  simp only [Bool.true_or, ite_eq_left, one_mul, true_implies]
  let A₀ (e : EdgeOf (Site a c)) := K.geom.c₀ * ‖T.diff q e‖ ^ 2
  let B₀ (e : EdgeOf (Site a c)) :=
    ‖K.geom.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2
  let P₀ := ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * retainedPolyOrder T K i u r p base q
  let S₀ := smoothAction (T := T) f u r base q
  change -((-b) * (∑ e, (A₀ e / 2 + B₀ e / 2)) - P₀ - S₀) =
    b / 2 * (∑ e, (A₀ e + B₀ e)) + P₀ + S₀
  have hk : (-b) * (∑ e, (A₀ e / 2 + B₀ e / 2)) =
      -(b / 2) * (∑ e, (A₀ e + B₀ e)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [hk]
  ring

theorem exponentChart_bound {A : ℕ → ℝ} {F : FormClass}
    (φ : ℝ → ℝ) {L : ℕ} [NeZero L] (K : StepRules) {C_L : ℝ}
    (hK : K.geom.IsValid φ L C_L) (hc₀ : K.geom.c₀ ≤ 1) (hSym : K.sym = Finset.univ)
    (hg : (ordinaryGrid φ L).IsRegular A) (κ : ℕ → Lattice → ℝ)
    (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hC : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (i a c : ℕ) [NeZero a] [NeZero c] (ha : 3 ≤ a) {n : ℕ}
    {b β u r δ B D U : ℝ} {M : ℕ} {σ : ℕ → ℕ → ℝ} (hcoef : CoefBound (K.poly i) σ C_L)
    (hbase : i = 0 → b = β)
    (hb : 1 ≤ b) (hu : 0 < u) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hD : 1 ≤ D) (hU : 0 ≤ U) (hC_L : 0 ≤ C_L) (hδ : 0 ≤ δ)
    (f : TermFamily ℝ n (Site a c))
    (hf : 0 < i → f.IsRegular (Periods.square a c) 8 M u 64 δ)
    (q : Config (Site a c) n) (e : Sph n) (j : Site a c) (d : Amb n)
    (hd : inner ℝ (e : Amb n) d = 0)
    (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) (q j : Amb n))
    (hz : ‖chartCoord b e (q j)‖ ≤ B)
    (hLoc : ∀ k, ((Periods.square a c).graphDist j k : ℝ) ≤ r →
      0 ≤ inner ℝ (e : Amb n) (q k : Amb n) ∧ ‖chartCoord b e (q k)‖ ≤ B)
    (hChord : ∀ x y, ((Periods.square a c).graphDist j x : ℝ) ≤ r →
      ((Periods.square a c).graphDist j y : ℝ) ≤ r →
      ‖(q x : Amb n) - q y‖ ≤ D / Real.sqrt b)
    (hVel : ‖chartGenerator b e (q j) d‖ ≤ U / Real.sqrt b)
    (hVel' : ‖chartGenerator b e (q j) d‖ ≤ u)
    (hTail : Real.exp (-(F.rate / 2) * r) ≤ b⁻¹) :
    let T := Periods.square a c
    let R := chartGenerator b e (q j) d
    let expo := if i = 0 then fun q' => -periodEnergy T.proj β q'
      else locExponent T K i b u f true r q
    let Kt := foldKernel T.lift T.proj (convKer (κ i))
    ∃ v, HasDerivAt (fun t => -expo (siteCurve j R q t)) v 0 ∧
      |v - inner ℝ d (∑ k, Kt j k • chartCoord b e (q k))| ≤
        2 * B * (B ^ 2 + 2) * F.upper * ‖d‖ * b⁻¹ +
          120 * (2 * r + 1) ^ 2 * C_L * D ^ 5 * U * b⁻¹ + (2 * r + 1) ^ 2 * δ := by
  intro T R expo Kt
  have hb0 := zero_lt_one.trans_le hb
  have hξ0 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hξ
  have hR := chartGenerator_skew b e (q j) d
  obtain ⟨hSymm, hZero⟩ := foldedForm_properties T (hκ i)
  have hWeight := (foldedForm_weighted T (hκ i)).1 j
  have hWeight' : (∑ k, Real.exp (F.rate / 2 * T.graphDist j k) * |Kt j k|) ≤ F.upper := by
    simpa only [tsum_fintype, Real.norm_eq_abs] using hWeight.2
  have hUp : 0 ≤ F.upper := (Finset.sum_nonneg fun k _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg (Kt j k))).trans hWeight'
  let vK := inner ℝ d (∑ k, Kt j k • chartCoord b e (q k)) -
    inner ℝ (chartCoord b e (q j)) d *
      ((∑ y, Kt j y * inner ℝ (e : Amb n) (q y : Amb n)) / inner ℝ (e : Amb n) (q j : Amb n))
  have hK' := chartKinetic_deriv Kt hSymm hb0 j q e d hd hξ0
  have hKE := chartKinetic_error T Kt j e q d hb0 (div_nonneg F.rate_pos.le (by norm_num))
    hB hUp (hZero j) hWeight' hξ hz hLoc hTail
  let fk t := b / 2 * (∑ x, inner ℝ (siteCurve j R q t x : Amb n)
    (∑ y, Kt x y • (siteCurve j R q t y : Amb n)))
  have hKder : HasDerivAt fk vK 0 := hK'
  let pred := inner ℝ d (∑ k, Kt j k • chartCoord b e (q k))
  have hErr : |vK - pred| ≤ 2 * B * (B ^ 2 + 2) * F.upper * ‖d‖ * b⁻¹ := by
    simpa only [vK, pred, sub_sub_cancel_left, abs_neg] using hKE
  by_cases hi : i = 0
  · subst i
    refine ⟨vK, ?_, hErr.trans ?_⟩
    · have he : (fun t => -expo (siteCurve j R q t)) = fk := by
        funext t
        simp only [expo, ite_eq_left rfl, neg_neg, fk, Kt, ← hbase rfl]
        exact periodEnergy_folded φ L K.geom hK hc₀ hg κ C hκ hκ₀ hC a c ha b _
      exact he.symm ▸ hKder
    · linarith [show 0 ≤ 120 * (2 * r + 1) ^ 2 * C_L * D ^ 5 * U * b⁻¹ by positivity,
        show 0 ≤ (2 * r + 1) ^ 2 * δ by positivity]
  · obtain ⟨vP, hPder, hPE⟩ := polyRestored_deriv_bound T K i hcoef hSym hb hr hD hU hC_L
      q j R hR hVel hChord
    obtain ⟨vS, hSder, hSE⟩ :=
      smoothAction_deriv_bound (hf (Nat.pos_of_ne_zero hi)) hu hr q j R hR hVel'
    refine ⟨vK + vP + vS, ?_, ?_⟩
    · have he : (fun t => -expo (siteCurve j R q t)) =
          fun t => fk t + (∑ p ∈ polyOrders,
          b ^ ((p.2 : ℤ) - p.1) * retainedPolyOrder T K i u r p q (siteCurve j R q t)) +
          smoothAction (T := T) f u r q (siteCurve j R q t) := by
        funext t
        simp only [expo, ite_eq_right hi, fk, Kt]
        exact restoredAction_eq φ K hK hg κ C hκ hκ₀ hC i a c ha b u r f q _
      exact he.symm ▸ ((hKder.add hPder).add hSder)
    · change |vK + vP + vS - pred| ≤ _
      rw [show vK + vP + vS - pred = (vK - pred + vP) + vS by ring]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hErr hPE)) hSE)

end SigmaModel.LocScore
