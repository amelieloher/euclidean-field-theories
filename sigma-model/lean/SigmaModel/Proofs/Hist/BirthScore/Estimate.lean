module

public import SigmaModel.Proofs.Hist.BirthScore.Bounds
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import Mathlib.Analysis.Complex.Exponential

/-!
# The weighted score of one birth

`λ_g |D log λ_g|²` with the reciprocal weight is bounded by a factor which is
summable over histories, times one plus a moment of the members at the block
(P2:L2120–2128).
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ} {r : State X Y n} {E : Set d.Word}

/-- The facts on the words which the estimates use, with their growth rate `M`. -/
structure Words (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ)
    (r : State X Y n) (M : ℝ) : Prop extends Facts d C P c₀ cPath r where
  nonempty : ∀ g : d.Word, g.IsHistory d.cap → g.sites.Nonempty
  jets : ∀ g : d.Word, g.IsHistory d.cap → ∀ s m (I : Fin m → X ⊕ Y) v, m ≤ 9 →
    (∀ i, ‖v i‖ ≤ 1) → |jointJet (d.localWeight g) s I v| ≤ Real.exp (M * g.1.count)

variable {M : ℝ}

theorem Words.factor_le (hW : Words d C P c₀ cPath r M) {g : d.Word}
    (hg : g.IsHistory d.cap) : d.localWeight g r ≤ Real.exp (M * g.1.count) := by
  have h := hW.jets g hg r 0 ![] ![] (by norm_num) (fun i => i.elim0)
  have he : jointJet (d.localWeight g) r ![] ![] = d.localWeight g r := by
    unfold jointJet jet
    rw [iteratedFDeriv_zero_apply]
    exact normalizedExtension_amb (d.localWeight g) r
  rw [he] at h
  exact (le_abs_self _).trans h

/-- Taylor's inequality for the local factor (P2:L2110–2114). -/
theorem Words.sq_q_le (hW : Words d C P c₀ cPath r M) {g : d.Word}
    (hg : g.IsHistory d.cap) (hpos : 0 < d.localWeight g r) (z : X ⊕ Y) {v : Amb n}
    (hv : ‖v‖ ≤ 1) :
    qf d r z v g ^ 2 * d.localWeight g r ≤ 2 * Real.exp (M * g.1.count) := by
  have h := sq_jet_le (hW.factor g hg) (localWeight_nonneg hW.rules g)
    (Real.exp (M * g.1.count)) (Real.exp_pos _).le
    (fun s I u hu => hW.jets g hg s 2 I u (by norm_num) hu) r z v hv
  unfold qf
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpos 2)]
  calc _ ≤ 2 * Real.exp (M * g.1.count) * d.localWeight g r * d.localWeight g r :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = _ := by ring

theorem q_eq_zero (hF : Facts d C P c₀ cPath r) {g : d.Word} (hg : g.IsHistory d.cap)
    (z : X ⊕ Y) (v : Amb n) (hz : d.blockOf z ∉ g.sites) : qf d r z v g = 0 := by
  have h1 := hasDerivAt_jet (hF.diffFactor hg) z v
  have h2 : HasDerivAt (fun t => d.localWeight g (curve r z v t)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (d.localWeight g r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    refine localWeight_local hF.rules hg _ _ fun w hw => ?_
    have hne : w ≠ z := fun h => hz (h ▸ hw)
    rw [joinState_curve_of_ne r hne]
  unfold qf
  rw [h1.unique h2, zero_div]

/-- Each inverse failure lowers the exponent (P2:L2042–2044). -/
theorem exponent_drop (hF : Facts d C P c₀ cPath r) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) :
    d.exponent r (Collection.insert γ g) - d.exponent r γ ≤ -(d.b * (c₀ * g.1.count)) := by
  obtain ⟨hγ, hh, -, hpos, hc⟩ := hg
  have h := (hF.support γ hγ.2.1 fun k hk => closed_of_pos (hγ.2.2 k hk).2).2 g hh
    (closed_of_pos hpos) hc
  have hb : 0 ≤ d.b := zero_le_one.trans hF.rules.positive.2.1
  have := mul_le_mul_of_nonneg_left h hb
  unfold StepData.exponent
  linarith

open scoped Classical in
theorem Words.rate_le (hW : Words d C P c₀ cPath r M) (γ : d.Collection) (g : d.Word) :
    d.rate E r γ g ≤ if g.IsHistory d.cap then
      Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) else 0 := by
  unfold StepData.rate
  by_cases ha : d.admits E r γ g
  · rw [ite_eq_left ha, ite_eq_left ha.2.1, sub_eq_add_neg (M * _), Real.exp_add]
    exact mul_le_mul (hW.factor_le ha.2.1)
      (Real.exp_le_exp.mpr (exponent_drop hW.toFacts ha)) (Real.exp_pos _).le
      (Real.exp_pos _).le
  · rw [ite_eq_right ha]
    by_cases hh : g.IsHistory d.cap
    · rw [ite_eq_left hh]
      exact (Real.exp_pos _).le
    · rw [ite_eq_right hh]

/-- The moment of the members whose sites contain the block `x`. -/
@[expose] def moment (x : Site R R) (Λ : ℝ) (γ : d.Collection) : ℝ :=
  ((memberList γ).map fun g => if x ∈ g.sites then Λ ^ g.1.count else 0).sum

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem moment_nonneg (x : Site R R) {Λ : ℝ} (hΛ : 0 ≤ Λ) (γ : d.Collection) :
    0 ≤ moment x Λ γ := by
  refine List.sum_nonneg fun t ht => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ht
  split
  · exact pow_nonneg hΛ _
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem pow_hits_le (h : RuleProperties d C P c₀ cPath) (x : Site R R) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) :
    ((C ^ 2) ^ hits x γ) ^ 2 ≤ 1 + moment x (C ^ 4) γ := by
  have h4 : ((C ^ 2) ^ hits x γ) ^ 2 = (C ^ 4) ^ hits x γ := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  rw [h4]
  exact pow_countP_le h (memberList γ) (fun g hg => member_history hγ hg)
    (memberList_pairwise hγ) x (C ^ 4) (one_le_pow₀ h.positive.1)

/-- The part of the bound which is summed over histories. -/
@[expose] noncomputable def W (d : StepData X Y (Site R R) J n) (x : Site R R)
    (M c₀ Λ α : ℝ) (g : d.Word) : ℝ :=
  Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) * Real.exp (Λ * g.1.count) *
    Real.exp (α / 16 * setDiameter g.sites) *
    Real.exp (-(α / 2) * setDistance {x} g.sites)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The greatest distance to the sites is at most the distance plus the diameter. -/
theorem sup_dist_le (x : Site R R) {A : Finset (Site R R)} (hA : A.Nonempty) :
    A.sup (siteDist x) ≤ setDistance {x} A + setDiameter A := by
  obtain ⟨y, hy, hyd⟩ := exists_mem_setDistance x hA
  refine Finset.sup_le fun w hw => ?_
  refine (CompactLocalCentres.siteDist_triangle x y w).trans ?_
  rw [hyd]
  refine Nat.add_le_add_left ?_ _
  exact (Finset.le_sup (f := fun w => siteDist y w) hw).trans
    (Finset.le_sup (f := fun y => A.sup fun w => siteDist y w) hy)

/-- The real inequality behind the bound for one birth. -/
theorem combine (a eD q T w e ind Q F F₂ G L B Mo : ℝ) (ha : 0 ≤ a) (heD : 0 ≤ eD)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hMo : 0 ≤ Mo) (h1 : eD * (q ^ 2 * a) ≤ 2 * e * ind)
    (h4 : T ^ 2 ≤ Q * B * L * (1 + Mo) * F₂) (h10 : a * eD ≤ e) (h16 : ind * w ≤ G * F)
    (h17 : F₂ * w ≤ G * F) :
    a * eD * (q + T) ^ 2 * w ≤ (4 + 2 * Q) * B * (1 + Mo) * (e * L * G * F) := by
  have h11 : a * eD * (q + T) ^ 2 ≤ 4 * e * ind + 2 * e * (Q * B * L * (1 + Mo) * F₂) := by
    have h12 : (q + T) ^ 2 ≤ 2 * q ^ 2 + 2 * T ^ 2 := by nlinarith [sq_nonneg (q - T)]
    have h13 : 0 ≤ a * eD := mul_nonneg ha heD
    have h14 := mul_le_mul h10 h4 (sq_nonneg T) he
    calc _ ≤ a * eD * (2 * q ^ 2 + 2 * T ^ 2) := mul_le_mul_of_nonneg_left h12 h13
      _ = 2 * (eD * (q ^ 2 * a)) + 2 * (a * eD * T ^ 2) := by ring
      _ ≤ _ := by linarith
  have h18 : 1 ≤ B * (1 + Mo) * L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB (le_add_of_nonneg_right hMo)) hL
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hQBL : 0 ≤ Q * B * L * (1 + Mo) := by positivity
  calc _ ≤ (4 * e * ind + 2 * e * (Q * B * L * (1 + Mo) * F₂)) * w :=
        mul_le_mul_of_nonneg_right h11 hw
    _ = 4 * e * (ind * w) + 2 * e * (Q * B * L * (1 + Mo)) * (F₂ * w) := by ring
    _ ≤ 4 * e * (G * F) + 2 * e * (Q * B * L * (1 + Mo)) * (G * F) :=
        add_le_add (mul_le_mul_of_nonneg_left h16 (mul_nonneg (by norm_num) he))
          (mul_le_mul_of_nonneg_left h17 (mul_nonneg (mul_nonneg (by norm_num) he) hQBL))
    _ ≤ 4 * e * (G * F) * (B * (1 + Mo) * L) +
          2 * e * (Q * B * L * (1 + Mo)) * (G * F) :=
        add_le_add (le_mul_of_one_le_right (by positivity) h18) le_rfl
    _ = _ := by ring

/-- The change of the derivative of the exponent, squared. -/
theorem sq_DE_sub_le (hF : Facts d C P c₀ cPath r) {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ}
    (hi : Incoming d C P α sStar) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) (hne : g.sites.Nonempty) (z : X ⊕ Y) {v : Amb n}
    (hv : ‖v‖ ≤ 1) :
    (DE d r z v (Collection.insert γ g) - DE d r z v γ) ^ 2 ≤
      (2 * C ^ 2 * Real.exp α) ^ 2 * d.b ^ (2 * P + 2) * Real.exp (C ^ 4 * g.1.count) *
        (1 + moment (d.blockOf z) (C ^ 4) γ) *
        Real.exp (-α * setDistance {d.blockOf z} g.sites) := by
  have hC : 0 ≤ C := zero_le_one.trans hF.rules.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hF.rules.positive.2.1
  have h3 := abs_DE_sub_le hF hα hi hg hne z hv
  have h6 := pow_hits_le hF.rules (d.blockOf z) hg.1.2.1
  have hMo : 0 ≤ moment (d.blockOf z) (C ^ 4) γ := moment_nonneg _ (pow_nonneg hC 4) γ
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h5
  refine h5.trans ?_
  have h7 : Real.exp (-(α / 2) * setDistance {d.blockOf z} g.sites) ^ 2 ≤
      Real.exp (-α * setDistance {d.blockOf z} g.sites) := by
    rw [sq, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have h8 : ((C ^ 2) ^ g.1.count) ^ 2 ≤ Real.exp (C ^ 4 * g.1.count) := by
    have : ((C ^ 2) ^ g.1.count) ^ 2 = (C ^ 4) ^ g.1.count := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [this, mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (pow_nonneg hC 4)
      (by linarith [Real.add_one_le_exp (C ^ 4)]) _
  have h9 : (d.b * (2 * C ^ 2 * d.b ^ P * Real.exp α)) ^ 2 =
      (2 * C ^ 2 * Real.exp α) ^ 2 * d.b ^ (2 * P + 2) := by
    rw [pow_add, pow_mul']
    ring
  have h10 : ∀ A G H F : ℝ, (d.b * (2 * C ^ 2 * d.b ^ P * A * G * H * F)) ^ 2 =
      (d.b * (2 * C ^ 2 * d.b ^ P * A)) ^ 2 * G ^ 2 * H ^ 2 * F ^ 2 := fun A G H F => by
    ring
  rw [h10, h9]
  have hQ : 0 ≤ (2 * C ^ 2 * Real.exp α) ^ 2 * d.b ^ (2 * P + 2) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hb _)
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h8 hQ) h6 (sq_nonneg _) ?_) h7
    (sq_nonneg _) ?_
  · exact mul_nonneg hQ (Real.exp_pos _).le
  · exact mul_nonneg (mul_nonneg hQ (Real.exp_pos _).le) (by linarith)

/-- The weighted squared score of one birth (P2:L2120–2124). -/
theorem Words.pointwise (hW : Words d C P c₀ cPath r M) {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ}
    (hi : Incoming d C P α sStar) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E r γ g) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1) {u : ℝ}
    (hu : u ≤ α / 16) :
    d.rate E r γ g * d.birthScore E r z v γ g ^ 2 / spatialWeight d (d.blockOf z) u g ≤
      (4 + 2 * (2 * C ^ 2 * Real.exp α) ^ 2) * d.b ^ (2 * P + 2) *
        (1 + moment (d.blockOf z) (C ^ 4) γ) * W d (d.blockOf z) M c₀ (C ^ 4) α g := by
  have hh := hg.2.1
  have hpos := hg.2.2.2.1
  have hne := hW.nonempty g hh
  have hC : 0 ≤ C := zero_le_one.trans hW.rules.positive.1
  have hb1 : 1 ≤ d.b := hW.rules.positive.2.1
  have hrate : d.rate E r γ g = d.localWeight g r *
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) := by
    unfold StepData.rate
    rw [ite_eq_left hg]
  have hdiv : d.rate E r γ g * d.birthScore E r z v γ g ^ 2 /
        spatialWeight d (d.blockOf z) u g =
      d.localWeight g r *
        Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) *
        (qf d r z v g + (DE d r z v (Collection.insert γ g) - DE d r z v γ)) ^ 2 *
        Real.exp (u * g.sites.sup (siteDist (d.blockOf z))) := by
    rw [hrate, birth_eq hW.toFacts hg z v, spatialWeight, div_eq_mul_inv, ← Real.exp_neg,
      neg_mul, neg_neg]
  have hΔ := Real.exp_le_exp.mpr (exponent_drop hW.toFacts hg)
  have hesplit : Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) =
      Real.exp (M * g.1.count) * Real.exp (-(d.b * (c₀ * g.1.count))) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h10 : d.localWeight g r *
        Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) ≤
      Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) := by
    rw [hesplit]
    exact mul_le_mul (hW.factor_le hh) hΔ (Real.exp_pos _).le (Real.exp_pos _).le
  -- the indicator of the sites
  obtain ⟨ind, hind, h1⟩ : ∃ ind : ℝ,
      ((d.blockOf z ∈ g.sites ∧ ind = 1) ∨ (d.blockOf z ∉ g.sites ∧ ind = 0)) ∧
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) *
          (qf d r z v g ^ 2 * d.localWeight g r) ≤
        2 * Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) * ind := by
    by_cases hxs : d.blockOf z ∈ g.sites
    · refine ⟨1, Or.inl ⟨hxs, rfl⟩, ?_⟩
      rw [mul_one, hesplit]
      refine (mul_le_mul hΔ (hW.sq_q_le hh hpos z hv)
        (mul_nonneg (sq_nonneg _) hpos.le) (Real.exp_pos _).le).trans (le_of_eq ?_)
      ring
    · refine ⟨0, Or.inr ⟨hxs, rfl⟩, ?_⟩
      rw [q_eq_zero hW.toFacts hh z v hxs]
      simp
  -- the reciprocal weight
  have hwle : Real.exp (u * g.sites.sup (siteDist (d.blockOf z))) ≤
      Real.exp (α / 16 * setDistance {d.blockOf z} g.sites) *
        Real.exp (α / 16 * setDiameter g.sites) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
    have h15 : ((g.sites.sup (siteDist (d.blockOf z)) : ℕ) : ℝ) ≤
        (setDistance {d.blockOf z} g.sites : ℝ) + setDiameter g.sites := by
      exact_mod_cast sup_dist_le (d.blockOf z) hne
    exact mul_le_mul hu h15 (Nat.cast_nonneg _) (by linarith)
  have h16 : ind * Real.exp (u * g.sites.sup (siteDist (d.blockOf z))) ≤
      Real.exp (α / 16 * setDiameter g.sites) *
        Real.exp (-(α / 2) * setDistance {d.blockOf z} g.sites) := by
    rcases hind with ⟨hxs, rfl⟩ | ⟨-, rfl⟩
    · have hD0 : setDistance {d.blockOf z} g.sites = 0 := by
        have h1 := setDistance_le_of_mem (d.blockOf z) hxs
        have h2 : siteDist (d.blockOf z) (d.blockOf z) = 0 := by simp [siteDist]
        omega
      rw [hD0] at hwle ⊢
      simpa using hwle
    · rw [zero_mul]
      positivity
  have h17 : Real.exp (-α * setDistance {d.blockOf z} g.sites) *
        Real.exp (u * g.sites.sup (siteDist (d.blockOf z))) ≤
      Real.exp (α / 16 * setDiameter g.sites) *
        Real.exp (-(α / 2) * setDistance {d.blockOf z} g.sites) := by
    refine (mul_le_mul_of_nonneg_left hwle (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h0 : (0 : ℝ) ≤ setDistance {d.blockOf z} g.sites := Nat.cast_nonneg _
    nlinarith [mul_nonneg hα h0]
  have hind0 : 0 ≤ ind := by
    rcases hind with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  rw [hdiv]
  unfold W
  refine combine _ _ _ _ _ _ ind _ _ _ _ _ _ _ hpos.le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (sq_nonneg _) (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg (pow_nonneg hC 4) (Nat.cast_nonneg _)))
    (one_le_pow₀ hb1) (moment_nonneg _ (pow_nonneg hC 4) γ) h1
    (sq_DE_sub_le hW.toFacts hα hi hg hne z hv) h10 h16 h17

end SigmaModel.HistoryBirthScore
