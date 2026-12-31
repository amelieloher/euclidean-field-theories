module

public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Proofs.Del.LocalIncrement.Kernel
public import SigmaModel.Proofs.Del.LocalIncrement.Energy

/-!
# The pieces of `DelLocalIncrement` (P2:L4476–4480)

The scales of a change of radius `rad / h`, the clamped pair of fields, the quadratic increment
against the gradient distance, and the vanishing of the penalties of short bonds.
-/

public section

namespace SigmaModel.DelLocalIncrement

open Compact Stiff Del

/-! ### The scales -/

/-- A spacing `h`, a change radius `ρ` of order `rad / h` and a margin `S` of order `1 / h`. -/
structure Scales (rad h : ℝ) (ρ S : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1/10
  rad_one : 1 ≤ rad
  lowerρ : rad/h ≤ ρ
  upperρ : (ρ:ℝ) ≤ rad/h + 1
  lowerS : 1/h ≤ S
  upperS : (S:ℝ) ≤ 1/h + 1

private theorem exp_neg_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ n.factorial / t^n := by
  have h := Real.pow_div_factorial_le_exp t ht.le n
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  exact h

namespace Scales

variable {rad h : ℝ} {ρ S : ℕ} (s : Scales rad h ρ S)

include s

theorem le_one : h ≤ 1 := s.small.trans (by norm_num)

theorem inv_le : 1/h ≤ rad/h := div_le_div_of_nonneg_right s.rad_one s.pos.le

theorem ten_le_inv : 10 ≤ 1/h := by
  rw [le_div_iff₀ s.pos]; linarith [s.small]

theorem S_pos : 0 < S := by
  have : (0:ℝ) < S := by linarith [s.ten_le_inv, s.lowerS]
  exact_mod_cast this

theorem two_le_ρ : 2 ≤ ρ := by
  have : (2:ℝ) ≤ ρ := by linarith [s.ten_le_inv, s.lowerρ, s.inv_le]
  exact_mod_cast this

theorem h_le_rpow : h ≤ h^(3/5 : ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_ge s.pos s.le_one (show (3/5 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

theorem disk : 2*((((ρ+S : ℕ) : ℝ)+1)*h)^2 ≤ (2*rad+6)^2 := by
  have h1 : (((ρ+S : ℕ) : ℝ)+1)*h ≤ rad+2 := by
    have h2 : ((ρ+S : ℕ) : ℝ)+1 ≤ rad/h + 1/h + 3 := by
      push_cast; linarith [s.upperρ, s.upperS]
    refine (mul_le_mul_of_nonneg_right h2 s.pos.le).trans ?_
    have h3 : (rad/h + 1/h + 3)*h = rad+1+3*h := by
      have := s.pos.ne'
      field_simp
    linarith [s.small]
  have h0 : 0 ≤ (((ρ+S : ℕ) : ℝ)+1)*h := by have := s.pos; positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [s.rad_one]

theorem card_le {N : ℕ} [NeZero N] (o : Site N N) :
    ((Compact.ball o ρ).card : ℝ) ≤ (2*rad+3)^2/h^2 := by
  have h2 : ((Compact.ball o ρ).card : ℝ) ≤ (2*(ρ:ℝ)+1)^2 := by
    exact_mod_cast card_ball_le o ρ
  have h3 : 2*(ρ:ℝ)+1 ≤ (2*rad+3)/h := by
    have h4 : (2*rad+3)/h = 2*(rad/h) + 3*(1/h) := by ring
    linarith [s.upperρ, s.ten_le_inv]
  rw [← div_pow]
  exact h2.trans (pow_le_pow_left₀ (by positivity) h3 2)

/-- The exponentially small errors at range at least `1 / h`. -/
private theorem exp_range {a : ℝ} (ha : 0 < a) (m : ℕ) {l : ℕ} (hl : 1/h ≤ l) :
    Real.exp (-a * l) ≤ m.factorial / a^m * h^m := by
  have hh := s.pos
  have h1 : Real.exp (-a * l) ≤ Real.exp (-(a/h)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hl ha.le
    rw [mul_one_div] at this
    linarith
  refine h1.trans ((exp_neg_le m (div_pos ha hh)).trans_eq ?_)
  have := hh.ne'
  have := ha.ne'
  rw [div_pow]
  field_simp

/-- The error of the locality of the increments. -/
theorem locality_error {N : ℕ} [NeZero N] (o : Site N N) {C η : ℝ} (hC : 0 ≤ C)
    (hη : 0 < η) : C * (Compact.ball o ρ).card * Real.exp (-η * S) ≤
      C * (2*rad+3)^2 * (6/η^3) * h^(3/5 : ℝ) := by
  have hh := s.pos
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (s.card_le o) hC) (s.exp_range hη 3 s.lowerS)
    (Real.exp_nonneg _) (by positivity)).trans ?_
  have h6 : (((3:ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have he : C * ((2*rad+3)^2/h^2) * (((3:ℕ).factorial : ℕ) / η^3 * h^3) =
      C * (2*rad+3)^2 * (6/η^3) * h := by
    have := hh.ne'
    have := hη.ne'
    rw [h6]; field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left s.h_le_rpow (by positivity)

/-- The far part of the energy near the change. -/
theorem far_error {N : ℕ} [NeZero N] (o : Site N N) {κ : ℝ} (hκ : 0 < κ) :
    ((Compact.ball o ρ).card : ℝ) * Real.exp (-κ * S) ≤ 2/κ^2 * (2*rad+3)^2 := by
  have hh := s.pos
  refine (mul_le_mul (s.card_le o) (s.exp_range hκ 2 s.lowerS) (Real.exp_nonneg _)
    (by positivity)).trans_eq ?_
  have h6 : (((2:ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have := hh.ne'
  have := hκ.ne'
  rw [h6]; field_simp

/-- The bound of `l.cpt.changes` at these scales is `O(h^(3/5))`. -/
theorem remainder_error {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    B * ((ρ:ℝ)^3 * (h^(9/10 : ℝ))^4 + Real.exp (-η * ρ)) ≤
      B * ((rad+1)^3 + 1/η) * h^(3/5 : ℝ) := by
  have hh := s.pos
  have h35 : 0 ≤ h^(3/5 : ℝ) := Real.rpow_nonneg hh.le _
  have hρ3 : (ρ:ℝ)^3 ≤ (rad+1)^3/h^3 := by
    have h2 : (ρ:ℝ) ≤ (rad+1)/h := by
      have h3 : (rad+1)/h = rad/h + 1/h := by ring
      linarith [s.upperρ, s.ten_le_inv]
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
  have hpow : (h^(9/10 : ℝ))^4 = h^3 * h^(3/5 : ℝ) := by
    rw [← Real.rpow_natCast (h^(9/10 : ℝ)) 4, ← Real.rpow_mul hh.le,
      ← Real.rpow_natCast h 3, ← Real.rpow_add hh]
    norm_num
  have hfirst : (ρ:ℝ)^3 * (h^(9/10 : ℝ))^4 ≤ (rad+1)^3 * h^(3/5 : ℝ) := by
    rw [hpow]
    refine (mul_le_mul_of_nonneg_right hρ3 (by positivity)).trans_eq ?_
    have := hh.ne'
    field_simp
  have hsecond : Real.exp (-η * ρ) ≤ 1/η * h^(3/5 : ℝ) := by
    refine (s.exp_range hη 1 (s.inv_le.trans s.lowerρ)).trans ?_
    rw [Nat.factorial_one, Nat.cast_one, pow_one, pow_one]
    exact mul_le_mul_of_nonneg_left s.h_le_rpow (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hB).trans_eq ?_
  ring

end Scales

/-! ### The clamped pair -/

/-- Two fields with all chords at most `c` which agree with `q`, `q'` in the window of radius
`W` and with each other off the ball of radius `ρ`. -/
theorem exists_clamped {N n : ℕ} [NeZero N] (o : Site N N) {ρ W : ℕ} (hW : ρ+1 ≤ W)
    (hN : 4*W+4 ≤ N) (q q' : Config (Site N N) n)
    (hag : ∀ x ∉ Compact.ball o ρ, q x = q' x) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ e : Bond N, e.1 ∈ Compact.ball o W → chord q e ≤ c)
    (hq' : ∀ e : Bond N, e.1 ∈ Compact.ball o W → chord q' e ≤ c) :
    ∃ p p' : Config (Site N N) n,
      (∀ x ∈ Compact.ball o W, p x = q x) ∧ (∀ x ∈ Compact.ball o W, p' x = q' x) ∧
      (∀ x ∉ Compact.ball o ρ, p x = p' x) ∧
      (∀ e, chord p e ≤ c) ∧ ∀ e, chord p' e ≤ c := by
  classical
  set p : Config (Site N N) n := fun x => q (clamp o W x) with hp
  set p' : Config (Site N N) n := fun x => if x ∈ Compact.ball o ρ then q' x else p x with hp'
  have hpq (x) (hx : x ∈ Compact.ball o W) : p x = q x := by simp only [hp, clamp_of_mem hx]
  have hpq' (x) (hx : x ∈ Compact.ball o W) : p' x = q' x := by
    by_cases h1 : x ∈ Compact.ball o ρ
    · exact ite_eq_left h1
    · simp only [hp', ite_eq_right h1, hpq x hx]
      exact hag x h1
  have hchp (e : Bond N) : chord p e ≤ c := chord_clamp_le hN hc hq e
  refine ⟨p, p', hpq, hpq', fun x hx => (ite_eq_right hx).symm, hchp, fun e => ?_⟩
  by_cases h1 : e.1 ∈ Compact.ball o ρ ∨ e.tip ∈ Compact.ball o ρ
  · have h2 : e.1 ∈ Compact.ball o (ρ+1) := by
      rcases h1 with h1 | h1
      exacts [mem_ball_mono h1 (by omega), base_mem_ball h1]
    have h3 : e.1 ∈ Compact.ball o W := mem_ball_mono h2 hW
    have h4 : e.tip ∈ Compact.ball o W := by
      rcases h1 with h1 | h1
      exacts [mem_ball_mono (tip_mem_ball h1) hW, mem_ball_mono h1 (by omega)]
    have h5 : chord p' e = chord q' e := by
      unfold chord
      rw [hpq' _ h3, hpq' _ h4]
    rw [h5]
    exact hq' e h3
  · obtain ⟨h2, h3⟩ := not_or.mp h1
    have h4 : chord p' e = chord p e := by
      unfold chord
      rw [show p' e.1 = p e.1 from ite_eq_right h2, show p' e.tip = p e.tip from ite_eq_right h3]
    rw [h4]
    exact hchp e

/-! ### The penalties -/

/-- The penalty of a short chord vanishes. -/
private theorem penalty_eq_zero (t : Tests) {δ s : ℝ} (hδ : 0 < δ) (hs : s^2 ≤ δ) :
    t.B δ s = 0 := by
  unfold Tests.B penalty
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun v hv => ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (by positivity)] at hv
  have hv1 : v/δ ≤ 1 := by
    rw [div_le_one hδ]; linarith [hv.2, sq_nonneg s]
  have hv0 : 0 ≤ v/δ := div_nonneg hv.1 hδ.le
  have hg : growth (fun w => 1 - t.penProfile.f w) (v/δ) = 1 := by
    unfold growth
    have h0 : (∫ w in (0:ℝ)..v/δ, (1 - t.penProfile.f w)/w) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun w hw => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hv0] at hw
      simp only [t.penProfile.one w (hw.2.trans hv1), sub_self, zero_div]
    rw [h0, mul_zero, Real.exp_zero]
  simp only [hg, sub_self]

/-- A change which only meets short bonds does not change the penalty. -/
theorem penalty_unchanged {N n : ℕ} [NeZero N] (t : Tests) (hδ : 0 < t.δ) (o : Site N N)
    {ρ W : ℕ} (hW : ρ+1 ≤ W) (q q' : Config (Site N N) n)
    (hag : ∀ x ∉ Compact.ball o ρ, q x = q' x) {c : ℝ} (hc : c^2 ≤ t.δ)
    (hq : ∀ e : Bond N, e.1 ∈ Compact.ball o W → chord q e ≤ c)
    (hq' : ∀ e : Bond N, e.1 ∈ Compact.ball o W → chord q' e ≤ c) : t.V q' = t.V q := by
  unfold Tests.V
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1 ∈ Compact.ball o ρ ∨ e.tip ∈ Compact.ball o ρ
  · have h2 : e.1 ∈ Compact.ball o W := by
      rcases h1 with h1 | h1
      exacts [mem_ball_mono h1 (by omega), mem_ball_mono (base_mem_ball h1) hW]
    have hz (s : Config (Site N N) n) (hs : chord s e ≤ c) : t.B t.δ (chord s e) = 0 :=
      penalty_eq_zero t hδ ((pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hc)
    rw [hz q' (hq' e h2), hz q (hq e h2)]
  · obtain ⟨h2, h3⟩ := not_or.mp h1
    unfold chord
    rw [hag _ h2, hag _ h3]

/-! ### The quadratic part -/

/-- The energy of one side near the change, from the Dirichlet energy of its interpolant. -/
private theorem near_energy_le {κ Cf : ℝ}
    (hfrom : ∀ (R n : ℕ) [NeZero R] (q : Config (Site R R) n) (S : Finset (Site R R))
      (E : Finset (Bond R)) (M : ℕ),
      (∀ x ∈ S, ∀ e : Bond R, siteDist x e.1 ≤ M → e ∈ E) →
      ∑ x ∈ S, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(q x : Amb n) - q y‖^2 ≤
        Cf * (∑ e ∈ E, chord q e ^ 2 + S.card * Real.exp (-κ*M)))
    (hκ : 0 < κ) (hCf : 0 ≤ Cf) {rad h B : ℝ} {ρ S : ℕ} (s : Scales rad h ρ S)
    {N : ℕ} [NeZero N] (o : Site N N) (q t : Spins N 3)
    (hqt : ∀ x ∈ Compact.ball o (ρ+S+1), t x = q x)
    (hE : joinContEnergy (affineField h o q) (joinContDisk (2*rad+6)) ≤ B) :
    ∑ x ∈ Compact.ball o ρ, ∑ y, Real.exp (-(2*κ)*siteDist x y) * ‖(t x : Amb 3) - t y‖^2 ≤
      Cf * (2*B + 2/κ^2 * (2*rad+3)^2) := by
  classical
  have hr : (0:ℝ) ≤ 2*rad+6 := by linarith [s.rad_one]
  refine (hfrom N 3 t (Compact.ball o ρ)
    (Finset.univ.filter (fun e : Bond N => e.1 ∈ Compact.ball o (ρ+S))) S
    (fun x hx e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mem_ball_of_siteDist hx he⟩)).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ (s.far_error o hκ)) hCf)
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : Bond N => e.1 ∈ Compact.ball o (ρ+S)),
      chord t e ^ 2 = ∑ e ∈ Finset.univ.filter (fun e : Bond N => e.1 ∈ Compact.ball o (ρ+S)),
        chord q e ^ 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    have h2 : e.1 ∈ Compact.ball o (ρ+S) := (Finset.mem_filter.mp he).2
    unfold chord
    rw [hqt _ (mem_ball_mono h2 (by omega)), hqt _ (tip_mem_ball h2)]
  rw [h1]
  exact (sum_chord_sq_le_energy s.pos hr o (ρ+S) s.disk q).trans (by linarith)

/-- The quadratic increment of the clamped pair against the gradient distance. -/
theorem quadratic_le {κ Bk rad B : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ) (ρ S N : ℕ) [NeZero N], Scales rad h ρ S →
      ∀ (K : Matrix (Site N N) (Site N N) ℝ), K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      (∀ x y, |K x y| ≤ Bk * Real.exp (-(2*κ)*siteDist x y)) →
      ∀ (o : Site N N) (q q' p p' : Spins N 3),
        (∀ x ∉ Compact.ball o ρ, q x = q' x) →
        (∀ x ∈ Compact.ball o (ρ+S+1), p x = q x) →
        (∀ x ∈ Compact.ball o (ρ+S+1), p' x = q' x) →
        (∀ x ∉ Compact.ball o ρ, p x = p' x) →
        joinContEnergy (affineField h o q) (joinContDisk (2*rad+6)) ≤ B →
        joinContEnergy (affineField h o q') (joinContDisk (2*rad+6)) ≤ B →
        |spinQuadratic K p' - spinQuadratic K p| ≤
          A * Real.sqrt (gradDistanceSq (2*rad+6) (affineField h o q) (affineField h o q')) := by
  obtain ⟨Cg, hCg, hall⟩ := sum_all_le hκ
  obtain ⟨Cf, hCf, hfrom⟩ := sum_from_le hκ
  set F := Cf * (2*B + 2/κ^2 * (2*rad+3)^2) with hF
  refine ⟨Real.sqrt (Bk^2/4 * Cg * (2*F)), Real.sqrt_nonneg _, ?_⟩
  intro h ρ S N _ s K hsym hrow hK o q q' p p' hag hp hp' hpp hE hE'
  classical
  have hr : (0:ℝ) ≤ 2*rad+6 := by linarith [s.rad_one]
  have h1 := spinQuadratic_increment_sq hsym hrow hK p p' (Compact.ball o ρ) hpp
  have hg (x : Site N N) : (p' x : Amb 3) - p x = (q' x : Amb 3) - q x := by
    by_cases h2 : x ∈ Compact.ball o ρ
    · have h3 : x ∈ Compact.ball o (ρ+S+1) := mem_ball_mono h2 (by omega)
      rw [hp' x h3, hp x h3]
    · rw [← hpp x h2, hag x h2, sub_self, sub_self]
  simp only [hg] at h1
  have hGD : ∑ e : Bond N,
      ‖((q' e.tip : Amb 3) - q e.tip) - ((q' e.1 : Amb 3) - q e.1)‖^2 ≤
      gradDistanceSq (2*rad+6) (affineField h o q) (affineField h o q') := by
    refine le_trans (le_of_eq ?_)
      (sum_diff_sq_le_gradDistance s.pos hr o (ρ+S) s.disk q q')
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_).symm
    have h2 : e.1 ∉ Compact.ball o (ρ+S) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he
    have hS0 := s.S_pos
    have h3 : e.1 ∉ Compact.ball o ρ := fun h => h2 (mem_ball_mono h (by omega))
    have h4 : e.tip ∉ Compact.ball o ρ := fun h =>
      h2 (mem_ball_mono (base_mem_ball h) (by omega))
    rw [hag _ h3, hag _ h4, sub_self, sub_self, sub_self, norm_zero, zero_pow two_ne_zero]
  have h2 := near_energy_le hfrom hκ hCf.le s o q p hp hE
  have h3 := near_energy_le hfrom hκ hCf.le s o q' p' hp' hE'
  rw [← hF] at h2 h3
  have h4 := (hall N 3 fun x => (q' x : Amb 3) - q x).trans
    (mul_le_mul_of_nonneg_left hGD hCg.le)
  have hGD0 : 0 ≤ gradDistanceSq (2*rad+6) (affineField h o q) (affineField h o q') :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hGD
  have h5 : (spinQuadratic K p' - spinQuadratic K p)^2 ≤ Bk^2/4 * Cg * (2*F) *
      gradDistanceSq (2*rad+6) (affineField h o q) (affineField h o q') := by
    refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity))
      (add_le_add h2 h3) ?_ (mul_nonneg (by positivity)
        (mul_nonneg hCg.le hGD0))).trans_eq (by ring))
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have h6 := Real.abs_le_sqrt h5
  rwa [Real.sqrt_mul' _ hGD0] at h6

end SigmaModel.DelLocalIncrement
