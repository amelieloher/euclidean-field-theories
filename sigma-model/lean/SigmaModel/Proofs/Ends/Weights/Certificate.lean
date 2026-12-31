module

public import SigmaModel.Proofs.Ends.Weights.Test
public import SigmaModel.Proofs.Ends.Weights.Compare
public import SigmaModel.Statements.Ends.PowerAssembly
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# `CompactReplacementWeights`: full weight and certificate (P2:L1686–1706, L1724–1747)

For a smoothing radius which is small in terms of the local tests (`Radius`), every field near an
accepted replacement passes the sharp test, and a replacement near a field which passes the sharp
test has the certificate of P2:L1686–1706.
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel.CompactReplacementWeights

/-- The bound for the number of bonds meeting a square of radius at most `kf`. -/
@[expose] def touchBound (kf : ℕ) : ℝ := 4 * (2 * kf + 1) ^ 2

/-- The bound for the number of bonds in the truncated weighted sum. -/
@[expose] def nearBound (d : Tests) : ℝ := 4 * (2 * d.rcut + 1) ^ 2

/-- The accuracy needed for the powers of the chords. -/
@[expose] noncomputable def powerTol (d : Tests) (Cw dstar : ℝ) (kf : ℕ) : ℝ :=
  min (dstar / (2 * (Real.exp 6 + Real.exp (-6)) * touchBound kf))
    (min (d.T / (16 * (Cw * d.rate⁻¹ ^ 2))) (d.T / (32 * touchBound kf)))

/-- The accuracy needed for the penalty of one bond. -/
@[expose] noncomputable def penaltyTol (d : Tests) (kf : ℕ) : ℝ :=
  d.δ ^ 20 / (16 * d.ζ * touchBound kf)

/-- The accuracy needed for one term of the truncated weighted sum. -/
@[expose] noncomputable def localTol (d : Tests) : ℝ := 3 * d.T / (10 * nearBound d)

/-- What the smoothing radius `a` has to satisfy; `ρ` is the reading radius of the increment. -/
structure Radius (d : Tests) (Cw dstar C : ℝ) (kf ρ : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  le_one : a ≤ 1
  chords : a ≤ d.τ / 256
  energy : 4 * C * (2 * ((kf : ℝ) + ρ) + 1) ^ 2 * (2 * a) ≤ d.δ ^ 20 / 16
  power : ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, |s - t| ≤ 4 * a →
    |s ^ p - t ^ p| ≤ powerTol d Cw dstar kf
  penalty : ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, |s - t| ≤ 4 * a →
    |d.B d.δ s - d.B d.δ t| ≤ penaltyTol d kf
  local_term : ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, |s - t| ≤ 4 * a →
    |s ^ p * (1 - d.chordCut.f s) - t ^ p * (1 - d.chordCut.f t)| ≤ localTol d

theorem exists_radius {d : Tests} (hd : d.Valid) {Cw dstar C : ℝ} (hCw : 0 < Cw)
    (hds : 0 < dstar) (hC : 0 < C) (kf ρ : ℕ) : ∃ a, Radius d Cw dstar C kf ρ a := by
  obtain ⟨-, -, hζ, -, hτ, -, -, hT, hrate, -, -, -, -, hδ, -⟩ := hd
  have hNt : 0 < touchBound kf := by unfold touchBound; positivity
  have hNe : 0 < nearBound d := by unfold nearBound; positivity
  have hp0 : (0 : ℝ) ≤ p := by norm_num [p]
  have hp : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const hp0
  have h1 : 0 < powerTol d Cw dstar kf := by
    unfold powerTol
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2 : 0 < penaltyTol d kf := by unfold penaltyTol; positivity
  have h3 : 0 < localTol d := by unfold localTol; positivity
  obtain ⟨η1, hη1, m1⟩ := exists_modulus hp h1
  obtain ⟨η2, hη2, m2⟩ := exists_modulus (Compact.penalty_smooth d d.δ).continuous h2
  obtain ⟨η3, hη3, m3⟩ := exists_modulus
    (hp.mul (continuous_const.sub d.chordCut.smooth.continuous)) h3
  let K : ℝ := 4 * C * (2 * ((kf : ℝ) + ρ) + 1) ^ 2 * 2
  have hK : 0 < K := by positivity
  let e := d.δ ^ 20 / 16 / K
  have he : 0 < e := by positivity
  let a := min 1 (min (d.τ / 256) (min e (min (η1 / 4) (min (η2 / 4) (η3 / 4)))))
  have ha : 0 < a := lt_min one_pos (lt_min (by positivity) (lt_min he
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have l1 : a ≤ d.τ / 256 := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : a ≤ e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : a ≤ η1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have l4 : a ≤ η2 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have l5 : a ≤ η3 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨a, ha, min_le_left _ _, l1, ?_,
    fun s hs t ht h => m1 s hs t ht (h.trans (by linarith)),
    fun s hs t ht h => m2 s hs t ht (h.trans (by linarith)),
    fun s hs t ht h => m3 s hs t ht (h.trans (by linarith))⟩
  have h := (le_div_iff₀ hK).mp l2
  calc _ = a * K := by simp only [K]; ring
    _ ≤ _ := h

variable {R : ℕ} [NeZero R]

/-- One torus: a regular energy with a local computed increment. -/
structure Setting (d : Tests) (U : Config (Site R R) 3 → ℝ) (C c agr : ℝ) (s kf ρ : ℕ)
    (Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ) : Prop where
  valid : d.Valid
  C_pos : 0 < C
  regular : IsRegularEnergy d.τ C c U
  inc : LocalIncrement d.τ C agr s kf ρ U Δ
  error : C * (2 * (kf : ℝ) + 1) ^ 2 * Real.exp (-agr * s) ≤ d.δ ^ 20 / 16

/-! ### Comparison of the tests on nearby fields -/

section Compare

variable {d : Tests} {Cw dstar C : ℝ} {kf ρ r : ℕ} {a : ℝ} (h : Radius d Cw dstar C kf ρ a)
  {q q' v v' : Config (Site R R) 3}
  (hv : ∀ x, ‖(v x : Amb 3) - q x‖ ≤ 2 * a) (hv' : ∀ x, ‖(v' x : Amb 3) - q' x‖ ≤ 2 * a)

include h hv in
omit [NeZero R] in
theorem chord_close (e : Bond R) : |chord v e - chord q e| ≤ 4 * a := by
  have := h.pos
  exact (abs_chord_sub_le hv e).trans (by linarith)

include h hv in
omit [NeZero R] in
theorem power_close (e : Bond R) :
    |chord v e ^ p - chord q e ^ p| ≤ powerTol d Cw dstar kf :=
  h.power _ (chord_mem v e) _ (chord_mem q e) (chord_close h hv e)

theorem card_touch_le (y : Site R R) (hr : r ≤ kf) :
    ((touchingBonds (ball y r)).card : ℝ) ≤ touchBound kf := by
  have h1 := card_touching_le (ball y r)
  have h2 := card_ball_le y r
  have h3 : (2 * r + 1) ^ 2 ≤ (2 * kf + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : (touchingBonds (ball y r)).card ≤ 4 * (2 * kf + 1) ^ 2 := by omega
  unfold touchBound
  exact_mod_cast h4

private theorem sum_touch_le (y : Site R R) (hr : r ≤ kf) {f : Bond R → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ e, |f e| ≤ t) : |∑ e ∈ touchingBonds (ball y r), f e| ≤ touchBound kf * t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hf e).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_touch_le y hr) ht

include h hv hv' in
theorem penalty_close (hd : d.Valid) (y : Site R R) (hr : r ≤ kf) :
    |penaltyChange d (ball y r) v v' - penaltyChange d (ball y r) q q'| ≤ d.δ ^ 20 / 8 := by
  have hζ : 0 < d.ζ := hd.2.2.1
  have hNt : 0 < touchBound kf := by unfold touchBound; positivity
  have ht : 0 ≤ penaltyTol d kf := (abs_nonneg _).trans
    (h.penalty 0 ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, by norm_num⟩ (by
      have := h.pos
      rw [sub_self, abs_zero]
      positivity))
  have hb : ∀ e : Bond R, |(d.B d.δ (chord v' e) - d.B d.δ (chord v e)) -
      (d.B d.δ (chord q' e) - d.B d.δ (chord q e))| ≤ 2 * penaltyTol d kf := by
    intro e
    have h1 := h.penalty _ (chord_mem v' e) _ (chord_mem q' e) (chord_close h hv' e)
    have h2 := h.penalty _ (chord_mem v e) _ (chord_mem q e) (chord_close h hv e)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hs := sum_touch_le y hr (by positivity) hb
  unfold penaltyChange
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hζ]
  refine (mul_le_mul_of_nonneg_left hs hζ.le).trans_eq ?_
  unfold penaltyTol
  field_simp
  ring

include h hv hv' in
theorem balance_close (y : Site R R) (hr : r ≤ kf) :
    |replacementBalance v v' (ball y r) - replacementBalance q q' (ball y r)| ≤ dstar / 2 := by
  have hNt : 0 < touchBound kf := by unfold touchBound; positivity
  have ht : 0 ≤ powerTol d Cw dstar kf := (abs_nonneg _).trans (power_close h hv (((0, 0), 0)))
  have h1 := sum_touch_le y hr ht (fun e => power_close h hv' e)
  have h2 := sum_touch_le y hr ht (fun e => power_close h hv e)
  rw [Finset.sum_sub_distrib] at h1 h2
  have hle : powerTol d Cw dstar kf ≤
      dstar / (2 * (Real.exp 6 + Real.exp (-6)) * touchBound kf) := min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at hle
  have h3 : replacementBalance v v' (ball y r) - replacementBalance q q' (ball y r) =
      Real.exp 6 * (replacementPower v' (ball y r) - replacementPower q' (ball y r)) -
        Real.exp (-6) * (replacementPower v (ball y r) - replacementPower q (ball y r)) := by
    unfold replacementBalance
    ring
  unfold replacementPower at h3
  rw [h3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans ?_
  linarith

include h hv hv' in
theorem variation_close (hd : d.Valid) (y : Site R R) (hr : r ≤ kf) :
    |localPowerVariation v v' (ball y r) - localPowerVariation q q' (ball y r)| ≤ d.T / 16 := by
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hNt : 0 < touchBound kf := by unfold touchBound; positivity
  have ht : 0 ≤ powerTol d Cw dstar kf := (abs_nonneg _).trans (power_close h hv (((0, 0), 0)))
  have hb : ∀ e : Bond R, |(|chord v' e ^ p - chord v e ^ p|) -
      (|chord q' e ^ p - chord q e ^ p|)| ≤ 2 * powerTol d Cw dstar kf := by
    intro e
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have h1 := abs_le.mp (power_close h hv' e)
    have h2 := abs_le.mp (power_close h hv e)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hs := sum_touch_le y hr (by positivity) hb
  have hsum : ∀ u u' : Config (Site R R) 3, localPowerVariation u u' (ball y r) =
      ∑ e ∈ touchingBonds (ball y r), |chord u' e ^ p - chord u e ^ p| := fun u u' => by
    unfold localPowerVariation touchingBonds
    rw [Finset.sum_filter]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine hs.trans ?_
  have hle : powerTol d Cw dstar kf ≤ d.T / (32 * touchBound kf) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

include h hv in
omit [NeZero R] in
/-- The maximum test moves by at most `T / 16`. -/
theorem max_close (hd : d.Valid) (hCw : 0 < Cw) (e : Bond R) :
    Cw * d.rate⁻¹ ^ 2 * chord v e ^ p ≤ Cw * d.rate⁻¹ ^ 2 * chord q e ^ p + d.T / 16 := by
  have hrate : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hW : 0 < Cw * d.rate⁻¹ ^ 2 := by positivity
  have hle : powerTol d Cw dstar kf ≤ d.T / (16 * (Cw * d.rate⁻¹ ^ 2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at hle
  have h1 := (abs_le.mp (power_close h hv e)).2
  have h2 := mul_le_mul_of_nonneg_left h1 hW.le
  rw [mul_sub] at h2
  linarith

include h hv in
theorem ezero_close (hd : d.Valid) (x : Site R R) :
    |d.Ezero v x - d.Ezero q x| ≤ 3 * d.T / 10 := by
  have hrate : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hNe : 0 < nearBound d := by unfold nearBound; positivity
  have ht : 0 ≤ localTol d := by
    have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
    unfold localTol
    positivity
  let S := touchingBonds (ball x d.rcut)
  have hS : ∀ u : Config (Site R R) 3, d.Ezero u x =
      ∑ e ∈ S, if bondDistance x e ≤ d.rcut then
        Real.exp (-d.rate * bondDistance x e) * (chord u e ^ p * (1 - d.chordCut.f (chord u e)))
        else 0 := by
    intro u
    unfold Tests.Ezero
    symm
    rw [Finset.sum_subset (Finset.subset_univ S)]
    · simp only [mul_assoc]
    · intro e _ he
      refine ite_eq_right fun hc => he ?_
      simp only [S, touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases min_le_iff.mp hc with h | h
      · exact Or.inl (mem_ball_of_dist h)
      · exact Or.inr (mem_ball_of_dist h)
  have hcard : (S.card : ℝ) ≤ nearBound d := by
    have h1 := card_touching_le (ball x d.rcut)
    have h2 := card_ball_le x d.rcut
    have h3 : S.card ≤ 4 * (2 * d.rcut + 1) ^ 2 := by
      change (touchingBonds (ball x d.rcut)).card ≤ _
      omega
    unfold nearBound
    exact_mod_cast h3
  rw [hS, hS, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ e ∈ S, |(if bondDistance x e ≤ d.rcut then Real.exp (-d.rate * bondDistance x e) *
        (chord v e ^ p * (1 - d.chordCut.f (chord v e))) else 0) -
      (if bondDistance x e ≤ d.rcut then Real.exp (-d.rate * bondDistance x e) *
        (chord q e ^ p * (1 - d.chordCut.f (chord q e))) else 0)| ≤ localTol d := by
    intro e _
    split
    · rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-d.rate * bondDistance x e) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (Nat.cast_nonneg _)
      refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
      exact h.local_term _ (chord_mem v e) _ (chord_mem q e) (chord_close h hv e)
    · rw [sub_self, abs_zero]
      exact ht
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard ht).trans_eq ?_
  unfold localTol
  field_simp

end Compare

section Main

variable {d : Tests} {U : Config (Site R R) 3 → ℝ} {C c agr : ℝ} {s kf ρ : ℕ}
  {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
  (S : Setting d U C c agr s kf ρ Δ)
  {Cw dstar a : ℝ} (h : Radius d Cw dstar C kf ρ a)

include S h in
private theorem increment_close {y : Site R R} {r : ℕ} (hr : r ≤ kf)
    {q q' v v' : Config (Site R R) 3}
    (hq' : ∀ x ∉ ball y r, q' x = q x) (hv' : ∀ x ∉ ball y r, v' x = v x)
    (hqc : q ∈ chart d.τ) (hqc' : q' ∈ chart d.τ)
    (hnear : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord v e ≤ d.τ / 2 ∧ chord v' e ≤ d.τ / 2)
    (hcl : ∀ x, ‖(v x : Amb 3) - q x‖ ≤ 2 * a)
    (hcl' : ∀ x, ‖(v' x : Amb 3) - q' x‖ ≤ 2 * a) :
    |Δ (ball y r) v v' - (U q' - U q)| ≤ d.δ ^ 20 / 8 := by
  have hτ : 0 < d.τ := S.valid.2.2.2.2.1
  have hτ1 : d.τ < 1 := S.valid.2.2.2.2.2.1
  have hC := S.C_pos
  have ha := h.pos
  have hb : 2 * a ≤ d.τ / 16 := by linarith [h.chords]
  have hmono : ball y r ⊆ ball y kf := fun x hx => mem_ball_mono hr hx
  refine (abs_increment_sub_le hC.le hτ1 S.regular S.inc hmono hq' hv' hqc hqc' hnear hb
    hcl hcl').trans ?_
  have hA : ((ball y r).card : ℝ) ≤ (2 * (kf : ℝ) + 1) ^ 2 := by
    have h1 := (card_ball_le y r).trans (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 2 * kf + 1) 2)
    exact_mod_cast h1
  have hN : ((neighbourhood (ball y r) ρ).card : ℝ) ≤ (2 * ((kf : ℝ) + ρ) + 1) ^ 2 := by
    have h1 := (card_nbhd_ball_le y r ρ).trans
      (Nat.pow_le_pow_left (by omega : 2 * (r + ρ) + 1 ≤ 2 * (kf + ρ) + 1) 2)
    exact_mod_cast h1
  have h1 : C * ((ball y r).card : ℝ) * Real.exp (-agr * s) ≤ d.δ ^ 20 / 16 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le)
      (Real.exp_pos _).le) S.error
  have h2 : 4 * C * ((neighbourhood (ball y r) ρ).card : ℝ) * (2 * a) ≤ d.δ ^ 20 / 16 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)) h.energy
  linarith

include S h in
/-- Every field near an accepted replacement passes the sharp test. -/
theorem mem_sharpSet_of_accepted (hsmall : (8 * d.T) ^ (1 / p) < d.τ / 32) (hCw : 0 < Cw)
    {Dsw : ℕ} {high : Bool} {y : Site R R} {r : ℕ} (hr : r ≤ kf)
    {q q' : Config (Site R R) 3} (hacc : ReplacementAccepted d U Cw dstar Dsw high y r q q')
    (P : Config (Site R R ⊕ Site R R) 3)
    (hP : ∀ x, ‖(P x : Amb 3) - joinState (q, q') x‖ ≤ a) :
    P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r := by
  obtain ⟨hE, hoff, hq'small, hdrop, hbranch⟩ := hacc
  have hτ : 0 < d.τ := S.valid.2.2.2.2.1
  have hT : 0 < d.T := S.valid.2.2.2.2.2.2.2.1
  have ha := h.pos
  have hac := h.chords
  have hp0 : (0 : ℝ) < p := by norm_num [p]
  have hqsmall : ∀ e, chord q e ≤ d.τ / 32 := by
    intro e
    have h1 : chord q e ^ p ≤ weightedEnergy d.rate q e.1 := by
      have h0 : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
      have := Finset.single_le_sum
        (f := fun f : Bond R => Real.exp (-d.rate * bondDistance e.1 f) * chord q f ^ p)
        (fun f _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ e)
      simpa [weightedEnergy, h0] using this
    have h2 : weightedEnergy d.rate q e.1 ≤ Ecut d.rate q :=
      le_ciSup (Finite.bddAbove_range _) e.1
    have h3 : chord q e ≤ (8 * d.T) ^ (1 / p) := by
      calc chord q e = (chord q e ^ p) ^ (1 / p) := by
            rw [one_div]
            exact (Real.rpow_rpow_inv (show 0 ≤ chord q e from norm_nonneg _) hp0.ne').symm
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (h1.trans (h2.trans (by linarith))) (by positivity)
    exact h3.trans hsmall.le
  have hqc : q ∈ chart d.τ := fun e => (hqsmall e).trans_lt (by linarith)
  have hqc' : q' ∈ chart d.τ := fun e => (hq'small e).trans_lt (by linarith)
  set v := (replaceOn (ball y r) P).1 with hvdef
  set v' := (replaceOn (ball y r) P).2 with hv'def
  have hv : ∀ x, ‖(v x : Amb 3) - q x‖ ≤ a := fun x => hP (.inl x)
  have hv' : ∀ x, ‖(v' x : Amb 3) - q' x‖ ≤ a := by
    intro x
    by_cases hx : x ∈ ball y r
    · have : v' x = P (.inr x) := by simp [v', replaceOn, hx]
      rw [this]
      exact hP (.inr x)
    · have : v' x = P (.inl x) := by simp [v', replaceOn, hx]
      rw [this, hoff x hx]
      exact hP (.inl x)
  have hv2 : ∀ x, ‖(v x : Amb 3) - q x‖ ≤ 2 * a := fun x => (hv x).trans (by linarith)
  have hv2' : ∀ x, ‖(v' x : Amb 3) - q' x‖ ≤ 2 * a := fun x => (hv' x).trans (by linarith)
  have hvc : ∀ e, chord v e ≤ d.τ / 32 + 2 * a := fun e => by
    have := chord_le_add q v e (hv e.1) (hv e.tip)
    linarith [hqsmall e]
  have hvc' : ∀ e, chord v' e ≤ d.τ / 16 + 2 * a := fun e => by
    have := chord_le_add q' v' e (hv' e.1) (hv' e.tip)
    linarith [hq'small e]
  have hnear : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord v e ≤ d.τ / 2 ∧ chord v' e ≤ d.τ / 2 :=
    fun e _ _ => ⟨(hvc e).trans (by linarith), (hvc' e).trans (by linarith)⟩
  have hinc := increment_close S h hr hoff (replaceOn_off (ball y r) P) hqc hqc' hnear hv2 hv2'
  change Sharp d Cw dstar ρ Dsw Δ high y r v v'
  refine ⟨hnear, fun e _ => ⟨(hvc e).trans (by linarith), (hvc' e).trans (by linarith)⟩,
    ?_, ?_, ?_⟩
  · have h1 := (abs_le.mp hinc).2
    have h2 := (abs_le.mp (penalty_close h hv2 hv2' S.valid y hr)).2
    have h3 := V_sub d hoff
    unfold spinEnergy at hdrop
    linarith
  · intro hh
    rw [hh, ite_eq_left rfl] at hbranch
    have h1 := (abs_le.mp (balance_close h hv2 hv2' y hr)).2
    exact ⟨hbranch.1, by linarith [hbranch.2]⟩
  · intro hh
    rw [hh, ite_eq_right Bool.false_ne_true] at hbranch
    obtain ⟨htest, hrun⟩ := hbranch
    refine ⟨?_, fun x hx => ?_⟩
    · rcases htest with hmax | hvar
      · refine Or.inl fun e he => ?_
        have h1 := max_close h hv2' S.valid hCw e
        linarith [hmax e he]
      · have h1 := (abs_le.mp (variation_close h hv2 hv2' S.valid y hr)).2
        exact Or.inr (by linarith)
    · have h1 := (abs_le.mp (ezero_close h hv2 S.valid x)).2
      have h2 := hrun x hx
      have e1 : (3.2 : ℝ) = 16 / 5 := by norm_num
      have e2 : (3.5 : ℝ) = 7 / 2 := by norm_num
      rw [e1] at h2
      rw [e2]
      linarith

include S h in
/-- The certificate near a field which passes the sharp test, P2:L1686–1706. -/
theorem certificate_of_near (hCw : 0 < Cw) (hds : 0 < dstar) (hR : 3 ≤ R)
    (hsum : ∀ x : Site R R,
      (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) ≤ Cw * d.rate⁻¹ ^ 2)
    {Dsw : ℕ} {high : Bool} {y : Site R R} {r : ℕ} (hr : r ≤ kf)
    {q q' : Config (Site R R) 3} (hoff : ∀ z ∉ ball y r, q z = q' z)
    {P : Config (Site R R ⊕ Site R R) 3} (hPm : P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r)
    (hP : ∀ x, ‖(P x : Amb 3) - joinState (q, q') x‖ ≤ 2 * a) :
    (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
        chord q e ≤ 3 * d.τ / 32 ∧ chord q' e ≤ 3 * d.τ / 32) ∧
      (q ∈ chart d.τ → SpinCertificate d U kf Dsw (d.δ ^ 20 / 4) y q q') := by
  have hτ : 0 < d.τ := S.valid.2.2.2.2.1
  have hT : 0 < d.T := S.valid.2.2.2.2.2.2.2.1
  have hrate : 0 < d.rate := S.valid.2.2.2.2.2.2.2.2.1
  have hδ : 0 < d.δ := S.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha := h.pos
  have hac := h.chords
  change Sharp d Cw dstar ρ Dsw Δ high y r _ _ at hPm
  set v := (replaceOn (ball y r) P).1 with hvdef
  set v' := (replaceOn (ball y r) P).2 with hv'def
  have hv : ∀ x, ‖(v x : Amb 3) - q x‖ ≤ 2 * a := fun x => hP (.inl x)
  have hv' : ∀ x, ‖(v' x : Amb 3) - q' x‖ ≤ 2 * a := by
    intro x
    by_cases hx : x ∈ ball y r
    · have : v' x = P (.inr x) := by simp [v', replaceOn, hx]
      rw [this]
      exact hP (.inr x)
    · have : v' x = P (.inl x) := by simp [v', replaceOn, hx]
      rw [this, ← hoff x hx]
      exact hP (.inl x)
  have htouch : ∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
      chord q e ≤ 3 * d.τ / 32 ∧ chord q' e ≤ 3 * d.τ / 32 := by
    intro e he
    have h0 := hPm.touched e (by simpa [touchingBonds] using he)
    have h1 := (abs_le.mp (chord_close h hv e)).1
    have h2 := (abs_le.mp (chord_close h hv' e)).1
    constructor <;> linarith [h0.1, h0.2]
  refine ⟨htouch, fun hqc => ?_⟩
  have hoff' : ∀ z ∉ ball y r, q' z = q z := fun z hz => (hoff z hz).symm
  have hqc' : q' ∈ chart d.τ := by
    intro e
    by_cases he : e ∈ touchingBonds (ball y r)
    · have := (htouch e (by simpa [touchingBonds] using he)).2
      linarith
    · rw [chord_eq_of_off hoff' he]
      exact hqc e
  have hinc := increment_close S h hr hoff' (replaceOn_off (ball y r) P) hqc hqc' hPm.near hv hv'
  refine ⟨r, hr, hoff, htouch, ?_, ?_⟩
  · have h1 := (abs_le.mp hinc).1
    have h2 := (abs_le.mp (penalty_close h hv hv' S.valid y hr)).1
    have h3 := V_sub d hoff'
    have h4 := hPm.drop
    have h5 : 0 < d.δ ^ 20 := pow_pos hδ 20
    unfold spinEnergy
    linarith
  have hpower := compactReplacementPowerTestsAssembly Bg.TorusPaths.proof R hR d S.valid Cw hCw
    hsum q q' (ball y r) hoff'
  cases high with
  | true =>
    obtain ⟨hrl, hbal⟩ := hPm.high_test rfl
    refine Or.inr fun x => ?_
    have h1 := (abs_le.mp (balance_close h hv hv' y hr)).1
    have hk : d.rate * ((2 * r + 1 : ℕ) : ℝ) ≤ 6 := by
      have hfl := Nat.floor_le (show 0 ≤ 1 / d.rate by positivity)
      have h2 : d.rate * (⌊1 / d.rate⌋₊ : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hfl hrate.le).trans_eq (by field_simp)
      have h3 : ((2 * r + 1 : ℕ) : ℝ) ≤ 6 * (⌊1 / d.rate⌋₊ : ℝ) := by
        exact_mod_cast (by omega : 2 * r + 1 ≤ 6 * ⌊1 / d.rate⌋₊)
      have h4 := mul_le_mul_of_nonneg_left h3 hrate.le
      linarith
    have h5 := hpower.2 y (2 * r + 1) hk (fun e he => by
      have he' : e.1 ∈ ball y r ∨ e.tip ∈ ball y r := by simpa [touchingBonds] using he
      exact SigmaModel.touching_dist (by simpa [touchingBonds] using he')) x
    have h6 : Real.exp (d.rate * siteDist x y) *
        (weightedEnergy d.rate q' x - weightedEnergy d.rate q x) ≤ 0 := h5.trans (by linarith)
    have h7 := nonpos_of_mul_nonpos_right h6 (Real.exp_pos _)
    linarith
  | false =>
    obtain ⟨htest, hrun⟩ := hPm.low_test rfl
    refine Or.inl ⟨fun x hx => ?_, fun x => ?_⟩
    · have h1 := (abs_le.mp (ezero_close h hv S.valid x)).1
      have h2 := hrun x hx
      have e1 : (3.8 : ℝ) = 19 / 5 := by norm_num
      have e2 : (3.5 : ℝ) = 7 / 2 := by norm_num
      rw [e2] at h2
      rw [e1]
      linarith
    · have htest' : OrdinaryReplacementTest d Cw (d.T / 4) q q' (ball y r) := by
        rcases htest with hmax | hvar
        · refine Or.inl fun e he => ?_
          have h1 := max_close h (q := v') (v := q') (fun x => by
            rw [norm_sub_rev]; exact hv' x) S.valid hCw e
          linarith [hmax e he]
        · have h1 := (abs_le.mp (variation_close h hv hv' S.valid y hr)).1
          exact Or.inr (by linarith)
      have h1 := hpower.1 (d.T / 4) (by positivity) htest' x
      linarith

end Main

end SigmaModel.CompactReplacementWeights
