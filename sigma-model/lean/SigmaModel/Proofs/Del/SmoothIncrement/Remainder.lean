module

public import SigmaModel.Proofs.Del.SmoothIncrement.Chords
public import SigmaModel.Proofs.Del.SmoothIncrement.Energy
public import SigmaModel.Proofs.Moves.ReflectedQuartic.Proof
public import SigmaModel.Proofs.Moves.ReflectedIsolate.Proof
public import SigmaModel.Proofs.Moves.RemainderAgreement.Proof
import SigmaModel.Proofs.Compact.Increment.Geometry

/-!
# The compact remainder in DelSmoothIncrement
P2:L1186–1222 and P2:L4476–4479. Signed reflection isolates the increment on the
original chord chart. The clamped comparison fields have globally short chords,
using the sample bound in the buffered square.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del CompactQuartic CompactRemainder Bg.PathGeometry
open SigmaModel.Pred

noncomputable section

variable {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}

omit [NeZero R] in
private theorem Window.inv_le_ceil (H : Window r h R) :
    1 ≤ h * (Nat.ceil (r / h) : ℝ) := by
  have ht := mul_le_mul_of_nonneg_left (Nat.le_ceil (r / h)) H.spacing.le
  rw [show h * (r / h) = r by field_simp [H.spacing.ne']] at ht
  exact H.radius.trans ht

private theorem decay_power {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (k : ℕ) :
    x ^ k * Real.exp (-a * x) ≤ (k.factorial : ℝ) / a ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * x) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-a * x))
  calc
    _ = a ^ k * x ^ k * Real.exp (-a * x) := by ring
    _ ≤ _ := h'
    _ = _ := by rw [mul_comm (Real.exp (a * x)), mul_assoc, ← Real.exp_add,
      show a * x + -a * x = 0 by ring, Real.exp_zero, mul_one]

private theorem reflected_square_chords (H : Window r h R) {q : Spins R 3} {v : JoinContField}
    (Q : Sample r h B o v q) (hB : 0 ≤ B) :
    let l := Nat.ceil (r / h)
    let j := 2 * l + 3
    let a := o - ((j : ZMod R), (j : ZMod R))
    ReflectedQuartic.SquareChords q a (2 * j) (B * h) := by
  dsimp only
  let l := Nat.ceil (r / h)
  let j := 2 * l + 3
  have hj : h * (j : ℝ) ≤ 2 * r + 5 := by
    dsimp [j, l]
    push_cast
    linarith [H.ceil_bound, H.spacing_le]
  refine ⟨mul_nonneg hB H.spacing.le, ?_⟩
  intro e hx hy
  change e.1 ∈ ball o j at hx
  change e.tip ∈ ball o j at hy
  have hh {x : Site R R} (hx : x ∈ ball o j) : h * siteDist x o ≤ 10 * (r + 5) := by
    have hd : (siteDist x o : ℝ) ≤ 2 * (j : ℝ) := by
      rw [dist_comm]
      exact_mod_cast ball_dist_le o x j hx
    linarith [mul_le_mul_of_nonneg_left hd H.spacing.le, H.radius]
  exact Q.bond_bound H hB (hh hx) (hh hy)

omit [NeZero R] in
private theorem reflected_square_size (H : Window r h R) :
    100 * (2 * (2 * Nat.ceil (r / h) + 3)) ≤ R := by
  have h : (100 : ℝ) * (2 * (2 * (Nat.ceil (r / h) : ℝ) + 3)) ≤ R := by
    by_contra! hn
    nlinarith [H.side_mul, H.ceil_bound, H.spacing_le,
      mul_lt_mul_of_pos_left hn H.spacing, H.radius]
  exact_mod_cast h

/-- Uniform smallness of the remainder increment between two buffered samples.
The unchanged exterior can have chords throughout the original chart. -/
theorem remainder_increment_small {τ c J a agr : ℝ} {M : ℕ → ℝ} {M' : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hc : 0 < c) (hJ : 0 < J) (ha : 0 < a) (hagr : 0 < agr)
    (hM : 0 < max (M 4) M') :
    ∃ D : ℝ, 0 < D ∧ ∀ {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}
      {s₀ : ℕ} {b p : ℝ} {U : Spins R 3 → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
      {q q' : Spins R 3} {v w : JoinContField},
      StepRegular τ c b M M' p U K →
      (∀ x y, |K x y| ≤ J * Real.exp (-2 * a * siteDist x y)) →
      IncrementMatch true τ 1 agr s₀ U U →
      Window r h R → 0 ≤ B → 3 * (B * h) < τ → B * h ≤ 1 / 2 →
      2 * s₀ + 4 ≤ Nat.ceil (r / h) →
      q ∈ chart τ → q' ∈ chart τ → agreesOff (ball o (Nat.ceil (r / h))) q q' →
      Sample r h B o v q → Sample r h B o w q' →
      |remainder K U q' - remainder K U q| ≤ D * ((4 * r + 10) ^ 3 * B ^ 4 + 1) * h := by
  obtain ⟨C, c', hC, hc', hregular⟩ := regular_energy_of_step 3 hM hc hJ ha
  let G := max C 1
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨C₁, a₁, hC₁, ha₁, hmatch⟩ :=
    CompactRemainderAgreement.proof 3 le_rfl G c' J a agr hG hc' hJ ha hagr
  obtain ⟨C₂, hC₂, hiso⟩ := CompactReflectedIsolate.proof 3 le_rfl C₁ a₁ hC₁ ha₁
  obtain ⟨A, hA, hquartic⟩ := quartic_global 3 le_rfl hM hc
  obtain ⟨V, hV, hfold⟩ := ReflectedQuartic.foldBounds_exists (n := 3) le_rfl
  obtain ⟨N, hN, hmass⟩ := exp_mass (show 0 < c / 6 by positivity)
  let C₃ := 4 * (33750 * A * V + max (M 4) M' * V * N * (2 / c))
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  refine ⟨2 * C₃ * (1 + 2 / c) + 54 * C₂ / a₁ ^ 3, by positivity, ?_⟩
  intro R _ r h B o s₀ b p U K q q' v w hstep hK hm H hB hwτ hw hs hq hq' he Q Q'
  have hh : 0 < h := H.spacing
  let l := Nat.ceil (r / h)
  let j := 2 * l + 3
  let m := 2 * j
  let x := o - ((j : ZMod R), (j : ZMod R))
  let W := remainder K U
  have hside : 100 * m ≤ R := reflected_square_size H
  have hm2 : 2 ≤ m := by dsimp [m, j]; omega
  have hregU := hregular R τ b p M U K rfl hstep hK
  have hregU' : IsRegularEnergy τ G c' U :=
    ⟨hregU.1, hregU.2.1,
      fun q hq k hk hk' I v hv => (hregU.2.2.1 q hq k hk hk' I v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)),
      fun q hq q' hq' k hk hk' I v hv j s hx =>
        (hregU.2.2.2 q hq q' hq' k hk hk' I v hv j s hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  have hm' : IncrementMatch true τ G agr s₀ U U := by
    intro P P' s hs e hh Q₀ Q₁ V₀ V₁ hQ₀ hQ₁ hV₀ hV₁ hQ hV h₀ h₁
    exact (hm P P' s hs e hh Q₀ Q₁ V₀ V₁ hQ₀ hQ₁ hV₀ hV₁ hQ hV h₀ h₁).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_nonneg _))
  have hregW := regular_remainder_of_step hstep
  have hflat := remainder_aligned_flat hregU hstep.2.2.1 hτ
  have hmatch' := hmatch R s₀ (by omega) τ hτ hτ1 U K hregU' hstep.2.2.1 hK hm'
  have hcore : ball o l ⊆ squareCore x m (l + 3) := by
    rw [show squareCore x m (l + 3) = ball o l by
      simpa [x, m, j, two_mul, add_assoc, Nat.cast_add] using centered_squareCore o l (l + 3)]
  have hi := hiso R m l (2 * s₀ + 4) hm2 hside hs τ hτ W hmatch' x (ball o l)
    q q' hcore hq hq' he 1 (by norm_num) le_rfl
  have hj (q : Spins R 3) (hq : q ∈ chart τ) (hch : ∀ e, chord q e ≤ 3 * (B * h))
      (x : Site R R) (v : Amb 3) (hv : ‖v‖ ≤ 1) :
      |jet W q ![x] ![v]| ≤ A * (3 * (B * h)) ^ 3 := by
    have hu : 0 ≤ 3 * (B * h) := by positivity
    have h := hquartic R τ W hregW hflat q hq _ hu (by linarith) hch 1 le_rfl
      (by decide) ![x] ![v] (fun j => by fin_cases j; exact hv)
    have he : Real.exp (-(c / 8) * diameter (![x] : Fin 1 → Site R R)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    exact h.trans (mul_le_of_le_one_right (by positivity) he)
  have hbound (q : Spins R 3) (v : JoinContField) (Q : Sample r h B o v q) :
      |reflectedEnergy W q x m 1| ≤
        C₃ * ((m : ℝ) ^ 3 * (B * h) ^ 4 + Real.exp (-(c / 2) * m)) :=
    ReflectedQuartic.reflected_bound (reflected_square_chords H Q hB) hm2
      (by omega) hfold hV hM hc hA hN hwτ hw W hregW hj (hmass R)
  have hqE := abs_le.mp (hbound q v Q)
  have hq'E := abs_le.mp (hbound q' w Q')
  have hl : 1 ≤ h * (l : ℝ) := H.inv_le_ceil
  have hl0 : 0 < (l : ℝ) := by
    have hp : 0 ≤ (l : ℝ) := by positivity
    by_contra! he
    have : (l : ℝ) = 0 := le_antisymm he hp
    change 1 ≤ h * (l : ℝ) at hl
    rw [this, mul_zero] at hl
    norm_num at hl
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hl1 : 1 ≤ l := by exact_mod_cast hl0
  have hml : (l : ℝ) ≤ m := by
    dsimp [m, j]
    push_cast
    linarith
  have hmh : h * (m : ℝ) ≤ 4 * r + 10 := by
    dsimp [m, j]
    push_cast
    have hc' : h * (l : ℝ) ≤ r + h := H.ceil_bound
    linarith [H.spacing_le]
  have hfirst : (m : ℝ) ^ 3 * (B * h) ^ 4 ≤ (4 * r + 10) ^ 3 * B ^ 4 * h := by
    calc
      _ = (h * (m : ℝ)) ^ 3 * (B ^ 4 * h) := by ring
      _ ≤ (4 * r + 10) ^ 3 * (B ^ 4 * h) := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (-(c / 2) * (m : ℝ)) ≤ (2 / c) * h := by
    have ht := decay_power (half_pos hc) hm0 1
    norm_num at ht
    apply le_of_mul_le_mul_left _ hm0
    have hhm : 1 ≤ h * (m : ℝ) := hl.trans (mul_le_mul_of_nonneg_left hml H.spacing.le)
    calc
      _ ≤ 2 / c := by simpa [mul_comm, neg_div, neg_mul] using ht
      _ ≤ (2 / c) * (h * (m : ℝ)) := le_mul_of_one_le_right (by positivity) hhm
      _ = _ := by ring
  have hcard : ((ball o l).card : ℝ) ≤ 9 * (l : ℝ) ^ 2 := by
    have hc : ((ball o l).card : ℝ) ≤ (2 * (l : ℝ) + 1) ^ 2 := by
      exact_mod_cast ball_card_le_square o l
    calc
      _ ≤ (2 * (l : ℝ) + 1) ^ 2 := hc
      _ ≤ (3 * (l : ℝ)) ^ 2 := by
        have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        gcongr
        linarith
      _ = _ := by ring
  have htail : ((ball o l).card : ℝ) * Real.exp (-a₁ * l) ≤ (54 / a₁ ^ 3) * h := by
    have ht := decay_power ha₁ hl0 3
    norm_num [Nat.factorial] at ht
    apply le_of_mul_le_mul_left _ hl0
    calc
      _ = ((ball o l).card : ℝ) * (l * Real.exp (-a₁ * l)) := by ring
      _ ≤ (9 * (l : ℝ) ^ 2) * (l * Real.exp (-a₁ * l)) := by gcongr
      _ = 9 * ((l : ℝ) ^ 3 * Real.exp (-a₁ * l)) := by ring
      _ ≤ 9 * (6 / a₁ ^ 3) := mul_le_mul_of_nonneg_left (by simpa [neg_mul] using ht) (by norm_num)
      _ = 54 / a₁ ^ 3 := by ring
      _ ≤ (54 / a₁ ^ 3) * (h * (l : ℝ)) := le_mul_of_one_le_right (by positivity) hl
      _ = _ := by ring
  have hri := abs_le.mp hi
  have hF := mul_le_mul_of_nonneg_left (add_le_add hfirst hexp) hC₃.le
  have hI := mul_le_mul_of_nonneg_left htail hC₂.le
  have hsum : |W q' - W q| ≤
      2 * C₃ * ((4 * r + 10) ^ 3 * B ^ 4 * h + 2 / c * h) +
        C₂ * (54 / a₁ ^ 3 * h) := by
    rw [abs_le]
    constructor <;> linarith [hri.1, hri.2, hqE.1, hqE.2, hq'E.1, hq'E.2]
  refine hsum.trans ?_
  have hpos : 0 ≤ ((4 * r + 10) ^ 3 * B ^ 4) := by
    have := H.radius
    positivity
  let d := (4 * r + 10) ^ 3 * B ^ 4
  let E := 2 * C₃ * (2 / c) + 54 * C₂ / a₁ ^ 3
  have hd : 0 ≤ d := hpos
  have hE : 0 ≤ E := by dsimp [E]; positivity
  change 2 * C₃ * (d * h + 2 / c * h) + C₂ * (54 / a₁ ^ 3 * h) ≤
    (2 * C₃ * (1 + 2 / c) + 54 * C₂ / a₁ ^ 3) * (d + 1) * h
  have heq : (2 * C₃ * (1 + 2 / c) + 54 * C₂ / a₁ ^ 3) * (d + 1) * h =
      (2 * C₃ * (d * h + 2 / c * h) + C₂ * (54 / a₁ ^ 3 * h)) +
        2 * C₃ * h + E * d * h := by dsimp [E]; ring
  rw [heq]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * C₃ * h)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ E * d * h))

end
end SigmaModel.DelSmoothIncrement
