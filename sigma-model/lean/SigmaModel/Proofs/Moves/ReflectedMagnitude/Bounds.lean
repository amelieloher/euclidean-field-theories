module

public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Fields
public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Path
public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Weights

/-! The cubic estimates for one reflected term, P2:L1212–1218, L1224. -/

public section

namespace SigmaModel.CompactReflectedMagnitude

open Compact

noncomputable section

variable {R n : ℕ} [NeZero R] {τ C c : ℝ}

/-- Data retained throughout clamping for one choice of the two translations. -/
structure ClampData (R n : ℕ) [NeZero R] (τ C c : ℝ) where
  m : ℕ
  side : 100 * m ≤ R
  hm : 2 ≤ m
  hτ : 0 < τ
  hτ' : τ < 1
  hC : 0 < C
  hc : 0 < c
  G : Config (Site R R) n → ℝ
  regular : IsRegularEnergy τ C c G
  a : Site R R
  q : Config (Site R R) n
  short : q ∈ chart (τ / 8)
  b₁ : Bool
  b₂ : Bool

namespace ClampData

variable (d : ClampData R n τ C c)

@[expose] def field (j k : ℕ) : Config (Site R R) n :=
  clampedField d.q d.a d.m d.b₁ d.b₂ j k

def firstInterval : Finset (ZMod R) := doubleInterval d.a.1 d.m d.b₁
def secondInterval : Finset (ZMod R) := doubleInterval d.a.2 d.m d.b₂

theorem field_chart (j k : ℕ) : d.field j k ∈ chart (τ / 8) := by
  apply clampedField_chart
  · have := d.side; have := d.hm; omega
  · have := d.side; have := d.hm; omega
  · exact d.short

theorem step_left (j k : ℕ) (x : Site R R) :
    ‖(d.field (j+1) k x : Amb n) - d.field j k x‖ ≤ τ / 8 :=
  clampedField_step_left d.q d.a d.m d.b₁ d.b₂ j k
    (by linarith [d.hτ]) (fun e => (d.short e).le) x

theorem step_right (j k : ℕ) (x : Site R R) :
    ‖(d.field j (k+1) x : Amb n) - d.field j k x‖ ≤ τ / 8 :=
  clampedField_step_right d.q d.a d.m d.b₁ d.b₂ j k
    (by linarith [d.hτ]) (fun e => (d.short e).le) x

theorem outside_left (j k : ℕ) (x : Site R R) (hx : x.1 ∉ d.firstInterval) :
    d.field j k x = d.field 0 k x :=
  clampedField_left_outside d.q d.a d.m d.b₁ d.b₂ j k x hx

theorem outside_right (j k : ℕ) (x : Site R R) (hx : x.2 ∉ d.secondInterval) :
    d.field j k x = d.field j 0 x :=
  clampedField_right_outside d.q d.a d.m d.b₁ d.b₂ j k x hx

theorem first_card : (d.firstInterval.card : ℝ) ≤ (2 * d.m + 1 : ℝ) := by
  exact_mod_cast doubleInterval_card d.a.1 d.m d.b₁

theorem second_card : (d.secondInterval.card : ℝ) ≤ (2 * d.m + 1 : ℝ) := by
  exact_mod_cast doubleInterval_card d.a.2 d.m d.b₂

theorem second_nonempty : d.secondInterval.Nonempty := by
  exact doubleInterval_nonempty d.a.2 d.m d.b₂

/-- Difference of the two increments in the contracting first coordinate. -/
theorem mixed_step (j : ℕ) {M : ℝ} (hM : 0 < M)
    (hmass : ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) ≤ M) :
    |(d.G (d.field (j+1) d.m) - d.G (d.field j d.m)) -
      (d.G (d.field (j+1) 0) - d.G (d.field j 0))| ≤
      4 * C * ((2 * d.m + 1 : ℝ) ^ 2 * Real.exp c * M) := by
  let A := d.firstInterval ×ˢ (Finset.univ : Finset (ZMod R))
  let W (x : Site R R) := stripeWeight c d.secondInterval x.2
  have hfix (x : Site R R) (hx : x ∉ A) :
      d.field (j+1) d.m x = d.field j d.m x ∧
      d.field (j+1) 0 x = d.field j 0 x := by
    have hx' : x.1 ∉ d.firstInterval := by simpa [A] using hx
    exact ⟨(d.outside_left (j+1) d.m x hx').trans (d.outside_left j d.m x hx').symm,
      (d.outside_left (j+1) 0 x hx').trans (d.outside_left j 0 x hx').symm⟩
  have hW (x : Site R R) (_ : x ∈ A) :
      1 ≤ W x ∨ ∃ s : ℕ, Real.exp (-c * s) ≤ W x ∧
        ∀ y, siteDist y x ≤ s → d.field j d.m y = d.field j 0 y ∧
          d.field (j+1) d.m y = d.field (j+1) 0 y := by
    rcases stripeWeight_agreement d.hc d.secondInterval d.second_nonempty x with h | ⟨s, hs, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, fun y hy =>
        ⟨d.outside_right j d.m y (ha y hy), d.outside_right (j+1) d.m y (ha y hy)⟩⟩
  have h := line_increment_difference d.hτ d.hτ' d.hC d.regular
    (d.field j d.m) (d.field (j+1) d.m) (d.field j 0) (d.field (j+1) 0)
    (d.field_chart j d.m) (d.field_chart j 0)
    (d.step_left j d.m) (d.step_left j 0) A W hfix hW
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [d.hC]))
  change ∑ x ∈ A, stripeWeight c d.secondInterval x.2 ≤ _
  refine (stripeWeight_sum hmass d.firstInterval d.secondInterval).trans ?_
  rw [pow_two]
  gcongr
  · exact d.first_card
  · exact d.second_card

private theorem one_step (v w : Config (Site R R) n) (A : Finset (Site R R))
    (hv : v ∈ chart (τ / 8)) (hd : ∀ x, ‖(w x : Amb n) - v x‖ ≤ τ / 8)
    (hfix : ∀ x ∉ A, w x = v x) :
    |d.G w - d.G v| ≤ 4 * C * (A.card : ℝ) := by
  have h := line_increment_difference d.hτ d.hτ' d.hC d.regular
    v w v v hv hv hd (fun x => by simp; linarith [d.hτ]) A (fun _ => 1)
    (fun x hx => ⟨hfix x hx, rfl⟩) (fun _ _ => Or.inl le_rfl)
  simpa using h

theorem left_step (j : ℕ) :
    |d.G (d.field (j+1) 0) - d.G (d.field j 0)| ≤
      4 * C * ((2 * d.m + 1 : ℝ) * R) := by
  let A := d.firstInterval ×ˢ (Finset.univ : Finset (ZMod R))
  have hfix (x : Site R R) (hx : x ∉ A) : d.field (j+1) 0 x = d.field j 0 x := by
    have hx' : x.1 ∉ d.firstInterval := by simpa [A] using hx
    exact (d.outside_left (j+1) 0 x hx').trans (d.outside_left j 0 x hx').symm
  refine (d.one_step _ _ A (d.field_chart j 0) (d.step_left j 0) hfix).trans ?_
  simp only [A, Finset.card_product, Finset.card_univ, ZMod.card, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right d.first_card (Nat.cast_nonneg R)) (by linarith [d.hC])

theorem right_step (k : ℕ) :
    |d.G (d.field 0 (k+1)) - d.G (d.field 0 k)| ≤
      4 * C * ((2 * d.m + 1 : ℝ) * R) := by
  let A := (Finset.univ : Finset (ZMod R)) ×ˢ d.secondInterval
  have hfix (x : Site R R) (hx : x ∉ A) : d.field 0 (k+1) x = d.field 0 k x := by
    have hx' : x.2 ∉ d.secondInterval := by simpa [A] using hx
    exact (d.outside_right 0 (k+1) x hx').trans (d.outside_right 0 k x hx').symm
  refine (d.one_step _ _ A (d.field_chart 0 k) (d.step_right 0 k) hfix).trans ?_
  simp only [A, Finset.card_product, Finset.card_univ, ZMod.card, Nat.cast_mul]
  rw [mul_comm (R : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right d.second_card (Nat.cast_nonneg R)) (by linarith [d.hC])

end ClampData

/-- Telescoping a bounded sequence of increments. -/
private theorem abs_telescope (f : ℕ → ℝ) (B : ℝ) (h : ∀ j, |f (j+1) - f j| ≤ B)
    (k : ℕ) : |f k - f 0| ≤ (k : ℝ) * B := by
  have hd := dist_le_range_sum_of_dist_le (f := f) k (d := fun _ => B)
    (fun {j} _ => by rw [dist_comm, Real.dist_eq]; exact h j)
  rw [dist_comm, Real.dist_eq] at hd
  simpa using hd

namespace ClampData

variable (d : ClampData R n τ C c)

theorem mixed_bound {M : ℝ} (hM : 0 < M)
    (hmass : ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) ≤ M) :
    |d.G (d.field d.m d.m) - d.G (d.field d.m 0) -
      (d.G (d.field 0 d.m) - d.G (d.field 0 0))| ≤
      (d.m : ℝ) * (4 * C * ((2 * d.m + 1 : ℝ)^2 * Real.exp c * M)) := by
  let f j := d.G (d.field j d.m) - d.G (d.field j 0)
  apply abs_telescope f
  intro j
  have h := d.mixed_step j hM hmass
  convert h using 1
  congr 1
  dsimp [f]
  ring

theorem left_bound : |d.G (d.field d.m 0) - d.G (d.field 0 0)| ≤
    (d.m : ℝ) * (4 * C * ((2 * d.m + 1 : ℝ) * R)) :=
  abs_telescope (fun j => d.G (d.field j 0)) _ d.left_step d.m

theorem right_bound : |d.G (d.field 0 d.m) - d.G (d.field 0 0)| ≤
    (d.m : ℝ) * (4 * C * ((2 * d.m + 1 : ℝ) * R)) :=
  abs_telescope (fun j => d.G (d.field 0 j)) _ d.right_step d.m

end ClampData

end

end SigmaModel.CompactReflectedMagnitude

