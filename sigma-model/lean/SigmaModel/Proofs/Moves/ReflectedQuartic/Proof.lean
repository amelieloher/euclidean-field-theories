module

public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Proofs.Moves.ReflectedQuartic.Contraction
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-! CompactReflectedQuartic, the quartic reflected energy bound (P2:L1218–1222). -/

public section

namespace SigmaModel.ReflectedQuartic

open Compact CompactQuartic
open scoped BigOperators

noncomputable section

variable {R n : ℕ} [NeZero R]

omit [NeZero R] in
/-- The reflected term with t = 1 telescopes under the clamp in the first axis. -/
private theorem term_eq (W : Config (Site R R) n → ℝ) (q : Config (Site R R) n)
    (a : Site R R) (m : ℕ) (S : Finset (Fin 2)) :
    reflectionTerm W q a m 1 S =
      let b₁ := decide (0 ∈ S)
      let b₂ := decide (1 ∈ S)
      (W (field q a m b₁ b₂ m m) - W (field q a m b₁ b₂ m 0)) -
        (W (field q a m b₁ b₂ 0 m) - W (field q a m b₁ b₂ 0 0)) := by
  dsimp only
  unfold reflectionTerm
  have h₁ : field q a m (decide (0 ∈ S)) (decide (1 ∈ S)) m m =
      fun x => q (reflectedAxis a.1 m (decide (0 ∈ S)) x.1,
        reflectedAxis a.2 m (decide (1 ∈ S)) x.2) := by
    funext x
    rw [field_apply, axisPoint_full, axisPoint_full]
  have h₂ : field q a m (decide (0 ∈ S)) (decide (1 ∈ S)) m 0 =
      fun x => q (reflectedAxis a.1 m (decide (0 ∈ S)) x.1, held a.2 m) := by
    funext x
    rw [field_apply, axisPoint_full, axisPoint_zero]
  have h₃ : field q a m (decide (0 ∈ S)) (decide (1 ∈ S)) 0 m =
      fun x => q (held a.1 m, reflectedAxis a.2 m (decide (1 ∈ S)) x.2) := by
    funext x
    rw [field_apply, axisPoint_zero, axisPoint_full]
  have h₄ : field q a m (decide (0 ∈ S)) (decide (1 ∈ S)) 0 0 =
      fun _ => q (held a.1 m, held a.2 m) := by
    funext x
    rw [field_apply, axisPoint_zero, axisPoint_zero]
  rw [h₁, h₂, h₃, h₄]
  ring

/-- The sum of uniform clamp budgets, with the polynomial cost of the tail absorbed. -/
private theorem term_bound {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w V : ℝ}
    (h : SquareChords q a m w) (hm : 2 ≤ m) (hR : 2 * m + 1 < R)
    (hf : FoldBounds n V) (hV : 0 < V)
    {τ B r A M : ℝ} (hB : 0 < B) (hr : 0 < r) (hA : 0 < A) (hM₀ : 0 < M)
    (hwτ : 3 * w < τ) (hw : w ≤ 1 / 2)
    (W : Config (Site R R) n → ℝ) (hW : IsRegularEnergy τ B r W)
    (hj : ∀ p ∈ chart τ, (∀ e, chord p e ≤ 3 * w) →
      ∀ x v, ‖v‖ ≤ 1 → |jet W p ![x] ![v]| ≤ A * (3 * w) ^ 3)
    (hM : ∀ o : Site R R, ∑ x, Real.exp (-(r / 6) * siteDist o x) ≤ M)
    (S : Finset (Fin 2)) :
    |reflectionTerm W q a m 1 S| ≤
      33750 * A * V * ((m : ℝ) ^ 3 * w ^ 4) +
        (B * V * M * (2 / r)) * Real.exp (-(r / 2) * m) := by
  let b₁ := decide (0 ∈ S)
  let b₂ := decide (1 ∈ S)
  let f (l : ℕ) := W (field q a m b₁ b₂ l m) - W (field q a m b₁ b₂ l 0)
  let T := 625 * (m : ℝ) ^ 2 * (2 * (A * (3 * w) ^ 3 * (V * w))) +
        (B * V * Real.exp (-r * m)) * M
  have hi (l : ℕ) : |f (l + 1) - f l| ≤ T :=
    clamp_increment h hm hR hf hV b₁ b₂ l hB hr hA hwτ hw W hW hj hM
  have hsum : |f m - f 0| ≤ (m : ℝ) * T := by
    rw [← Finset.sum_range_sub f m]
    calc
      _ ≤ ∑ l ∈ Finset.range m, |f (l + 1) - f l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.range m, T := Finset.sum_le_sum fun l _ => hi l
      _ = _ := by simp
  rw [term_eq]
  refine hsum.trans ?_
  have htail := DriftFiniteSide.absorb_side_power hr (Nat.cast_nonneg (α := ℝ) m) 1
  have htail' : (m : ℝ) * Real.exp (-r * m) ≤ (2 / r) * Real.exp (-(r / 2) * m) := by
    simpa [div_eq_mul_inv, mul_comm] using htail
  calc
    _ = 33750 * A * V * ((m : ℝ) ^ 3 * w ^ 4) +
        (B * V * M) * ((m : ℝ) * Real.exp (-r * m)) := by dsimp [T]; ring
    _ ≤ _ := by
      rw [mul_assoc (B * V * M) (2 / r)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htail' (by positivity))

omit [NeZero R] in
private theorem signed_sum_bound (W : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (a : Site R R) (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ S : Finset (Fin 2), |reflectionTerm W q a m 1 S| ≤ T) :
    |reflectedEnergy W q a m 1| ≤ 4 * T := by
  unfold reflectedEnergy
  calc
    _ ≤ ∑ S : Finset (Fin 2), |(- (1 / 2 : ℝ)) ^ S.card * reflectionTerm W q a m 1 S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset (Fin 2), T := by
      apply Finset.sum_le_sum
      intro S _
      rw [abs_mul, abs_pow]
      have hweight : |(- (1 / 2 : ℝ))| ^ S.card ≤ 1 := by
        exact pow_le_one₀ (abs_nonneg _) (by norm_num)
      exact (mul_le_mul_of_nonneg_left (h S) (by positivity)).trans
        (by simpa using mul_le_mul_of_nonneg_right hweight hT)
    _ = _ := by simp

/-- Use the uniform global quartic jet bound and sum the four reflected terms. -/
theorem reflected_bound {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w V : ℝ}
    (h : SquareChords q a m w) (hm : 2 ≤ m) (hR : 2 * m + 1 < R)
    (hf : FoldBounds n V) (hV : 0 < V)
    {τ B r A M : ℝ} (hB : 0 < B) (hr : 0 < r) (hA : 0 < A) (hM₀ : 0 < M)
    (hwτ : 3 * w < τ) (hw : w ≤ 1 / 2)
    (W : Config (Site R R) n → ℝ) (hW : IsRegularEnergy τ B r W)
    (hj : ∀ p ∈ chart τ, (∀ e, chord p e ≤ 3 * w) →
      ∀ x v, ‖v‖ ≤ 1 → |jet W p ![x] ![v]| ≤ A * (3 * w) ^ 3)
    (hM : ∀ o : Site R R, ∑ x, Real.exp (-(r / 6) * siteDist o x) ≤ M) :
    |reflectedEnergy W q a m 1| ≤
      4 * (33750 * A * V + B * V * M * (2 / r)) *
        ((m : ℝ) ^ 3 * w ^ 4 + Real.exp (-(r / 2) * m)) := by
  have hs := signed_sum_bound W q a m (by positivity : 0 ≤
    33750 * A * V * ((m : ℝ) ^ 3 * w ^ 4) +
        (B * V * M * (2 / r)) * Real.exp (-(r / 2) * m))
    (term_bound h hm hR hf hV hB hr hA hM₀ hwτ hw W hW hj hM)
  refine hs.trans ?_
  have h₁ : 0 ≤ B * V * M * (2 / r) * ((m : ℝ) ^ 3 * w ^ 4) := by positivity
  have h₂ : 0 ≤ 33750 * A * V * Real.exp (-(r / 2) * m) := by positivity
  nlinarith

end

end SigmaModel.ReflectedQuartic

namespace SigmaModel

open Compact CompactQuartic ReflectedQuartic

theorem CompactReflectedQuartic.proof : CompactReflectedQuartic.Stmt := by
  intro n hn C c Cstar csp hC hc hCs hcsp
  obtain ⟨A, η, τ₀, hA, hη, hτ₀, hτ₀1, hj⟩ :=
    CompactQuarticJets.proof n hn C c Cstar csp hC hc hCs hcsp
  obtain ⟨B, r, hB, hr, hreg⟩ := remainder_regular n hC hc hCs hcsp
  obtain ⟨V, hV, hf⟩ := foldBounds_exists hn
  obtain ⟨M, hM₀, hM⟩ := exp_mass (show 0 < r / 6 by positivity)
  refine ⟨4 * (33750 * A * V + B * V * M * (2 / r)), r / 2, τ₀,
    by positivity, by positivity, hτ₀, hτ₀1, ?_⟩
  intro R m _ hm hRm τ hτ hτle U K hU hK hKb a q u hq hu hch
  have hR : 3 ≤ R := by omega
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  let w := min u (τ / 8)
  have hw₀ : 0 ≤ w := le_min hu (by positivity)
  have hwu : w ≤ u := min_le_left _ _
  have hwτ : 3 * w < τ := by
    have hh : w ≤ τ / 8 := min_le_right _ _
    linarith
  have hw : w ≤ 1 / 2 := by
    have hh : w ≤ τ / 8 := min_le_right _ _
    linarith
  have hs : SquareChords q a m w :=
    ⟨hw₀, fun e he he' => le_min (hch e he he') (hq e).le⟩
  have hj' (p : Config (Site R R) n) (hp : p ∈ chart τ) (hch' : ∀ e, chord p e ≤ 3 * w)
      (x : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
      |jet (remainder K U) p ![x] ![v]| ≤ A * (3 * w) ^ 3 := by
    have h := (hj R hR τ hτ hτle U K hU hK hKb).1 p hp (3 * w) (by positivity)
      hwτ.le hch' 1 (by decide) (by decide) ![x] ![v]
      (fun j => by fin_cases j; simpa using hv)
    refine h.trans ?_
    change A * (3 * w) ^ 3 * Real.exp (-η * diameter ![x]) ≤ _
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (Nat.cast_nonneg _)))
  have h := reflected_bound hs hm (by omega) hf hV hB hr hA hM₀ hwτ hw
    (remainder K U) (hreg R τ U K hU hKb) hj' (hM R)
  refine h.trans ?_
  gcongr

end SigmaModel
