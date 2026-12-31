module

public import SigmaModel.Proofs.Step.Contraction.Budget
public import SigmaModel.Proofs.Step.Contraction.Weights

/-! Contracting the large-load terms and the away keys (L1871–L1883). -/

public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  {X : StepOn 𝕜 n G G'} {r : ℕ} {δ C : ℝ} {m : ℕ}

/-- The geometric and scalar estimates used for long terms and short support containment. -/
structure LongBudget (X : StepOn 𝕜 n G G') (C : ℝ) (m : ℕ) (s A : ℝ) : Prop where
  hs : 0 ≤ s
  hA : 0 ≤ A
  hside : 1 ≤ X.g.side
  short_region : ∀ x k, ValidKey X.T x k →
    (X.T.load X.M k.1 : ℝ) ≤ (X.g.side : ℝ) ^ (1 / 4 : ℝ) →
    X.regionOf x k.1 ⊆ X.T'.ball X.M' (X.T.blockOf X.g X.T' x)
  long_weight : ∀ x k, ValidKey X.T x k →
    (X.g.side : ℝ) ^ (1 / 4 : ℝ) < X.T.load X.M k.1 →
    Real.exp (s * X.T'.load X.M' (X.regionOf x k.1)) * (C * (1 + X.T.load X.M k.1 : ℝ)^m) ≤
      A / (X.g.side : ℝ)^4 * Real.exp (32 * X.T.load X.M k.1)

variable {s A : ℝ} (I : InputBudget X r δ C m) (L : LongBudget X C m s A)

include L in
theorem long_key_weight {Y : G'} {x : G} (hx : x ∈ X.sites {Y}) {k : Key G}
    (hk : ValidKey X.T x k) (hl : (X.g.side : ℝ) ^ (1 / 4 : ℝ) < X.T.load X.M k.1)
    {P : Finset G'} (hP : X.regionOf x k.1 ⊆ P) :
    X.T'.SmoothLe r X.u' Y (X.T'.bondsIn P) (moveKey X x k)
      (A / (X.g.side : ℝ)^4 * I.mass x k) := by
  have h := I.long_key hx hk hP
  refine ⟨h.1, Tools.jetLe_mono h.2 ?_⟩
  have hw := L.long_weight x k hk hl
  have he : 1 ≤ Real.exp (s * X.T'.load X.M' (X.regionOf x k.1)) :=
    Real.one_le_exp (by positivity [L.hs])
  have hcoeff : C * (1 + X.T.load X.M k.1 : ℝ)^m ≤
      A / (X.g.side : ℝ)^4 * Real.exp (32 * X.T.load X.M k.1) := by
    by_cases hC : 0 ≤ C
    · exact (le_mul_of_one_le_left (by positivity) he).trans hw
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)).trans
        (by positivity [L.hA])
  rw [InputBudget.mass, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (I.nonneg ..)

include L in
theorem away_jet (Y : G') (P : Finset G') (haway : ¬ P ⊆ X.T'.ball X.M' Y) :
    X.T'.JetLe r X.u' Y (X.T'.bondsIn P) (X.smoothSingles Y P (X.T'.bondsIn P))
      ((Real.exp (s * X.T'.load X.M' P))⁻¹ *
        (A / (X.g.side : ℝ)^4 * ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P, I.mass x k)) := by
  have hj (x : G) (hx : x ∈ X.sites {Y}) (k : Key G) (hk : k ∈ regionKeys X x P) :
      X.T'.SmoothLe r X.u' Y (X.T'.bondsIn P) (moveKey X x k)
        ((Real.exp (s * X.T'.load X.M' P))⁻¹ * (A / (X.g.side : ℝ)^4 * I.mass x k)) := by
    obtain ⟨_, _, hv, hr⟩ := (regionKeys_mem X).mp hk
    have hl : (X.g.side : ℝ) ^ (1 / 4 : ℝ) < X.T.load X.M k.1 := by
      by_contra! hn
      apply haway
      rw [← hr, ← I.parent_eq hx]
      exact L.short_region x k hv hn
    have hh := I.long_key hx hv hr.le
    refine ⟨hh.1, Tools.jetLe_mono hh.2 ?_⟩
    have hw := L.long_weight x k hv hl
    rw [hr] at hw
    have hw' : C * (1 + X.T.load X.M k.1 : ℝ)^m ≤
        (Real.exp (s * X.T'.load X.M' P))⁻¹ *
          (A / (X.g.side : ℝ)^4 * Real.exp (32 * X.T.load X.M k.1)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      simpa only [mul_comm _ (Real.exp (s * X.T'.load X.M' P))] using hw
    calc
      _ ≤ _ * I.N x k.1 k.2 := mul_le_mul_of_nonneg_right hw' (I.nonneg ..)
      _ = _ := by rw [InputBudget.mass]; ring
  have h := Tools.smoothLe_sum (X.sites {Y}) (fun x hx =>
    Tools.smoothLe_sum (regionKeys X x P) (hj x hx))
  have he (V : Config G' n) (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :=
    singles_fibre X I.regular Y P (X.T'.bondsIn P) V hV (I.singles Y P _ V hV)
  have hj' := Tools.jetLe_congr_test I.hu' h.2
    (fun V hV => by simpa only [ite_eq_left rfl, ite_true] using (he V hV).symm)
  simpa only [← Finset.mul_sum, mul_assoc] using hj'

include L in
/-- A uniform bound for the outside-ball keys after the exponential weighting. -/
theorem away_mass_sum (Y : G') (S : Finset (Key G')) :
    (∑ p ∈ S, if ¬ p.1 ⊆ X.T'.ball X.M' Y ∧ p.2 = X.T'.bondsIn p.1 then
      A / (X.g.side : ℝ)^4 * ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x p.1, I.mass x k
      else 0) ≤ A / (X.g.side : ℝ)^4 * ((X.sites {Y}).card * δ) := by
  let S' := S.filter fun p => ¬ p.1 ⊆ X.T'.ball X.M' Y ∧ p.2 = X.T'.bondsIn p.1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity [L.hA])
  rw [← Finset.sum_image (s := S') (g := Prod.fst) (f := fun P =>
    ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P, I.mass x k)]
  · rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun x _ => I.sum_fibre_mass x (S'.image Prod.fst)).trans_eq (by simp)
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2.2
    have hq' := (Finset.mem_filter.mp hq).2.2
    exact Prod.ext h (hp'.trans (hq' ▸ congrArg X.T'.bondsIn h))

end SigmaModel.Contraction

