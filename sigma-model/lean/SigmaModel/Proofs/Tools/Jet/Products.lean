module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets

/-!
Finite products of pointwise jets have bounds polynomial in the number of factors
at fixed derivative order (L2754–L2760, L3883–L3900).
Use `LiftFlatScore.JetAt.mul` for a two-factor uniform bound and
`LocDerivative.JetBound.prod` for global smoothness with relative scalar jets.
-/

public section

namespace SigmaModel.Tools

open Set Filter LiftFlatScore LocDerivative

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedCommRing R] [NormedAlgebra ℝ R]

/-- Pointwise Leibniz estimate on two functions smooth at the evaluation point. -/
theorem norm_iteratedFDeriv_mul_le_at {f g : E → R} {x : E} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖ := by
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW, hgW⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  have hun : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have h := norm_iteratedFDerivWithin_mul_le
    (hfV.mono fun y hy => (hUV hy).1) (hgW.mono fun y hy => (hUV hy).2) hun hx
    (n := j) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

/-- Multiplication adds the geometric derivative rates and multiplies the amplitude bounds. -/
theorem jetBound_mul_at {r : ℕ} {f g : E → R} {x : E} {a c B D : ℝ}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x)
    (ha : JetBound r f x a B) (hc : JetBound r g x c D)
    (hB : 0 ≤ B) (_hD : 0 ≤ D) :
    JetBound r (fun y => f y * g y) x (a * c) (B + D) := by
  have ha₀ : 0 ≤ a := by simpa using (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hc₀ : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 0 (Nat.zero_le _))
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  apply (norm_iteratedFDeriv_mul_le_at (hf.of_le hj') (hg.of_le hj')).trans
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ ≤ (j.choose i : ℝ) * (a * B ^ i) * (c * D ^ (j - i)) := by
      gcongr
      · exact ha i (hi'.trans hj)
      · exact hc (j - i) (by omega)
    _ = _ := by ring

/-- Finite products with possibly different amplitude and geometric rate bounds. -/
theorem jetBound_finset_prod_at [NormOneClass R] {ι : Type*} {r : ℕ}
    (s : Finset ι) {f : ι → E → R} {x : E} {a B : ι → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ r (f i) x)
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (h : ∀ i ∈ s, JetBound r (f i) x (a i) (B i)) :
    ContDiffAt ℝ r (fun y => ∏ i ∈ s, f i y) x ∧
      JetBound r (fun y => ∏ i ∈ s, f i y) x (∏ i ∈ s, a i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨contDiffAt_const, fun j _ => ?_⟩
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_succ_const]
  | insert i s hi ih =>
    obtain ⟨hs, hj⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hB k (Finset.mem_insert_of_mem hk))
      (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self _ _)
    exact ⟨hfi.mul hs, jetBound_mul_at hfi hs (h i (Finset.mem_insert_self _ _)) hj
      (hB i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun k hk => hB k (Finset.mem_insert_of_mem hk))⟩

/-- The product jet costs the product of bounds times the cardinality to the fixed order. -/
theorem jetAt_finset_prod [NormOneClass R] {ι : Type*} {r : ℕ}
    (s : Finset ι) {f : ι → E → R} {x : E} {A : ι → ℝ}
    (h : ∀ i ∈ s, JetAt r (f i) x (A i)) :
    JetAt r (fun y => ∏ i ∈ s, f i y) x
      ((max 1 (s.card : ℝ)) ^ r * ∏ i ∈ s, A i) := by
  have hjets (i : ι) (hi : i ∈ s) : JetBound r (f i) x (A i) 1 := by
    intro j hj
    simpa using (h i hi).norm_le j hj
  obtain ⟨hs, hp⟩ := jetBound_finset_prod_at s (fun i hi => (h i hi).smooth)
    (B := fun _ => 1) (fun _ _ => zero_le_one) hjets
  have hp' : JetBound r (fun y => ∏ i ∈ s, f i y) x (∏ i ∈ s, A i) s.card := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hp
  refine ⟨hs, fun j hj => (hp' j hj).trans ?_⟩
  rw [mul_comm ((max 1 (s.card : ℝ)) ^ r)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (le_max_right 1 (s.card : ℝ)) j).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hj))
    (Finset.prod_nonneg fun i hi => (h i hi).nonneg)

end SigmaModel.Tools
