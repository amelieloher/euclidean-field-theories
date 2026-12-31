module

public import Phi44Eps.Proofs.S6.Folding.Cone
public import Phi44Eps.Proofs.S6.Folding.FreeSet
public import Phi44Eps.Proofs.S5.Signs.SignSum
public import Phi44Eps.Defs.S6.Signs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.LinearCombination

/-!
# The expansion of the folded weight (paper, Step 1 of Lemma 6.7, lines 1480–1500)

The exponent of (e.bubble.law) is a constant, plus the bonds of the two layers with the couplings `½ J^-` for each ordered pair, plus the products `½ J(u,v)ψ(u)ψ(v)` with
`u ∈ P`, `v ∉ P`, plus the bonds within `𝒱₀` (`signWeight_eq`). For `v ∈ 𝒱₀` one has `ψ(v) = 2σ(v)`. Each factor is expanded as `e^y = 1 + (e^y - 1)`, so the
weight is a finite sum over the sets `ω` of the edges for which the second term is taken. If this term is not zero, then a bond joins two sites that both have equal layers or
both have different layers, and at a tie the two layers are equal (`isolated_unequal`).
-/

@[expose] public noncomputable section

open Finset

namespace Phi44Eps.Proofs.Fold

open Signs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ψ(x) = σ(x) + σ(x̄)`. -/
def layerSum (τ : V → V) (x : V) (s : V → ℤˣ) : ℝ := sg x s + sg (τ x) s

/-- The part of the exponent that belongs to the ordered pair `p`. -/
def edgeEnergy (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) (p : V × V) (s : V → ℤˣ) : ℝ :=
  if p.1 ∈ P ∧ p.2 ∈ P then
    if p.1 = p.2 then 0 else foldedMatrix J τ p.1 p.2 / 2 * (sg p.1 s * sg p.2 s + sg (τ p.1) s * sg (τ p.2) s)
  else if p.1 ∈ P then J p.1 p.2 / 2 * (layerSum τ p.1 s * layerSum τ p.2 s) else 0

/-- The term of the set `ω` of edges in the expansion. -/
def edgeWeight (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) (ω : Finset (V × V)) (s : V → ℤˣ) : ℝ :=
  ∏ p ∈ ω, (Real.exp (edgeEnergy J τ P p s) - 1)

/-- The sites in the plane, `𝒱₀`. -/
def planeSites (τ : V → V) (P : Finset V) : Finset V := {v | v ∉ P ∧ τ v ∉ P}

/-- The part of the exponent that comes from the diagonal. -/
def diagConst (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) : ℝ := ∑ u ∈ P, foldedMatrix J τ u u + ∑ v ∈ planeSites τ P, J v v / 2

/-- The factor of the plane. -/
def planeWeight (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) (s : V → ℤˣ) : ℝ :=
  Real.exp (diagConst J τ P) * Real.exp (∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, if v = w then 0 else J v w / 2 * (sg v s * sg w s))

variable {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

theorem mem_planeSites {v : V} : v ∈ planeSites τ P ↔ v ∉ P ∧ τ v ∉ P := by simp [planeSites]

omit [Fintype V] [DecidableEq V] in
theorem sg_sq (x : V) (s : V → ℤˣ) : sg x s * sg x s = 1 := sign_mul_self (s x)

/-! ### Sums over the three parts of `V` -/

theorem sum_compl (h : IsFolding J τ P) (f : V → ℝ) : ∑ v ∈ Pᶜ, f v = ∑ u ∈ P, f (τ u) + ∑ v ∈ planeSites τ P, f v := by
  rw [← sum_filter_add_sum_filter_not Pᶜ (fun v => τ v ∈ P)]
  congr 1
  · refine sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
    · intro v hv
      exact (mem_filter.1 hv).2
    · intro u hu
      exact mem_filter.2 ⟨mem_compl.2 (h.not_mem_of_mem u hu), by rwa [h.involutive u]⟩
    · exact fun v _ => h.involutive v
    · exact fun v _ => h.involutive v
    · exact fun v _ => by rw [h.involutive v]
  · refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp [planeSites]

theorem sum_split (h : IsFolding J τ P) (f : V → ℝ) :
    ∑ v, f v = ∑ u ∈ P, f u + (∑ u ∈ P, f (τ u) + ∑ v ∈ planeSites τ P, f v) := by
  rw [← sum_compl h, sum_add_sum_compl]

/-! ### The exponent -/

omit [Fintype V] in
private theorem pair_identity (h : IsFolding J τ P) (s : V → ℤˣ) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    (J u v * sg u s * sg v s + J u (τ v) * sg u s * sg (τ v) s + (J (τ u) v * sg (τ u) s * sg v s + J (τ u) (τ v) * sg (τ u) s * sg (τ v) s)) / 2 =
      edgeEnergy J τ P (u, v) s + edgeEnergy J τ P (u, τ v) s + if u = v then foldedMatrix J τ u u else 0 := by
  have h₁ : J (τ u) v = J u (τ v) := by rw [← h.map_eq u (τ v), h.involutive v]
  have hv' := h.not_mem_of_mem v hv
  simp only [edgeEnergy, hu, hv, hv', and_self, and_false, ite_true, ite_false, layerSum, h.involutive v, h.map_eq, h₁]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, foldedMatrix]
    linear_combination (J u u - J u (τ u)) / 2 * (sg_sq u s + sg_sq (τ u) s)
  · simp only [huv, ite_false, foldedMatrix]
    ring

private theorem plane_identity (hJ : J.IsSymm) (h : IsFolding J τ P) (s : V → ℤˣ) {u w : V} (hu : u ∈ P) (hw : w ∈ planeSites τ P) :
    (J u w * sg u s * sg w s + J (τ u) w * sg (τ u) s * sg w s + (J w u * sg w s * sg u s + J w (τ u) * sg w s * sg (τ u) s)) / 2 =
      edgeEnergy J τ P (u, w) s := by
  obtain ⟨hw₁, hw₂⟩ := mem_planeSites.1 hw
  have hf : τ w = w := h.fixed w hw₁ hw₂
  have h₁ : J (τ u) w = J u w := by rw [← h.map_eq u w, hf]
  simp only [edgeEnergy, hu, hw₁, and_false, ite_true, ite_false, layerSum, hf, hJ.apply u w, hJ.apply (τ u) w, h₁]
  ring

private theorem exponent_eq (hJ : J.IsSymm) (h : IsFolding J τ P) (s : V → ℤˣ) :
    ferroExponent J 0 (signField 1 s) = diagConst J τ P +
      (∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, if v = w then 0 else J v w / 2 * (sg v s * sg w s)) + ∑ p, edgeEnergy J τ P p s := by
  let q (x y : V) : ℝ := J x y * sg x s * sg y s
  have hq : ferroExponent J 0 (signField 1 s) = (∑ x, ∑ y, q x y) / 2 := by
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, signField_one_apply]
    rfl
  have hPP : ∑ u ∈ P, ∑ v ∈ P, (q u v + q u (τ v) + (q (τ u) v + q (τ u) (τ v))) / 2 =
      ∑ u ∈ P, ∑ v ∈ P, edgeEnergy J τ P (u, v) s + ∑ u ∈ P, ∑ v ∈ P, edgeEnergy J τ P (u, τ v) s + ∑ u ∈ P, foldedMatrix J τ u u := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_congr rfl fun v hv => pair_identity h s hu hv, sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hu]
  have hP0 : ∑ u ∈ P, ∑ w ∈ planeSites τ P, (q u w + q (τ u) w + (q w u + q w (τ u))) / 2 =
      ∑ u ∈ P, ∑ w ∈ planeSites τ P, edgeEnergy J τ P (u, w) s :=
    sum_congr rfl fun u hu => sum_congr rfl fun w hw => plane_identity hJ h s hu hw
  have h00 : ∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, q v w / 2 =
      ∑ v ∈ planeSites τ P, J v v / 2 +
        ∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, if v = w then 0 else J v w / 2 * (sg v s * sg w s) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_ite_eq_of_mem (planeSites τ P) v (fun w => J v w / 2) hv, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hvw
    · subst hvw
      linear_combination J v v / 2 * sg_sq v s
    · simp only [q]
      ring
  have hE : ∑ p, edgeEnergy J τ P p s = ∑ u ∈ P, ∑ v ∈ P, edgeEnergy J τ P (u, v) s +
      (∑ u ∈ P, ∑ v ∈ P, edgeEnergy J τ P (u, τ v) s + ∑ u ∈ P, ∑ w ∈ planeSites τ P, edgeEnergy J τ P (u, w) s) := by
    rw [Fintype.sum_prod_type, ← sum_add_distrib, ← sum_add_distrib, ← sum_subset (subset_univ P)]
    · exact sum_congr rfl fun u _ => sum_split h _
    · intro u _ hu
      exact sum_eq_zero fun v _ => by simp [edgeEnergy, hu]
  have hall : ∑ x, ∑ y, q x y = ∑ u ∈ P, ∑ v ∈ P, (q u v + q u (τ v) + (q (τ u) v + q (τ u) (τ v))) +
      ∑ u ∈ P, ∑ w ∈ planeSites τ P, (q u w + q (τ u) w + (q w u + q w (τ u))) + ∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, q v w := by
    rw [sum_split h]
    simp only [sum_split h (q _), sum_add_distrib]
    rw [sum_comm (s := planeSites τ P) (t := P), sum_comm (s := planeSites τ P) (t := P)]
    ring
  simp only [← sum_div] at hPP hP0 h00
  rw [hq, hall, hE, diagConst]
  simp only [← sum_div]
  linear_combination hPP + hP0 + h00

/-- **The expansion of the weight** (line 1484). -/
theorem signWeight_eq (hJ : J.IsSymm) (h : IsFolding J τ P) (s : V → ℤˣ) :
    signWeight 1 J 0 s = ∑ ω : Finset (V × V), planeWeight J τ P s * edgeWeight J τ P ω s := by
  rw [signWeight, exponent_eq hJ h, Real.exp_add, Real.exp_add, ← planeWeight, ← mul_sum, Real.exp_sum]
  congr 1
  simp only [edgeWeight]
  rw [← powerset_univ, ← prod_one_add]
  exact prod_congr rfl fun p _ => (add_sub_cancel _ _).symm

/-! ### Nonnegative coefficients -/

omit [Fintype V] [DecidableEq V] in
theorem layerSum_mem (x : V) : layerSum τ x ∈ signCone V := add_mem (sg_mem x) (sg_mem (τ x))

omit [Fintype V] in
theorem edgeEnergy_mem (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (p : V × V) : edgeEnergy J τ P p ∈ signCone V := by
  have h0 : (fun _ => 0 : (V → ℤˣ) → ℝ) ∈ signCone V := const_mem le_rfl
  by_cases hb : p.1 ∈ P ∧ p.2 ∈ P
  · by_cases hp : p.1 = p.2
    · convert h0 using 2
      rw [edgeEnergy, ite_eq_left hb, ite_eq_left hp]
    · have hc := h.nonneg _ hb.1 _ hb.2 hp
      convert mul_mem (const_mem (V := V) (div_nonneg hc zero_le_two))
        (add_mem (mul_mem (sg_mem p.1) (sg_mem p.2)) (mul_mem (sg_mem (τ p.1)) (sg_mem (τ p.2)))) using 1
      funext s
      simp [edgeEnergy, hb, hp]
  · by_cases hp : p.1 ∈ P
    · have hc := hJ.2 p.1 p.2 fun he => hb ⟨hp, he ▸ hp⟩
      convert mul_mem (const_mem (V := V) (div_nonneg hc zero_le_two)) (mul_mem (layerSum_mem (τ := τ) p.1) (layerSum_mem (τ := τ) p.2)) using 1
      funext s
      have h2 : p.2 ∉ P := fun h2 => hb ⟨hp, h2⟩
      simp [edgeEnergy, hp, h2]
    · convert h0 using 2
      simp [edgeEnergy, hp]

omit [Fintype V] in
theorem edgeWeight_mem (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (ω : Finset (V × V)) : edgeWeight J τ P ω ∈ signCone V := by
  have : edgeWeight J τ P ω = ∏ p ∈ ω, fun s => Real.exp (edgeEnergy J τ P p s) - 1 := by
    funext s
    rw [edgeWeight, Finset.prod_apply]
  rw [this]
  exact prod_mem fun p _ => exp_sub_one_mem (edgeEnergy_mem hJ h p)

theorem planeWeight_mem (hJ : IsFerromagnetic J) : planeWeight J τ P ∈ signCone V := by
  refine mul_mem (const_mem (Real.exp_pos _).le) (exp_mem ?_)
  have : (fun s => ∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, if v = w then 0 else J v w / 2 * (sg v s * sg w s)) =
      ∑ v ∈ planeSites τ P, ∑ w ∈ planeSites τ P, if v = w then (fun _ => 0) else (fun _ => J v w / 2) * (sg v * sg w) := by
    funext s
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> rfl
  rw [this]
  refine sum_mem fun v _ => sum_mem fun w _ => ?_
  split_ifs with hvw
  · exact const_mem le_rfl
  · exact mul_mem (const_mem (div_nonneg (hJ.2 v w hvw) zero_le_two)) (mul_mem (sg_mem v) (sg_mem w))

/-! ### Where the terms do not vanish -/

omit [Fintype V] in
private theorem isolated_of_ne_zero (h : IsFolding J τ P) {p : V × V} {s : V → ℤˣ} (hp : edgeEnergy J τ P p s ≠ 0) :
    Isolated P τ p {u ∈ P | s u ≠ s (τ u)} := by
  unfold edgeEnergy at hp
  by_cases hb : p.1 ∈ P ∧ p.2 ∈ P
  · rw [isolated_bond hb]
    simp only [mem_filter, hb.1, hb.2, true_and]
    simp only [hb, and_self, ite_true] at hp
    by_contra hc
    refine hp (ite_eq_left_iff.2 fun _ => mul_eq_zero_of_right _ ?_)
    revert hc
    simp only [sg]
    rcases Int.units_eq_one_or (s p.1) with h₁ | h₁ <;> rcases Int.units_eq_one_or (s p.2) with h₂ | h₂ <;>
      rcases Int.units_eq_one_or (s (τ p.1)) with h₃ | h₃ <;> rcases Int.units_eq_one_or (s (τ p.2)) with h₄ | h₄ <;> simp [h₁, h₂, h₃, h₄]
  · rw [isolated_tie hb]
    have key (x : V) (hx : layerSum τ x s ≠ 0) : s x = s (τ x) := by
      revert hx
      simp only [layerSum, sg]
      rcases Int.units_eq_one_or (s x) with h₁ | h₁ <;> rcases Int.units_eq_one_or (s (τ x)) with h₂ | h₂ <;> simp [h₁, h₂]
    rw [ite_eq_right hb] at hp
    split_ifs at hp with h₁
    · have h₂ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hp).2
      simp only [mem_filter, h.involutive p.2]
      exact ⟨fun hc => hc.2 (key _ h₂.1), fun hc => hc.2 (key _ h₂.2).symm⟩
    · exact absurd rfl hp

omit [Fintype V] in
/-- If the term of `ω` does not vanish, then the two layers agree at every site of `P` that is connected to a tie. -/
theorem eq_of_edgeWeight_ne_zero (h : IsFolding J τ P) {ω : Finset (V × V)} {s : V → ℤˣ} (hω : edgeWeight J τ P ω s ≠ 0) {v : V} (hv : v ∈ P)
    (hv' : v ∉ freeSet P τ ω) : s v = s (τ v) := by
  by_contra hne
  refine hv' (subset_freeSet (filter_subset _ _) (fun p hp => isolated_of_ne_zero h (s := s) fun h0 => ?_) (mem_filter.2 ⟨hv, hne⟩))
  exact hω (prod_eq_zero hp (by rw [h0, Real.exp_zero, sub_self]))

/-! ### Invariance -/

omit [Fintype V] in
theorem edgeEnergy_comp (h : IsFolding J τ P) (p : V × V) (s : V → ℤˣ) : edgeEnergy J τ P p (s ∘ τ) = edgeEnergy J τ P p s := by
  have h' (x : V) : sg x (s ∘ τ) = sg (τ x) s := rfl
  have h'' (x : V) : layerSum τ x (s ∘ τ) = layerSum τ x s := by simp only [layerSum, h', h.involutive x, add_comm]
  simp only [edgeEnergy, h'', h', h.involutive _, add_comm]

omit [Fintype V] in
theorem edgeWeight_comp (h : IsFolding J τ P) (ω : Finset (V × V)) (s : V → ℤˣ) : edgeWeight J τ P ω (s ∘ τ) = edgeWeight J τ P ω s := by
  simp only [edgeWeight, edgeEnergy_comp h]

theorem planeWeight_congr {s s' : V → ℤˣ} (hs : ∀ x ∈ planeSites τ P, s' x = s x) : planeWeight J τ P s' = planeWeight J τ P s := by
  unfold planeWeight
  congr 2
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  simp only [sg, hs v hv, hs w hw]

omit [Fintype V] in
/-- An edge that is isolated from `U` and does not lie in `U` does not see the spins in `U`. -/
theorem edgeEnergy_congr (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) {p : V × V} (hp : Isolated P τ p U) (hp' : p ∉ U ×ˢ U) {s s' : V → ℤˣ}
    (hs : ∀ x ∉ U, s' x = s x) : edgeEnergy J τ P p s' = edgeEnergy J τ P p s := by
  by_cases h₁ : p.1 ∈ P
  · have hall : p.1 ∉ U ∧ p.2 ∉ U ∧ τ p.2 ∉ U := by
      by_cases hb : p.1 ∈ P ∧ p.2 ∈ P
      · rw [isolated_bond hb] at hp
        have h1 : p.1 ∉ U := fun hc => hp' (mem_product.2 ⟨hc, hp.1 hc⟩)
        exact ⟨h1, fun hc => h1 (hp.2 hc), fun hc => h.not_mem_of_mem _ hb.2 (hU hc)⟩
      · rw [isolated_tie hb] at hp
        exact ⟨hp.1, fun hc => hb ⟨h₁, hU hc⟩, hp.2⟩
    have hτ : τ p.1 ∉ U := fun hc => h.not_mem_of_mem _ h₁ (hU hc)
    simp only [edgeEnergy, layerSum, sg, hs _ hall.1, hs _ hall.2.1, hs _ hall.2.2, hs _ hτ]
  · simp [edgeEnergy, h₁]

/-- The spins in `U` change their sign. -/
def flipOn (U : Finset V) (s : V → ℤˣ) : V → ℤˣ := fun x => if x ∈ U then -s x else s x

omit [Fintype V] in
theorem edgeEnergy_flip (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) {p : V × V} (hp : Isolated P τ p U) (s : V → ℤˣ) :
    edgeEnergy J τ P p (flipOn U s) = edgeEnergy J τ P p s := by
  by_cases hp' : p ∈ U ×ˢ U
  · obtain ⟨h₁, h₂⟩ := mem_product.1 hp'
    have h₃ : τ p.1 ∉ U := fun hc => h.not_mem_of_mem _ (hU h₁) (hU hc)
    have h₄ : τ p.2 ∉ U := fun hc => h.not_mem_of_mem _ (hU h₂) (hU hc)
    simp [edgeEnergy, hU h₁, hU h₂, sg, flipOn, h₁, h₂, h₃, h₄]
  · exact edgeEnergy_congr h hU hp hp' fun x hx => by simp [flipOn, hx]

end Phi44Eps.Proofs.Fold
