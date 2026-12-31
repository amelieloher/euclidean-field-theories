module

public import Phi44.Defs.P1.Gibbs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Site planes and the zero-exterior box energy

The gradient part of the box energy consists of a uniform on-site quadratic
term and the internal nearest-neighbour hopping term (paper, lines 2701–2703).
The site reflections at line 3151 permute the hopping terms.
-/

noncomputable section

open Finset

namespace Phi44.Proofs.Poisson

private noncomputable def onSite (mass g u : ℝ) : ℝ := (4 + mass / 2) * u ^ 2 + g / 4 * u ^ 4

private theorem box_next_sq (U : Finset Site) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0) (k : Fin 4) :
    (∑ x ∈ U, φ (x + unitVec k) ^ 2) =
      ∑ x ∈ U, if x - unitVec k ∈ U then φ x ^ 2 else 0 := by
  rw [← sum_filter]
  have he (x : Site) : φ (x + unitVec k) ^ 2 =
      if x + unitVec k ∈ U then φ (x + unitVec k) ^ 2 else 0 := by
    split_ifs with h
    · rfl
    · rw [hφ _ h, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ x ∈ U.filter (fun x => x + unitVec k ∈ U), φ (x + unitVec k) ^ 2 := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => he x
    _ = _ := ?_
  refine sum_bij' (fun x _ => x + unitVec k) (fun x _ => x - unitVec k) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa only [add_sub_cancel_right] using hx.1⟩
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa only [sub_add_cancel] using hx.1⟩
  · exact fun x _ => add_sub_cancel_right x _
  · exact fun x _ => sub_add_cancel x _
  · exact fun _ _ => rfl

private theorem localEnergy_zero_expansion (U : Finset Site) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0)
    (mass g : ℝ) :
    localEnergy g mass 0 U φ =
      (∑ x ∈ U, onSite mass g (φ x)) - ∑ k, ∑ x ∈ U, φ x * φ (x + unitVec k) := by
  have hlocal (x : Site) (k : Fin 4) :
      latticeGrad k φ x ^ 2 / 2 +
          (if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2) =
        φ x ^ 2 - φ x * φ (x + unitVec k) +
          (φ (x + unitVec k) ^ 2 - (if x - unitVec k ∈ U then φ x ^ 2 else 0)) / 2 := by
    by_cases h : x - unitVec k ∈ U
    · simp only [h, ite_true, latticeGrad, add_zero]
      ring
    · simp only [h, ite_false, latticeGrad, sub_add_cancel, hφ _ h, sub_zero]
      ring
  have herr :
      ∑ x ∈ U, ∑ k, (φ (x + unitVec k) ^ 2 - (if x - unitVec k ∈ U then φ x ^ 2 else 0)) / 2 = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← sum_div, sum_sub_distrib, box_next_sq U φ hφ, sub_self, zero_div]
  simp only [localEnergy, hlocal, zero_mul, sub_zero, sum_add_distrib, sum_sub_distrib,
    onSite, add_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_comm (s := U) (t := univ) (f := fun x k => φ x * φ (x + unitVec k)), herr]
  ring

/-- Integer layer normal to the axis (`i = j`) or diagonal (`i ≠ j`). -/
@[expose] public def siteLayer (i j : Fin 4) (x : Site) : ℤ :=
  if i = j then x i else x i + x j

/-- Site reflection fixing the layer at zero (paper, line 3151). -/
@[expose] public def siteReflection (i j : Fin 4) (x : Site) : Site :=
  fun k => if k ∈ ({i, j} : Finset (Fin 4)) then -x (Equiv.swap i j k) else x (Equiv.swap i j k)

private theorem reflect_left (i j : Fin 4) (x : Site) : siteReflection i j x i = -x j := by
  simp [siteReflection]

private theorem reflect_right (i j : Fin 4) (x : Site) : siteReflection i j x j = -x i := by
  simp [siteReflection]

private theorem reflect_other {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j) (x : Site) :
    siteReflection i j x k = x k := by
  simp [siteReflection, hi, hj, Equiv.swap_apply_of_ne_of_ne]

public theorem siteReflection_involutive (i j : Fin 4) : Function.Involutive (siteReflection i j) := by
  intro x
  funext k
  by_cases hk : k = i
  · subst k
    rw [reflect_left, reflect_right, neg_neg]
  · by_cases hk' : k = j
    · subst k
      rw [reflect_right, reflect_left, neg_neg]
    · rw [reflect_other hk hk', reflect_other hk hk']

public theorem siteLayer_reflection (i j : Fin 4) (x : Site) :
    siteLayer i j (siteReflection i j x) = -siteLayer i j x := by
  unfold siteLayer
  rw [reflect_left, reflect_right]
  split <;> rename_i h
  · rw [h]
  · omega

public theorem siteReflection_fixed {i j : Fin 4} {x : Site} (hx : siteLayer i j x = 0) :
    siteReflection i j x = x := by
  funext k
  unfold siteLayer at hx
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl] at hx
    by_cases hk : k = i
    · subst k
      rw [reflect_left, hx, neg_zero]
    · exact reflect_other hk hk x
  · rw [ite_eq_right h] at hx
    by_cases hk : k = i
    · subst k
      rw [reflect_left]
      omega
    · by_cases hk' : k = j
      · subst k
        rw [reflect_right]
        omega
      · exact reflect_other hk hk' x

public theorem siteReflection_mem_box (i j : Fin 4) {r : ℕ} {x : Site} (hx : x ∈ box r) :
    siteReflection i j x ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro k
  unfold siteReflection
  split
  · obtain ⟨hl, hu⟩ := hx (Equiv.swap i j k)
    omega
  · exact hx _

public theorem siteReflection_add (i j : Fin 4) (x y : Site) :
    siteReflection i j (x + y) = siteReflection i j x + siteReflection i j y := by
  funext k
  simp only [siteReflection, Pi.add_apply]
  split <;> simp only [neg_add_rev, add_comm]

private def step (s : Fin 4 × Bool) : Site := if s.2 then unitVec s.1 else -unitVec s.1

private def swapStep (i j : Fin 4) (s : Fin 4 × Bool) : Fin 4 × Bool :=
  (Equiv.swap i j s.1, if s.1 ∈ ({i, j} : Finset (Fin 4)) then !s.2 else s.2)

private theorem swapStep_injective (i j : Fin 4) : Function.Injective (swapStep i j) := by
  rintro ⟨k, a⟩ ⟨l, b⟩ h
  have he : k = l := (Equiv.swap i j).injective (congrArg Prod.fst h)
  subst l
  have hb := congrArg Prod.snd h
  dsimp only [swapStep] at hb
  by_cases hk : k ∈ ({i, j} : Finset (Fin 4))
  · simp only [ite_eq_left hk] at hb
    have he : a = b := by simpa only [Bool.not_not] using congrArg (! ·) hb
    rw [he]
  · simp only [hk, ite_false] at hb
    rw [hb]

private theorem reflect_step (i j : Fin 4) (s : Fin 4 × Bool) :
    siteReflection i j (step s) = step (swapStep i j s) := by
  rcases s with ⟨l, b⟩
  funext k
  have he : k = Equiv.swap i j l ↔ Equiv.swap i j k = l := Equiv.swap_apply_eq_iff.symm
  by_cases hkl : k = Equiv.swap i j l
  · subst k
    have hm : Equiv.swap i j l ∈ ({i, j} : Finset (Fin 4)) ↔ l ∈ ({i, j} : Finset (Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h₁ : Equiv.swap i j l = i ↔ l = j := by
        calc
          _ ↔ Equiv.swap i j l = Equiv.swap i j j := by rw [Equiv.swap_apply_right]
          _ ↔ l = j := (Equiv.swap i j).injective.eq_iff
      have h₂ : Equiv.swap i j l = j ↔ l = i := by
        calc
          _ ↔ Equiv.swap i j l = Equiv.swap i j i := by rw [Equiv.swap_apply_left]
          _ ↔ l = i := (Equiv.swap i j).injective.eq_iff
      rw [h₁, h₂, or_comm]
    by_cases hl : l ∈ ({i, j} : Finset (Fin 4))
    · have h' := hm.mpr hl
      cases b <;> simp [siteReflection, swapStep, hl, h', step, unitVec]
    · have h' : Equiv.swap i j l ∉ ({i, j} : Finset (Fin 4)) := fun h => hl (hm.mp h)
      cases b <;> simp [siteReflection, swapStep, hl, h', step, unitVec]
  · have h' : Equiv.swap i j k ≠ l := fun hk => hkl (he.mpr hk)
    have hzero (c : Bool) : step ((Equiv.swap i j) l, c) k = 0 := by
      cases c <;> simp [step, unitVec, Pi.single_eq_of_ne hkl]
    change siteReflection i j (step (l, b)) k =
      step ((Equiv.swap i j) l, if l ∈ ({i, j} : Finset (Fin 4)) then !b else b) k
    rw [hzero]
    cases b <;> simp [siteReflection, step, unitVec, Pi.single_eq_of_ne h']

/-- The signed nearest-neighbour hopping coefficient. -/
public def hopping (x y : Site) : ℝ :=
  ∑ s : Fin 4 × Bool, if x + step s = y then 1 else 0

public theorem hopping_reflect (i j : Fin 4) (x y : Site) :
    hopping (siteReflection i j x) (siteReflection i j y) = hopping x y := by
  let e : (Fin 4 × Bool) ≃ (Fin 4 × Bool) :=
    Equiv.ofBijective (swapStep i j) (Finite.injective_iff_bijective.mp (swapStep_injective i j))
  unfold hopping
  rw [← e.sum_comp (fun s => if siteReflection i j x + step s = siteReflection i j y then
    (1 : ℝ) else 0)]
  refine sum_congr rfl fun s _ => ?_
  change (if siteReflection i j x + step (swapStep i j s) = siteReflection i j y then
    (1 : ℝ) else 0) = _
  rw [← reflect_step, ← siteReflection_add]
  simp only [(siteReflection_involutive i j).injective.eq_iff]

public theorem hopping_symm (x y : Site) : hopping x y = hopping y x := by
  let e : (Fin 4 × Bool) ≃ (Fin 4 × Bool) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.swap false true)
  unfold hopping
  rw [← e.sum_comp (fun s => if y + step s = x then (1 : ℝ) else 0)]
  refine sum_congr rfl fun s _ => ?_
  have hstep : step (e s) = -step s := by
    obtain ⟨k, b⟩ := s
    cases b <;> simp [e, step]
  simp only [hstep, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  by_cases heq : x + step s = y
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]

private theorem layer_step (i j : Fin 4) (x : Site) (s : Fin 4 × Bool) :
    siteLayer i j x - 1 ≤ siteLayer i j (x + step s) := by
  obtain ⟨k, b⟩ := s
  by_cases hij : i = j
  · subst j
    by_cases hk : i = k
    · subst k
      cases b <;> simp [siteLayer, step, unitVec]
      omega
    · cases b <;> simp [siteLayer, step, unitVec, Pi.single_eq_of_ne hk]
  · by_cases hk : i = k
    · subst k
      cases b <;> simp [siteLayer, step, unitVec, hij] <;> omega
    · by_cases hj : j = k
      · subst k
        cases b <;> simp [siteLayer, step, unitVec, hij] <;> omega
      · cases b <;> simp [siteLayer, step, unitVec, hij, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hj]

public theorem hopping_no_cross {i j : Fin 4} {x y : Site}
    (hx : 0 < siteLayer i j x) (hy : siteLayer i j y < 0) : hopping x y = 0 := by
  unfold hopping
  apply sum_eq_zero
  intro s _
  have hn : x + step s ≠ y := by
    intro he
    have hs := layer_step i j x s
    rw [he] at hs
    omega
  rw [ite_eq_right hn]

/-- Symmetric nearest-neighbour expression for the energy with zero exterior
spins, using the on-site coefficient from paper line 2701. -/
public theorem localEnergy_zero_hopping (U : Finset Site) (φ : Field)
    (hφ : ∀ x ∉ U, φ x = 0) (mass g : ℝ) :
    localEnergy g mass 0 U φ =
      (∑ x ∈ U, ((4 + mass / 2) * φ x ^ 2 + g / 4 * φ x ^ 4)) -
        (∑ x ∈ U, ∑ y ∈ U, hopping x y * φ x * φ y) / 2 := by
  rw [localEnergy_zero_expansion U φ hφ]
  suffices he : (∑ x ∈ U, ∑ y ∈ U, hopping x y * φ x * φ y) =
      2 * ∑ k, ∑ x ∈ U, φ x * φ (x + unitVec k) by
    rw [he]
    simp only [onSite]
    ring
  have hselect (x d : Site) :
      ∑ y ∈ U, (if x + d = y then (1 : ℝ) else 0) * φ x * φ y = φ x * φ (x + d) := by
    by_cases h : x + d ∈ U
    · rw [sum_eq_single_of_mem (x + d) h]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
    · rw [hφ _ h, mul_zero]
      exact sum_eq_zero fun y hy => by
        have hn : x + d ≠ y := fun he => h (he ▸ hy)
        simp [hn]
  have hback (k : Fin 4) :
      ∑ x ∈ U, φ x * φ (x - unitVec k) = ∑ x ∈ U, φ x * φ (x + unitVec k) := by
    have hb (x : Site) : φ x * φ (x - unitVec k) =
        if x - unitVec k ∈ U then φ x * φ (x - unitVec k) else 0 := by
      split_ifs with h
      · rfl
      · rw [hφ _ h, mul_zero]
    have hf (x : Site) : φ x * φ (x + unitVec k) =
        if x + unitVec k ∈ U then φ x * φ (x + unitVec k) else 0 := by
      split_ifs with h
      · rfl
      · rw [hφ _ h, mul_zero]
    rw [show ∑ x ∈ U, φ x * φ (x - unitVec k) =
        ∑ x ∈ U.filter (fun x => x - unitVec k ∈ U), φ x * φ (x - unitVec k) by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => hb x]
    rw [show ∑ x ∈ U, φ x * φ (x + unitVec k) =
        ∑ x ∈ U.filter (fun x => x + unitVec k ∈ U), φ x * φ (x + unitVec k) by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => hf x]
    refine sum_bij' (fun x _ => x - unitVec k) (fun x _ => x + unitVec k) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx ⊢
      simpa only [sub_add_cancel] using ⟨hx.2, hx.1⟩
    · intro x hx
      rw [mem_filter] at hx ⊢
      simpa only [add_sub_cancel_right] using ⟨hx.2, hx.1⟩
    · exact fun x _ => sub_add_cancel x _
    · exact fun x _ => add_sub_cancel_right x _
    · intro x _
      rw [sub_add_cancel, mul_comm]
  simp only [hopping, sum_mul]
  have hxy (x : Site) :
      ∑ y ∈ U, ∑ s : Fin 4 × Bool, (if x + step s = y then (1 : ℝ) else 0) * φ x * φ y =
        ∑ s : Fin 4 × Bool, φ x * φ (x + step s) := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => hselect x (step s)
  simp_rw [hxy]
  rw [sum_comm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, step, Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg,
    hback, ← two_mul, mul_sum]

end Phi44.Proofs.Poisson
