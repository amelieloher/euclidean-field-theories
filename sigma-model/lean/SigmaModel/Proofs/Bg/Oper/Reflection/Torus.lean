module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import SigmaModel.Proofs.Bg.Oper.Reflection.Geometry
import SigmaModel.Proofs.Bg.Oper.Reflection.Product
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reflection positivity on the torus

Proves `ReflectionTorusSite` and `ReflectionTorusBond`. The common rows are held
fixed at the site cut (L6599). At the bond cut the crossing energy gives the
positive exponential kernel of L2779.
-/

public section

open MeasureTheory
open scoped InnerProductSpace BigOperators Classical

namespace SigmaModel.Bg

open ReflectionPositivity

namespace TorusReflectionProof

variable {t w n : ℕ} [NeZero t]

private abbrev Fixed (c : ZMod t) (k : ℕ) (w : ℕ) :=
  {x : Site t w // torusReflect c k x = x}

private abbrev Half (c : ZMod t) (k : ℕ) (w : ℕ) :=
  {x : Site t w // x ∈ torusHalf t w c k ∧ torusReflect c k x ≠ x}

private noncomputable def label (c : ZMod t) (k : ℕ) (w : ℕ) (he : Even t) (hk : k ≤ 1) :
    Fixed c k w ⊕ (Half c k w ⊕ Half c k w) ≃ Site t w := by
  classical
  let r := torusReflect (w := w) c k
  let A := torusHalf t w c k
  let locate (x : Site t w) : Fixed c k w ⊕ (Half c k w ⊕ Half c k w) :=
    if hf : r x = x then Sum.inl ⟨x, hf⟩
    else if ha : x ∈ A then Sum.inr (Sum.inl ⟨x, ha, hf⟩)
    else Sum.inr (Sum.inr ⟨r x, (half_cover he c hk x).resolve_left ha, by
      intro h
      exact hf (h.symm.trans (reflect_involutive c k x))⟩)
  refine
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val (fun x => r x.val))
      invFun := locate
      left_inv := ?_
      right_inv := ?_ }
  · rintro (x | x | x)
    · have hf : r x.val = x.val := x.property
      change locate x.val = _
      simp only [locate, dite_eq_left hf]
    · have hf : r x.val ≠ x.val := x.property.2
      have ha : x.val ∈ A := x.property.1
      change locate x.val = _
      simp only [locate, dite_eq_right hf, dite_eq_left ha]
    · have hnr : r (r x.val) ≠ r x.val := by
        intro h
        exact x.property.2 (h.symm.trans (reflect_involutive c k x.val))
      have hna : r x.val ∉ A := by
        intro h
        exact x.property.2 ((fixed_iff_both he c hk x.val).mpr ⟨x.property.1, h⟩)
      change locate (r x.val) = _
      simp only [locate, dite_eq_right hnr, dite_eq_right hna, Sum.inr.injEq]
      exact Subtype.ext (reflect_involutive c k x.val)
  · intro x
    by_cases hf : r x = x
    · simp [locate, hf]
    · by_cases ha : x ∈ A
      · simp [locate, hf, ha]
      · simp [locate, hf, ha, show r (r x) = x from reflect_involutive c k x]

private noncomputable def join {P H S : Type*} (e : P ⊕ (H ⊕ H) ≃ S) :
    (Config P n × (Config H n × Config H n)) ≃ᵐ Config S n :=
  ((MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : H ⊕ H => Sph n)).symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ (H ⊕ H) => Sph n)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : S => Sph n) e))

private theorem join_preserving {P H S : Type*} [Fintype P] [Fintype H] [Fintype S]
    (e : P ⊕ (H ⊕ H) ≃ S) (hn : 0 < n) :
    MeasurePreserving (join (n := n) e)
      ((productUnif P n).prod ((productUnif H n).prod (productUnif H n)))
      (productUnif S n) := by
  let _ := isProbabilityMeasure_sphUnif hn
  unfold productUnif
  exact (measurePreserving_piCongrLeft (fun _ : S => sphUnif n) e).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ : P ⊕ (H ⊕ H) => sphUnif n)).comp
      ((MeasurePreserving.id _).prod
        (measurePreserving_sumPiEquivProdPi_symm (fun _ : H ⊕ H => sphUnif n))))

private theorem join_fixed {P H S : Type*} (e : P ⊕ (H ⊕ H) ≃ S)
    (p : Config P n × (Config H n × Config H n)) (i : P) :
    join e p (e (.inl i)) = p.1 i := by
  exact Equiv.piCongrLeft_apply_apply (fun _ : S => Sph n) e _ (.inl i)

private theorem join_left {P H S : Type*} (e : P ⊕ (H ⊕ H) ≃ S)
    (p : Config P n × (Config H n × Config H n)) (i : H) :
    join e p (e (.inr (.inl i))) = p.2.1 i := by
  exact Equiv.piCongrLeft_apply_apply (fun _ : S => Sph n) e _ (.inr (.inl i))

private theorem join_right {P H S : Type*} (e : P ⊕ (H ⊕ H) ≃ S)
    (p : Config P n × (Config H n × Config H n)) (i : H) :
    join e p (e (.inr (.inr i))) = p.2.2 i := by
  exact Equiv.piCongrLeft_apply_apply (fun _ : S => Sph n) e _ (.inr (.inr i))

private noncomputable def fill (c : ZMod t) (k : ℕ) (he : Even t) (hk : k ≤ 1)
    (p : Config (Fixed c k w) n × Config (Half c k w) n) : Config (Site t w) n :=
  join (label c k w he hk) (p.1, p.2, p.2)

private theorem fill_measurable (c : ZMod t) (k : ℕ) (he : Even t) (hk : k ≤ 1) :
    Measurable (fill (w := w) (n := n) c k he hk) :=
  (join (label c k w he hk)).measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))

private theorem join_agrees (c : ZMod t) (k : ℕ) (he : Even t) (hk : k ≤ 1)
    (p : Config (Fixed c k w) n × (Config (Half c k w) n × Config (Half c k w) n))
    (x : Site t w) (hx : x ∈ torusHalf t w c k) :
    join (label c k w he hk) p x = fill c k he hk (p.1, p.2.1) x ∧
      join (label c k w he hk) p (torusReflect c k x) =
        fill c k he hk (p.1, p.2.2) x := by
  by_cases hf : torusReflect c k x = x
  · let i : Fixed c k w := ⟨x, hf⟩
    have hi : label c k w he hk (.inl i) = x := rfl
    rw [hf]
    constructor <;> simp only [fill, ← hi, join_fixed]
  · let i : Half c k w := ⟨x, hx, hf⟩
    have hl : label c k w he hk (.inr (.inl i)) = x := rfl
    have hr : label c k w he hk (.inr (.inr i)) = torusReflect c k x := rfl
    constructor
    · simp only [fill, ← hl, join_left]
    · rw [hr.symm, join_right, fill, hl.symm, join_left]

private abbrev Bond (t w : ℕ) := Fin 2 × Site t w

private def tail (b : Bond t w) : Site t w := b.2

private def head (b : Bond t w) : Site t w := b.2 + step t w b.1

private def internal (c : ZMod t) (k : ℕ) (b : Bond t w) : Prop :=
  tail b ∈ torusHalf t w c k ∧ head b ∈ torusHalf t w c k

private def reflectedInternal (c : ZMod t) (k : ℕ) (b : Bond t w) : Prop :=
  torusReflect c k (tail b) ∈ torusHalf t w c k ∧
    torusReflect c k (head b) ∈ torusHalf t w c k

private abbrev Crossing (c : ZMod t) (k w : ℕ) :=
  {b : Bond t w // ¬ internal c k b ∧ ¬ reflectedInternal c k b}

private def mirror (c : ZMod t) (k : ℕ) (b : Bond t w) : Bond t w :=
  (b.1, if b.1 = 0 then torusReflect c k (head b) else torusReflect c k (tail b))

omit [NeZero t] in
private theorem mirror_endpoints (c : ZMod t) (k : ℕ) (b : Bond t w) :
    (tail (mirror c k b) = torusReflect c k (head b) ∧
      head (mirror c k b) = torusReflect c k (tail b)) ∨
    (tail (mirror c k b) = torusReflect c k (tail b) ∧
      head (mirror c k b) = torusReflect c k (head b)) := by
  rcases b with ⟨i, x⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · left
    constructor
    · simp [mirror, tail]
    · ext <;> simp [mirror, head, tail, step, torusReflect]
      ring
  · right
    constructor
    · simp [mirror, tail]
    · ext <;> simp [mirror, head, tail, step, torusReflect]

omit [NeZero t] in
private theorem mirror_involutive (c : ZMod t) (k : ℕ) :
    Function.Involutive (mirror (w := w) c k) := by
  rintro ⟨i, x⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have he (y : Site t w) :
        head (mirror c k (0, y)) = torusReflect c k y := by
      ext <;> simp [mirror, head, step, torusReflect]
      ring
    change (0, if (0 : Fin 2) = 0 then torusReflect c k (head (mirror c k (0, x)))
      else torusReflect c k (tail (mirror c k (0, x)))) = (0, x)
    rw [ite_eq_left rfl, he, reflect_involutive c k]
  · simp [mirror, tail]
    exact reflect_involutive c k x

omit [NeZero t] in
private theorem internal_mirror (c : ZMod t) (k : ℕ) (b : Bond t w) :
    internal c k (mirror c k b) ↔ reflectedInternal c k b := by
  rcases mirror_endpoints c k b with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp only [internal, reflectedInternal, h₁, h₂, and_comm]

omit [NeZero t] in
private theorem reflectedInternal_mirror (c : ZMod t) (k : ℕ) (b : Bond t w) :
    reflectedInternal c k (mirror c k b) ↔ internal c k b := by
  rw [← internal_mirror, mirror_involutive c k]

private noncomputable def edgeWeight (c : ZMod t) (k : ℕ) (b : Bond t w) : ℝ :=
  if internal c k b then (if reflectedInternal c k b then 1 / 2 else 1) else 0

private noncomputable def edgeEnergy (β : ℝ) (q : Config (Site t w) n) (b : Bond t w) : ℝ :=
  bondEnergy β q b.2 b.1

omit [NeZero t] in
private theorem edgeEnergy_formula (β : ℝ) (q : Config (Site t w) n) (b : Bond t w) :
    edgeEnergy β q b = β / 2 * ‖(q (tail b) : Amb n) - (q (head b) : Amb n)‖ ^ 2 :=
  rfl

omit [NeZero t] in
private theorem edgeEnergy_mirror (β : ℝ) (q : Config (Site t w) n) (c : ZMod t) (k : ℕ)
    (b : Bond t w) : edgeEnergy β (q ∘ torusReflect c k) b = edgeEnergy β q (mirror c k b) := by
  rw [edgeEnergy_formula, edgeEnergy_formula]
  rcases mirror_endpoints c k b with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
    simp only [Function.comp_apply, norm_sub_rev _ (q (torusReflect c k (head b)) : Amb n)]
  · rw [h₁, h₂]
    rfl

variable [NeZero w]

private noncomputable def halfEnergy (β : ℝ) (c : ZMod t) (k : ℕ)
    (q : Config (Site t w) n) : ℝ :=
  ∑ b : Bond t w, edgeWeight c k b * edgeEnergy β q b

private theorem halfEnergy_continuous (β : ℝ) (c : ZMod t) (k : ℕ) :
    Continuous (halfEnergy (w := w) (n := n) β c k) := by
  unfold halfEnergy edgeEnergy bondEnergy
  fun_prop

private theorem halfEnergy_nonneg {β : ℝ} (hβ : 0 ≤ β) (c : ZMod t) (k : ℕ)
    (q : Config (Site t w) n) : 0 ≤ halfEnergy β c k q := by
  refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ ?_
  · unfold edgeWeight
    split <;> positivity
  · rw [edgeEnergy_formula]
    positivity

private theorem halfEnergy_congr (β : ℝ) (c : ZMod t) (k : ℕ)
    (q q' : Config (Site t w) n) (h : ∀ x ∈ torusHalf t w c k, q x = q' x) :
    halfEnergy β c k q = halfEnergy β c k q' := by
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : internal c k b
  · rw [edgeEnergy_formula, edgeEnergy_formula, h _ hb.1, h _ hb.2]
  · simp [edgeWeight, hb]

private theorem energy_split (β : ℝ) (c : ZMod t) (k : ℕ) (q : Config (Site t w) n) :
    torusEnergy β q = halfEnergy β c k q + halfEnergy β c k (q ∘ torusReflect c k) +
      ∑ b : Crossing c k w, edgeEnergy β q b.val := by
  have hmirror :
      halfEnergy β c k (q ∘ torusReflect c k) =
        ∑ b : Bond t w, edgeWeight c k (mirror c k b) * edgeEnergy β q b := by
    unfold halfEnergy
    let e : Bond t w ≃ Bond t w :=
      ⟨mirror c k, mirror c k, mirror_involutive c k, mirror_involutive c k⟩
    refine Fintype.sum_equiv e _ _ fun b => ?_
    change edgeWeight c k b * edgeEnergy β (q ∘ torusReflect c k) b =
      edgeWeight c k (mirror c k (mirror c k b)) * edgeEnergy β q (mirror c k b)
    rw [mirror_involutive c k, edgeEnergy_mirror]
  have hcross : (∑ b : Crossing c k w, edgeEnergy β q b.val) =
      ∑ b : Bond t w,
        if ¬ internal c k b ∧ ¬ reflectedInternal c k b then edgeEnergy β q b else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp
  rw [hmirror, hcross]
  simp only [torusEnergy, energyOn, bondsMeeting_univ, halfEnergy, ← Finset.sum_add_distrib]
  change (∑ i : Fin 2, ∑ x : Site t w, edgeEnergy β q (i, x)) = _
  rw [← Fintype.sum_prod_type (edgeEnergy β q)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hp : internal c k b <;> by_cases hn : reflectedInternal c k b <;>
    simp only [edgeWeight, internal_mirror, reflectedInternal_mirror, hp, hn, not_true_eq_false,
      not_false_eq_true, true_and, false_and, ite_true, ite_false, zero_mul, one_mul] <;> ring

omit [NeZero w] in
private theorem cross_match (ht : 4 ≤ t) (he : Even t) (c : ZMod t) (k : ℕ) (hk : k ≤ 1)
    (b : Crossing c k w) : head b.val = torusReflect c k (tail b.val) :=
  crossing_reflect ht he c hk b.val.1 b.val.2 b.property.1 b.property.2

omit [NeZero w] in
private noncomputable def anchor (ht : 4 ≤ t) (he : Even t) (c : ZMod t) (k : ℕ) (hk : k ≤ 1)
    (b : Crossing c k w) : Half c k w :=
  have hm := cross_match ht he c k hk b
  if ha : tail b.val ∈ torusHalf t w c k then
    ⟨tail b.val, ha, fun h => b.property.1 ⟨ha, by rwa [hm, h]⟩⟩
  else
    have hh : head b.val ∈ torusHalf t w c k := by
      rw [hm]
      exact (half_cover he c hk (tail b.val)).resolve_left ha
    ⟨head b.val, hh, fun h => ha (by
      have hr : torusReflect c k (head b.val) = tail b.val := by
        rw [hm, reflect_involutive c k]
      rwa [← hr, h])⟩

omit [NeZero w] in
private theorem anchor_endpoints (ht : 4 ≤ t) (he : Even t) (c : ZMod t) (k : ℕ) (hk : k ≤ 1)
    (b : Crossing c k w) :
    let x := (anchor ht he c k hk b).val
    (tail b.val = x ∧ head b.val = torusReflect c k x) ∨
      (tail b.val = torusReflect c k x ∧ head b.val = x) := by
  unfold anchor
  split
  · exact Or.inl ⟨rfl, cross_match ht he c k hk b⟩
  · refine Or.inr ⟨?_, rfl⟩
    change tail b.val = torusReflect c k (head b.val)
    rw [cross_match ht he c k hk b, reflect_involutive c k]

private noncomputable def seamField (ht : 4 ≤ t) (he : Even t) (c : ZMod t) (k : ℕ) (hk : k ≤ 1)
    (β : ℝ) (a : Config (Half c k w) n) : EuclideanSpace ℝ (Crossing c k w × Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt β * (a (anchor ht he c k hk j.1) : Amb n).ofLp j.2

omit [NeZero w] in
private theorem seamField_continuous (ht : 4 ≤ t) (he : Even t) (c : ZMod t)
    (k : ℕ) (hk : k ≤ 1) (β : ℝ) :
    Continuous (seamField (w := w) (n := n) ht he c k hk β) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ j.2).comp
    (continuous_subtype_val.comp (continuous_apply (anchor ht he c k hk j.1))))

private theorem seamField_inner (ht : 4 ≤ t) (he : Even t) (c : ZMod t)
    (k : ℕ) (hk : k ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (a b : Config (Half c k w) n) :
    ⟪seamField ht he c k hk β a, seamField ht he c k hk β b⟫_ℝ =
      ∑ j : Crossing c k w, β * ⟪(a (anchor ht he c k hk j) : Amb n),
        (b (anchor ht he c k hk j) : Amb n)⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    seamField, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Real.sq_sqrt hβ]
  ring

private theorem spin_bond (β : ℝ) (a b : Sph n) :
    β / 2 * ‖(a : Amb n) - (b : Amb n)‖ ^ 2 = β - β * ⟪(a : Amb n), (b : Amb n)⟫_ℝ := by
  have hs (z : Sph n) : ‖(z : Amb n)‖ = 1 :=
    by simpa only [dist_zero_right] using Metric.mem_sphere.mp z.property
  rw [norm_sub_sq_real, hs, hs]
  ring

private theorem crossing_energy (ht : 4 ≤ t) (he : Even t) (c : ZMod t)
    (k : ℕ) (hk : k ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (p : Config (Fixed c k w) n × (Config (Half c k w) n × Config (Half c k w) n)) :
    (∑ j : Crossing c k w, edgeEnergy β (join (label c k w he hk) p) j.val) =
      β * Fintype.card (Crossing c k w) -
        ⟪seamField ht he c k hk β p.2.1, seamField ht he c k hk β p.2.2⟫_ℝ := by
  rw [seamField_inner ht he c k hk hβ]
  calc
    _ = ∑ j : Crossing c k w, (β - β * ⟪(p.2.1 (anchor ht he c k hk j) : Amb n),
        (p.2.2 (anchor ht he c k hk j) : Amb n)⟫_ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      let x := anchor ht he c k hk j
      have hl : join (label c k w he hk) p x.val = p.2.1 x :=
        join_left (label c k w he hk) p x
      have hr : join (label c k w he hk) p (torusReflect c k x.val) = p.2.2 x :=
        join_right (label c k w he hk) p x
      rw [edgeEnergy_formula]
      rcases anchor_endpoints ht he c k hk j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂, hl, hr, spin_bond]
      · rw [h₁, h₂, hr, hl, norm_sub_rev, spin_bond]
    _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]

private noncomputable def halfTest (β : ℝ) (c : ZMod t) (k : ℕ) (he : Even t) (hk : k ≤ 1)
    (F : Config (Site t w) n → ℂ) (p : Config (Fixed c k w) n × Config (Half c k w) n) : ℂ :=
  star (F (fill c k he hk p)) * (Real.exp (-halfEnergy β c k (fill c k he hk p)) : ℂ)

private theorem halfTest_measurable (β : ℝ) (c : ZMod t) (k : ℕ) (he : Even t) (hk : k ≤ 1)
    {F : Config (Site t w) n → ℂ} (hF : Measurable F) :
    Measurable (halfTest β c k he hk F) := by
  have hf := fill_measurable (w := w) (n := n) c k he hk
  have hE := (halfEnergy_continuous (w := w) (n := n) β c k).measurable.comp hf
  exact (Complex.continuous_conj.measurable.comp (hF.comp hf)).mul
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hE.neg))

private theorem halfTest_bound {β : ℝ} (hβ : 0 ≤ β) (c : ZMod t) (k : ℕ)
    (he : Even t) (hk : k ≤ 1) {F : Config (Site t w) n → ℂ} {C : ℝ}
    (hC : ∀ q, ‖F q‖ ≤ C) (p : Config (Fixed c k w) n × Config (Half c k w) n) :
    ‖halfTest β c k he hk F p‖ ≤ C := by
  rw [halfTest, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hweight : Real.exp (-halfEnergy β c k (fill c k he hk p)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (halfEnergy_nonneg hβ c k _))
  exact (mul_le_mul_of_nonneg_left hweight (norm_nonneg _)).trans (by simpa using hC _)

private theorem pullback_integrand (ht : 4 ≤ t) (he : Even t) (c : ZMod t)
    (k : ℕ) (hk : k ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {F : Config (Site t w) n → ℂ}
    (hF : DependsOn F (torusHalf t w c k))
    (p : Config (Fixed c k w) n × (Config (Half c k w) n × Config (Half c k w) n)) :
    let q := join (label c k w he hk) p
    let f := halfTest β c k he hk F
    let B := seamField (n := n) ht he c k hk β
    (Real.exp (-torusEnergy β q) : ℂ) * (star (F (q ∘ torusReflect c k)) * F q) =
      (Real.exp (-(β * Fintype.card (Crossing c k w))) : ℂ) *
        (star (f (p.1, p.2.1)) * f (p.1, p.2.2) *
          (Real.exp ⟪B p.2.1, B p.2.2⟫_ℝ : ℂ)) := by
  let q := join (label c k w he hk) p
  let a := fill c k he hk (p.1, p.2.1)
  let b := fill c k he hk (p.1, p.2.2)
  have ha (x : Site t w) (hx : x ∈ torusHalf t w c k) : q x = a x :=
    (join_agrees c k he hk p x hx).1
  have hb (x : Site t w) (hx : x ∈ torusHalf t w c k) : (q ∘ torusReflect c k) x = b x :=
    (join_agrees c k he hk p x hx).2
  let I := ⟪seamField ht he c k hk β p.2.1, seamField ht he c k hk β p.2.2⟫_ℝ
  let K := β * Fintype.card (Crossing c k w)
  have hE : torusEnergy β q = halfEnergy β c k a + halfEnergy β c k b + (K - I) := by
    rw [energy_split β c k q, halfEnergy_congr β c k q a ha,
      halfEnergy_congr β c k (q ∘ torusReflect c k) b hb, crossing_energy ht he c k hk hβ]
  change (Real.exp (-torusEnergy β q) : ℂ) *
    (star (F (q ∘ torusReflect c k)) * F q) = (Real.exp (-K) : ℂ) *
    (star (halfTest β c k he hk F (p.1, p.2.1)) * halfTest β c k he hk F (p.1, p.2.2) *
      (Real.exp I : ℂ))
  rw [hE, hF ha, hF hb]
  change _ = (Real.exp (-K) : ℂ) *
    (star (star (F a) * (Real.exp (-halfEnergy β c k a) : ℂ)) *
      (star (F b) * (Real.exp (-halfEnergy β c k b) : ℂ)) * (Real.exp I : ℂ))
  rw [show -(halfEnergy β c k a + halfEnergy β c k b + (K - I)) =
    -K + (-halfEnergy β c k a + -halfEnergy β c k b) + I by ring]
  simp only [Real.exp_add, Complex.ofReal_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem torus_integral_factor (β : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ g : Config (Site t w) n → ℂ,
      (∫ q, g q ∂torusLaw β t w n) =
        s • ∫ q, (Real.exp (-torusEnergy β q) : ℂ) * g q ∂productUnif (Site t w) n := by
  let d (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hE : Continuous (torusEnergy (t := t) (w := w) (n := n) β) :=
    continuous_energyOn β Finset.univ
  have hd : Measurable d := hE.neg.rexp.measurable.ennreal_ofReal
  refine ⟨(((productUnif (Site t w) n).withDensity d Set.univ)⁻¹).toReal,
    ENNReal.toReal_nonneg, fun g => ?_⟩
  unfold torusLaw normalize
  change (∫ q, g q ∂(((productUnif (Site t w) n).withDensity d Set.univ)⁻¹) •
    (productUnif (Site t w) n).withDensity d) = _
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hd]
  · simp only [d, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul]
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

private theorem torus_positive (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (ht : 4 ≤ t)
    (he : Even t) (c : ZMod t) (k : ℕ) (hk : k ≤ 1)
    (F : Config (Site t w) n → ℂ) (C : ℝ) (hF : Measurable F)
    (hC : ∀ q, ‖F q‖ ≤ C) (hdep : DependsOn F (torusHalf t w c k)) :
    let a := ∫ q, star (F (q ∘ torusReflect c k)) * F q ∂torusLaw β t w n
    0 ≤ a.re ∧ a.im = 0 := by
  let P := Config (Fixed c k w) n
  let X := Config (Half c k w) n
  let ν : Measure P := productUnif (Fixed c k w) n
  let μ : Measure X := productUnif (Half c k w) n
  let _ := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let B : X → EuclideanSpace ℝ (Crossing c k w × Fin n) := seamField ht he c k hk β
  have hB : Continuous B := seamField_continuous ht he c k hk β
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
  let f : P × X → ℂ := halfTest β c k he hk F
  let z (p : P × (X × X)) : ℂ :=
    star (f (p.1, p.2.1)) * f (p.1, p.2.2) * (Real.exp ⟪B p.2.1, B p.2.2⟫_ℝ : ℂ)
  have hz : 0 ≤ (∫ p, z p ∂ν.prod (μ.prod μ)).re ∧ (∫ p, z p ∂ν.prod (μ.prod μ)).im = 0 :=
    integral_coupled_sections ν μ B hB.measurable R (fun x => hR x trivial)
      f (halfTest_measurable β c k he hk hF) C (halfTest_bound hβ c k he hk hC)
  let K : ℝ := β * Fintype.card (Crossing c k w)
  let g (q : Config (Site t w) n) := star (F (q ∘ torusReflect c k)) * F q
  let e : P × (X × X) ≃ᵐ Config (Site t w) n := join (label c k w he hk)
  have hp : MeasurePreserving e (ν.prod (μ.prod μ)) (productUnif (Site t w) n) :=
    join_preserving (label c k w he hk) hn
  have htransport : (∫ q, (Real.exp (-torusEnergy β q) : ℂ) * g q ∂productUnif (Site t w) n) =
      (Real.exp (-K) : ℂ) * (∫ p, z p ∂ν.prod (μ.prod μ)) := by
    rw [← hp.integral_comp' (fun q => (Real.exp (-torusEnergy β q) : ℂ) * g q)]
    have hi : (fun p => (Real.exp (-torusEnergy β (e p)) : ℂ) * g (e p)) =
        fun p => (Real.exp (-K) : ℂ) * z p :=
      funext (pullback_integrand ht he c k hk hβ hdep)
    rw [hi, integral_const_mul]
  obtain ⟨s, hs, hsEq⟩ := torus_integral_factor (t := t) (w := w) (n := n) β
  change 0 ≤ (∫ q, g q ∂torusLaw β t w n).re ∧ (∫ q, g q ∂torusLaw β t w n).im = 0
  rw [hsEq g, htransport]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨mul_nonneg hs (mul_nonneg (Real.exp_pos _).le hz.1), by rw [hz.2, mul_zero, mul_zero]⟩

end TorusReflectionProof

theorem ReflectionTorusSite.proof : ReflectionTorusSite.Stmt := by
  intro n t w _ _ β hn hβ ht _ he c F C hF hC hdep
  exact TorusReflectionProof.torus_positive hn hβ ht he c 0 (by decide) F C hF hC hdep

theorem ReflectionTorusBond.proof : ReflectionTorusBond.Stmt := by
  intro n t w _ _ β hn hβ ht _ he c F C hF hC hdep
  exact TorusReflectionProof.torus_positive hn hβ ht he c 1 (by decide) F C hF hC hdep

end SigmaModel.Bg
