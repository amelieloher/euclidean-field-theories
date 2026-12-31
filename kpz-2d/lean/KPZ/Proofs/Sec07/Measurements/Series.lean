module

public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Algebra.Order.Group.MinMax

/-! Quadratic expansion arithmetic with uniform remainders and convergence of
coefficients as used in Steps 2 and 3 of the proof of Proposition 7.5. -/

open Filter Asymptotics
open scoped Topology

namespace KPZ.Measurements

variable {ι : Type*} {F : Filter ι} {u δ : ι → ℝ}

public theorem bound_one {f : ι → ℝ} {M : ℝ} (h : ∀ᶠ i in F, |f i| ≤ M) :
    f =O[F] (fun _ => (1 : ℝ)) :=
  IsBigO.of_bound M (by simpa only [Real.norm_eq_abs, abs_one, mul_one] using h)

public theorem inv_bound_one {f : ι → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ᶠ i in F, b ≤ f i) :
    (fun i => (f i)⁻¹) =O[F] (fun _ => (1 : ℝ)) := by
  apply bound_one (M := b⁻¹)
  filter_upwards [h] with i hi
  rw [abs_inv, abs_of_pos (hb.trans_le hi)]
  exact inv_anti₀ hb hi

public structure Coefficient (F : Filter ι) (δ : ι → ℝ) where
  value : ι → ℝ
  limit : ℝ
  bounded : value =O[F] (fun _ => (1 : ℝ))
  converges : (fun i => value i - limit) =O[F] δ

namespace Coefficient

@[expose] public noncomputable def const (c : ℝ) : Coefficient F δ :=
  ⟨fun _ => c, c, isBigO_const_one ℝ c F, (isBigO_zero _ _).congr_left (fun _ => (sub_self c).symm)⟩

@[expose] public noncomputable def add (a b : Coefficient F δ) : Coefficient F δ :=
  ⟨fun i => a.value i + b.value i, a.limit + b.limit, a.bounded.add b.bounded,
    (a.converges.add b.converges).congr_left (fun _ => by ring)⟩

@[expose] public noncomputable def neg (a : Coefficient F δ) : Coefficient F δ :=
  ⟨fun i => -a.value i, -a.limit, a.bounded.neg_left,
    a.converges.neg_left.congr_left (fun _ => by ring)⟩

@[expose] public noncomputable def mul (a b : Coefficient F δ) : Coefficient F δ := by
  refine ⟨fun i => a.value i * b.value i, a.limit * b.limit,
    (a.bounded.mul b.bounded).congr_right (fun _ => one_mul _), ?_⟩
  have ha := (a.converges.mul b.bounded).congr_right (fun _ => mul_one _)
  have hb := ((isBigO_const_one ℝ a.limit F).mul b.converges).congr_right (fun _ => one_mul _)
  exact (ha.add hb).congr_left (fun _ => by ring)

@[expose] public noncomputable def inv (a : Coefficient F δ) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ i in F, b ≤ a.value i) (hlim : 0 < a.limit) : Coefficient F δ := by
  let c := inv_bound_one hb h
  refine ⟨fun i => (a.value i)⁻¹, a.limit⁻¹, c, ?_⟩
  have H := ((a.converges.neg_left.mul c).mul (isBigO_const_one ℝ a.limit⁻¹ F)).congr_right (g₂ := δ)
    (fun _ => by simp only [mul_one])
  apply H.congr' _ EventuallyEq.rfl
  filter_upwards [h] with i hi
  field_simp [(hb.trans_le hi).ne', hlim.ne']
  ring

@[expose] public noncomputable def lower (a : Coefficient F δ) (b : ℝ) : Coefficient F δ := by
  refine ⟨fun i => max b (a.value i), max b a.limit, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := a.bounded.exists_pos
    apply bound_one (M := max |b| C)
    filter_upwards [hC.bound] with i hi
    have hc : |a.value i| ≤ C := by simpa only [Real.norm_eq_abs, abs_one, mul_one] using hi
    exact (abs_max_le_max_abs_abs).trans (max_le_max_left _ hc)
  · obtain ⟨C, hC⟩ := a.converges.isBigOWith
    apply IsBigO.of_bound C
    filter_upwards [hC.bound] with i hi
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_max b (a.value i) b a.limit).trans ?_
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (a.value i - a.limit)),
      ← Real.norm_eq_abs (a.value i - a.limit), max_eq_right (norm_nonneg (a.value i - a.limit))] using hi

end Coefficient

public structure Quadratic (F : Filter ι) (u δ : ι → ℝ) (f : ι → ℝ) where
  a₀ : Coefficient F δ
  a₁ : Coefficient F δ
  a₂ : Coefficient F δ
  error : (fun i => f i - (a₀.value i + a₁.value i * u i + a₂.value i * (u i)^2))
    =O[F] (fun i => (u i)^3)

namespace Quadratic

@[expose] public noncomputable def constant (a : Coefficient F δ) : Quadratic F u δ a.value :=
  ⟨a, .const 0, .const 0, (isBigO_zero _ _).congr_left (fun _ => by simp [Coefficient.const])⟩

@[expose] public noncomputable def add {f g : ι → ℝ} (a : Quadratic F u δ f) (b : Quadratic F u δ g) :
    Quadratic F u δ (fun i => f i + g i) :=
  ⟨a.a₀.add b.a₀, a.a₁.add b.a₁, a.a₂.add b.a₂,
    (a.error.add b.error).congr_left (fun _ => by simp only [Coefficient.add]; ring)⟩

@[expose] public noncomputable def sub {f g : ι → ℝ} (a : Quadratic F u δ f) (b : Quadratic F u δ g) :
    Quadratic F u δ (fun i => f i - g i) :=
  ⟨a.a₀.add b.a₀.neg, a.a₁.add b.a₁.neg, a.a₂.add b.a₂.neg,
    (a.error.sub b.error).congr_left (fun _ => by simp only [Coefficient.add, Coefficient.neg]; ring)⟩

@[expose] public noncomputable def transfer {f g : ι → ℝ} (a : Quadratic F u δ f)
    (h : (fun i => g i - f i) =O[F] (fun i => (u i)^3)) : Quadratic F u δ g :=
  ⟨a.a₀, a.a₁, a.a₂, (h.add a.error).congr_left (fun _ => by ring)⟩

public theorem pow_one_bound (hu : ∀ᶠ i in F, |u i| ≤ 1) (k : ℕ) :
    (fun i => (u i)^k) =O[F] (fun _ => (1 : ℝ)) := by
  apply bound_one (M := 1)
  filter_upwards [hu] with i hi
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hi

public theorem pow_bound (hu : ∀ᶠ i in F, |u i| ≤ 1) {j k : ℕ} (h : j ≤ k) :
    (fun i => (u i)^k) =O[F] (fun i => (u i)^j) := by
  apply IsBigO.of_bound'
  filter_upwards [hu] with i hi
  simp only [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg _) hi h

public theorem poly_bounded {f : ι → ℝ} (a : Quadratic F u δ f) (hu : ∀ᶠ i in F, |u i| ≤ 1) :
    (fun i => a.a₀.value i + a.a₁.value i * u i + a.a₂.value i * (u i)^2) =O[F] (fun _ => (1 : ℝ)) := by
  have h₁ := (a.a₁.bounded.mul (pow_one_bound hu 1)).congr
    (fun _ => by rw [pow_one]) (fun _ => mul_one _)
  have h₂ := (a.a₂.bounded.mul (pow_one_bound hu 2)).congr_right (fun _ => mul_one _)
  exact (a.a₀.bounded.add h₁).add h₂

public theorem bounded {f : ι → ℝ} (a : Quadratic F u δ f) (hu : ∀ᶠ i in F, |u i| ≤ 1) :
    f =O[F] (fun _ => (1 : ℝ)) :=
  ((a.error.trans (pow_one_bound hu 3)).add (poly_bounded a hu)).congr_left (fun _ => sub_add_cancel _ _)

public theorem deviation {f : ι → ℝ} (a : Quadratic F u δ f) (hu : ∀ᶠ i in F, |u i| ≤ 1) :
    (fun i => f i - a.a₀.value i) =O[F] u := by
  have hp (k : ℕ) (hk : 1 ≤ k) (c : Coefficient F δ) :
      (fun i => c.value i * (u i)^k) =O[F] u :=
    (c.bounded.mul (pow_bound hu hk)).congr_right (fun _ => by rw [one_mul, pow_one])
  have he := (a.error.trans (pow_bound hu (show 1 ≤ 3 by decide))).congr_right (fun _ => pow_one _)
  exact ((he.add (hp 1 le_rfl a.a₁)).add (hp 2 (by decide) a.a₂)).congr_left
    (fun _ => by simp only [pow_one]; ring)

@[expose] public noncomputable def mul {f g : ι → ℝ} (a : Quadratic F u δ f)
    (b : Quadratic F u δ g) (hu : ∀ᶠ i in F, |u i| ≤ 1) : Quadratic F u δ (fun i => f i * g i) := by
  refine ⟨a.a₀.mul b.a₀, (a.a₀.mul b.a₁).add (a.a₁.mul b.a₀),
    ((a.a₀.mul b.a₂).add (a.a₁.mul b.a₁)).add (a.a₂.mul b.a₀), ?_⟩
  have h₁ := (a.error.mul (b.bounded hu)).congr_right (fun _ => mul_one _)
  have h₂ := ((poly_bounded a hu).mul b.error).congr_right (fun _ => one_mul _)
  have h₃ := (((a.a₁.mul b.a₂).add (a.a₂.mul b.a₁)).bounded.mul
    (pow_bound hu (show 3 ≤ 3 by decide))).congr_right (fun _ => one_mul _)
  have h₄ := ((a.a₂.mul b.a₂).bounded.mul
    (pow_bound hu (show 3 ≤ 4 by decide))).congr_right (fun _ => one_mul _)
  refine (((h₁.add h₂).add h₃).add h₄).congr_left fun _ => ?_
  simp only [Coefficient.mul, Coefficient.add]
  ring

@[expose] public noncomputable def replaceConstant {f : ι → ℝ} (a : Quadratic F u δ f)
    (b : Coefficient F δ) (h : a.a₀.value =ᶠ[F] b.value) : Quadratic F u δ f :=
  ⟨b, a.a₁, a.a₂, a.error.congr' (h.mono fun _ hi => by dsimp only; rw [hi]) EventuallyEq.rfl⟩

@[expose] public noncomputable def inv {f : ι → ℝ} (a : Quadratic F u δ f)
    (hu : ∀ᶠ i in F, |u i| ≤ 1) {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h₀ : ∀ᶠ i in F, b ≤ a.a₀.value i) (h₀' : 0 < a.a₀.limit)
    (h : ∀ᶠ i in F, b' ≤ f i) : Quadratic F u δ (fun i => (f i)⁻¹) := by
  let c := a.a₀.inv hb h₀ h₀'
  let one : Quadratic F u δ (fun _ => 1) := constant (.const 1)
  let y (i : ι) := f i * c.value i - 1
  let Y : Quadratic F u δ y :=
    (((a.mul (constant c) hu).sub one)).replaceConstant (.const 0) (by
      filter_upwards [h₀] with i hi
      change a.a₀.value i * (a.a₀.value i)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ (hb.trans_le hi).ne', sub_self])
  let D := (constant c).mul ((one.sub Y).add (Y.mul Y hu)) hu
  have hy : y =O[F] u := by
    simpa only [Y, replaceConstant, Coefficient.const, sub_zero] using Y.deviation hu
  have E := ((hy.pow 3).neg_left.mul (inv_bound_one hb' h)).congr_right (fun _ => mul_one _)
  let R := D.transfer (g := fun i => (f i)⁻¹) (E.congr' (by
    filter_upwards [h] with i hi
    dsimp only [y]
    field_simp [(hb'.trans_le hi).ne']
    ring) EventuallyEq.rfl)
  exact R.replaceConstant c (Eventually.of_forall fun i => by
    change c.value i * (1 + -0 + 0 * 0) = c.value i
    ring)

@[expose] public noncomputable def normalize {f : ι → ℝ} (a : Quadratic F u δ f)
    (hu : ∀ᶠ i in F, |u i| ≤ 1) {b : ℝ} (hb : 0 < b)
    (h₀ : ∀ᶠ i in F, b ≤ a.a₀.value i) (h₀' : 0 < a.a₀.limit) :
    Quadratic F u δ (fun i => f i * (a.a₀.value i)⁻¹) :=
  (a.mul (constant (a.a₀.inv hb h₀ h₀')) hu).replaceConstant (.const 1) (by
    filter_upwards [h₀] with i hi
    exact mul_inv_cancel₀ (hb.trans_le hi).ne')

public theorem inv_constant {f : ι → ℝ} (a : Quadratic F u δ f)
    (hu : ∀ᶠ i in F, |u i| ≤ 1) {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h₀ : ∀ᶠ i in F, b ≤ a.a₀.value i) (h₀' : 0 < a.a₀.limit)
    (h : ∀ᶠ i in F, b' ≤ f i) :
    (a.inv hu hb hb' h₀ h₀' h).a₀ = a.a₀.inv hb h₀ h₀' := rfl

public theorem positive {f : ι → ℝ} (a : Quadratic F u δ f) (hu : ∀ᶠ i in F, |u i| ≤ 1)
    (hut : Tendsto u F (𝓝 0)) {b : ℝ} (hb : 0 < b) (h : ∀ᶠ i in F, b ≤ a.a₀.value i) :
    ∀ᶠ i in F, b / 2 ≤ f i := by
  have ht := ((a.deviation hu).trans_tendsto hut).norm
  have hb₀ : ‖(0 : ℝ)‖ < b / 2 := by rw [norm_zero]; positivity
  filter_upwards [h, ht.eventually (gt_mem_nhds hb₀)] with i ha hd
  change ‖f i - a.a₀.value i‖ < b / 2 at hd
  rw [Real.norm_eq_abs, abs_lt] at hd
  linarith only [ha, hd.1]

public theorem inverse_error {x z a b : ι → ℝ}
    (hu : ∀ᶠ i in F, |u i| ≤ 1) (hx : x =O[F] u) (hz : z =O[F] u)
    (hb : b =O[F] (fun _ => (1 : ℝ))) {c : ℝ} (hc : 0 < c) (ha : ∀ᶠ i in F, c ≤ a i)
    (he : (fun i => z i - (a i * x i + b i * (x i)^2)) =O[F] (fun i => (u i)^3)) :
    (fun i => x i - (z i * (a i)⁻¹ - (b i * (a i)⁻¹) * (z i * (a i)⁻¹)^2)) =O[F]
      (fun i => (u i)^3) := by
  let ai (i : ι) := (a i)⁻¹
  let y (i : ι) := z i * ai i
  have hai : ai =O[F] (fun _ => (1 : ℝ)) := inv_bound_one hc ha
  have hby := (hb.mul hai).congr_right (fun _ => one_mul _)
  have hy : y =O[F] u := (hz.mul hai).congr_right (fun _ => mul_one _)
  have h₃ := (he.mul hai).congr_right (fun _ => mul_one _)
  have h₂ := (hby.mul (hx.pow 2)).congr_right (fun _ => one_mul _)
  have hd : (fun i => y i - x i) =O[F] (fun i => (u i)^2) := by
    refine ((h₃.trans (pow_bound hu (show 2 ≤ 3 by decide))).add h₂).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [ha] with i hi
    dsimp only [y, ai]
    field_simp [(hc.trans_le hi).ne']
    ring
  have hs := (hd.mul (hy.add hx)).congr_right (g₂ := fun i => (u i)^3) (fun _ => by ring)
  have ht := (hby.mul hs).congr_right (fun _ => one_mul _)
  refine (ht.sub h₃).congr' ?_ EventuallyEq.rfl
  filter_upwards [ha] with i hi
  dsimp only [y, ai]
  field_simp [(hc.trans_le hi).ne']
  ring

end Quadratic
end KPZ.Measurements
