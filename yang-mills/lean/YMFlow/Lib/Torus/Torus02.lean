module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.Partition.Finpartition
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Torus.Torus02

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Tail.Calc`
- `YMFlow.M2.Proofs.LaplaceAsymp.CumPart`
- `YMFlow.M1.Proofs.DerivNorm.Gauge`
- `YMFlow.M1.Proofs.DerivNorm.Shift`
- `YMFlow.M1.Proofs.KForm.Shift`
- `YMFlow.M1.Proofs.F2_2.Shift`
- `YMFlow.M1.Proofs.Fluctuation.Four`
- `YMFlow.M1.Proofs.Km.Dir`
- `YMFlow.M1.Proofs.Legendre.Fields`
- `YMFlow.M1.Proofs.Lift.L1`
- `YMFlow.M1.Proofs.Lift.Per`
- `YMFlow.M1.Proofs.Maxwell.Fourier`
- `YMFlow.M1.Proofs.DerivNorm.Part2`
- `YMFlow.M1.Proofs.DerivNorm.TorusChart`
- `YMFlow.M1.Proofs.Fluctuation.FourT`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {R : Type} [DecidableEq R]

theorem extendZero_smul_Tail (X : Finset (Link R)) (c : ℝ) (b : X → Lie N) :
    extendZero X (c • b) = c • extendZero X b := by
  funext e
  by_cases he : e ∈ X
  · simp [extendZero, he]
  · simp [extendZero, he]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Finset
open scoped Nat
variable {v r : ℕ}

/-- The fibre of `f` over `i`. -/
def fibSet (f : Fin v → Fin r) (i : Fin r) : Finset (Fin v) := univ.filter fun x => f x = i

theorem mem_fibSet {f : Fin v → Fin r} {i : Fin r} {x : Fin v} : x ∈ fibSet f i ↔ f x = i := by
  simp [fibSet]

/-- The partition of `Fin v` into the nonempty fibres of `f`. -/
def fibPart (f : Fin v → Fin r) : Finpartition (univ : Finset (Fin v)) :=
  Finpartition.ofExistsUnique ((univ.image (fibSet f)).filter fun S => S.Nonempty)
    (fun _ _ => subset_univ _)
    (fun a _ => by
      refine ⟨fibSet f (f a), ⟨mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ⟨a, mem_fibSet.2 rfl⟩⟩,
        mem_fibSet.2 rfl⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
      rw [mem_fibSet.1 hat])
    (by simp)

theorem fibPart_parts (f : Fin v → Fin r) :
    (fibPart f).parts = (univ.image (fibSet f)).filter fun S => S.Nonempty := rfl

theorem fibSet_injective {f : Fin v → Fin r} (hf : Function.Surjective f) :
    Function.Injective (fibSet f) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := hf i
  have : x ∈ fibSet f j := hij ▸ mem_fibSet.2 rfl
  exact mem_fibSet.1 this

theorem fibSet_nonempty {f : Fin v → Fin r} (hf : Function.Surjective f) (i : Fin r) :
    (fibSet f i).Nonempty := by
  obtain ⟨x, hx⟩ := hf i
  exact ⟨x, mem_fibSet.2 hx⟩

theorem card_fibPart {f : Fin v → Fin r} (hf : Function.Surjective f) : #(fibPart f).parts = r := by
  rw [fibPart_parts, filter_true_of_mem fun S hS => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    exact fibSet_nonempty hf i, card_image_of_injective _ (fibSet_injective hf), card_univ,
    Fintype.card_fin]

theorem mem_parts_fibSet {f : Fin v → Fin r} (hf : Function.Surjective f)
    {π : Finpartition (univ : Finset (Fin v))} (hπ : fibPart f = π) (i : Fin r) :
    fibSet f i ∈ π.parts := by
  rw [← hπ, fibPart_parts]
  exact mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), fibSet_nonempty hf i⟩

/-- The surjection of a numbering of the parts. -/
def surjOf {π : Finpartition (univ : Finset (Fin v))} (e : Fin r ≃ π.parts) : Fin v → Fin r :=
  fun x => e.symm ⟨π.part x, π.part_mem.2 (mem_univ x)⟩

theorem fibSet_surjOf {π : Finpartition (univ : Finset (Fin v))} (e : Fin r ≃ π.parts) (i : Fin r) :
    fibSet (surjOf e) i = (e i).1 := by
  ext x
  rw [mem_fibSet, surjOf, Equiv.symm_apply_eq]
  constructor
  · intro h
    rw [← h]
    exact π.mem_part (mem_univ x)
  · intro h
    exact Subtype.ext (π.part_eq_of_mem (e i).2 h)

theorem surjOf_surjective {π : Finpartition (univ : Finset (Fin v))} (e : Fin r ≃ π.parts) :
    Function.Surjective (surjOf e) := by
  intro i
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (e i).2
  refine ⟨x, ?_⟩
  rw [← mem_fibSet, fibSet_surjOf]
  exact hx

theorem fibPart_surjOf {π : Finpartition (univ : Finset (Fin v))} (e : Fin r ≃ π.parts) :
    fibPart (surjOf e) = π := by
  ext S
  rw [fibPart_parts, filter_true_of_mem fun S hS => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    exact fibSet_nonempty (surjOf_surjective e) i]
  simp only [mem_image, mem_univ, true_and, fibSet_surjOf]
  constructor
  · rintro ⟨i, rfl⟩; exact (e i).2
  · intro hS
    exact ⟨e.symm ⟨S, hS⟩, by simp⟩

theorem surjOf_injective {π : Finpartition (univ : Finset (Fin v))} :
    Function.Injective (surjOf (r := r) (π := π)) := by
  intro e e' h
  ext i : 2
  have h1 := fibSet_surjOf e i
  rw [h] at h1
  rw [← h1, fibSet_surjOf]

theorem exists_surjOf {f : Fin v → Fin r} (hf : Function.Surjective f)
    {π : Finpartition (univ : Finset (Fin v))} (hπ : fibPart f = π) :
    ∃ e : Fin r ≃ π.parts, surjOf e = f := by
  have hbij : Function.Bijective fun i : Fin r => (⟨fibSet f i, mem_parts_fibSet hf hπ i⟩ : π.parts) := by
    refine ⟨fun i j h => fibSet_injective hf (congrArg Subtype.val h), ?_⟩
    rintro ⟨S, hS⟩
    rw [← hπ, fibPart_parts] at hS
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 hS).1
    exact ⟨i, rfl⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  funext x
  rw [surjOf, Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  simp only [Equiv.ofBijective_apply]
  exact (π.part_eq_of_mem (mem_parts_fibSet hf hπ (f x)) (mem_fibSet.2 rfl))

/-- The surjections onto `Fin r` with the partition `π`. -/
theorem sum_surj_fibPart (π : Finpartition (univ : Finset (Fin v))) (ϕ : Finset (Fin v) → ℝ) :
    ∑ f ∈ univ.filter (fun f : Fin v → Fin r => Function.Surjective f ∧ fibPart f = π),
      ∏ i, ϕ (fibSet f i) = if #π.parts = r then (r ! : ℝ) * ∏ S ∈ π.parts, ϕ S else 0 := by
  split_ifs with hr
  · have himage : univ.filter (fun f : Fin v → Fin r => Function.Surjective f ∧ fibPart f = π) =
        (univ : Finset (Fin r ≃ π.parts)).image surjOf := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hf, hπ⟩; exact exists_surjOf hf hπ
      · rintro ⟨e, rfl⟩; exact ⟨surjOf_surjective e, fibPart_surjOf e⟩
    rw [himage, sum_image fun e _ e' _ h => surjOf_injective h]
    have hterm : ∀ e : Fin r ≃ π.parts, ∏ i, ϕ (fibSet (surjOf e) i) = ∏ S ∈ π.parts, ϕ S := by
      intro e
      simp only [fibSet_surjOf]
      rw [← prod_coe_sort π.parts]
      exact e.prod_comp (fun S : π.parts => ϕ S.1)
    rw [sum_congr rfl fun e _ => hterm e, sum_const, card_univ, nsmul_eq_mul]
    have he : Fin r ≃ π.parts := (Fintype.equivFinOfCardEq (by simp [hr])).symm
    rw [Fintype.card_equiv he, Fintype.card_fin]
  · refine sum_eq_zero fun f hf => ?_
    obtain ⟨hs, hπ⟩ := (mem_filter.1 hf).2
    exact absurd (hπ ▸ card_fibPart hs) hr

/-- The surjections onto `Fin r`, grouped by their partitions. -/
theorem sum_surj (ϕ : Finset (Fin v) → ℝ) :
    ∑ f ∈ univ.filter (fun f : Fin v → Fin r => Function.Surjective f), ∏ i, ϕ (fibSet f i) =
      ∑ π : Finpartition (univ : Finset (Fin v)),
        if #π.parts = r then (r ! : ℝ) * ∏ S ∈ π.parts, ϕ S else 0 := by
  rw [← sum_fiberwise (univ.filter (fun f : Fin v → Fin r => Function.Surjective f)) fibPart]
  refine sum_congr rfl fun π _ => ?_
  rw [filter_filter]
  exact sum_surj_fibPart π ϕ

/-- **The cumulant weights as a sum over surjections.** -/
theorem partition_sum_eq_surj (hv : 1 ≤ v) (ϕ : Finset (Fin v) → ℝ) :
    ∑ π : Finpartition (univ : Finset (Fin v)),
      ((#π.parts - 1)! : ℝ) * (-1) ^ (#π.parts - 1) * ∏ S ∈ π.parts, ϕ S =
    ∑ r ∈ Icc 1 v, ((-1) ^ (r - 1) / r) *
      ∑ f ∈ univ.filter (fun f : Fin v → Fin r => Function.Surjective f), ∏ i, ϕ (fibSet f i) := by
  simp only [sum_surj, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have h1 : 1 ≤ #π.parts := by
    have : (univ : Finset (Fin v)) ≠ ⊥ := by
      rw [Finset.bot_eq_empty, ← nonempty_iff_ne_empty]
      exact ⟨⟨0, hv⟩, mem_univ _⟩
    exact card_pos.2 (π.parts_nonempty this)
  have h2 : #π.parts ≤ v := by
    have := π.card_parts_le_card
    simpa using this
  rw [sum_eq_single_of_mem (#π.parts) (mem_Icc.2 ⟨h1, h2⟩) fun r _ hr => by
    rw [if_neg (Ne.symm hr), mul_zero]]
  rw [if_pos rfl]
  obtain ⟨m, hm⟩ : ∃ m, #π.parts = m + 1 := ⟨#π.parts - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff this]
  ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ}

/-- `Ad_V` as a real linear map. -/
def adLin (V : SU N) : Lie N →ₗ[ℝ] Lie N where
  toFun := adSU V
  map_add' X Y := by
    apply Subtype.ext
    change (V : Matrix (Fin N) (Fin N) ℂ) * (X.mat + Y.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) =
      (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) +
      (V : Matrix (Fin N) (Fin N) ℂ) * Y.mat * star (V : Matrix (Fin N) (Fin N) ℂ)
    rw [mul_add, add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change (V : Matrix (Fin N) (Fin N) ℂ) * (c • X.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) =
      c • ((V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ))
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- `Ad_V` on the variables `X → 𝔰𝔲(N)`. -/
def adPi (V : SU N) (X : Finset (Link ℤ)) : (X → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun e => (adLin V).comp (LinearMap.proj e))

theorem adPi_apply (V : SU N) (X : Finset (Link ℤ)) (b : X → Lie N) (e : X) :
    adPi V X b e = adSU V (b e) := rfl

theorem extendZero_adPi (V : SU N) (X : Finset (Link ℤ)) (b : X → Lie N) :
    extendZero X (adPi V X b) = fun e => adSU V (extendZero X b e) := by
  funext e
  by_cases he : e ∈ X
  · simp [extendZero, he, adPi_apply]
  · simp [extendZero, he, YMFlow.Lib.SUChart.adSU_zero]

theorem chart_adPi (f : Field ℤ (SU N) → ℝ) (hf : GaugeInv f) (V : SU N) (X : Finset (Link ℤ))
    (b : X → Lie N) : chart f X 1 (adPi V X b) = chart f X 1 b := by
  have h : gaugeAct (fun _ => V) (expMul (extendZero X b) 1) = expMul (extendZero X (adPi V X b)) 1 := by
    funext e
    simp only [gaugeAct, expMul, extendZero_adPi, Pi.one_apply, mul_one, YMFlow.Lib.SUChart.expSU_adSU]
  unfold chart
  rw [← h]
  exact hf _ _

/-- A gauge invariant function has a vanishing first derivative at the flat field. -/
theorem fderiv_chart_eq_zero (hC : _root_.YMFlow.Commutant.Stmt N) (f : Field ℤ (SU N) → ℝ)
    (hf : GaugeInv f) (X : Finset (Link ℤ)) (hd : DifferentiableAt ℝ (chart f X 1) 0) :
    fderiv ℝ (chart f X 1) 0 = 0 := by
  set D := fderiv ℝ (chart f X 1) 0 with hD
  have hcomp : ∀ V : SU N, D.comp (adPi V X) = D := by
    intro V
    have h1 : HasFDerivAt (chart f X 1 ∘ adPi V X) (D.comp (adPi V X)) 0 := by
      have h0 : HasFDerivAt (chart f X 1) D ((adPi V X) 0) := by
        rw [map_zero]; exact hd.hasFDerivAt
      exact h0.comp 0 (adPi V X).hasFDerivAt
    have h2 : chart f X 1 ∘ adPi V X = chart f X 1 := funext (chart_adPi f hf V X)
    rw [h2] at h1
    exact h1.unique hd.hasFDerivAt
  have hsingle : ∀ (e : X) (V : SU N) (Z : Lie N),
      D (Pi.single e (adSU V Z)) = D (Pi.single e Z) := by
    intro e V Z
    have h1 : adPi V X (Pi.single e Z) = Pi.single e (adSU V Z) := by
      funext e'
      exact Pi.apply_single (fun _ => adSU V) (fun _ => YMFlow.Lib.SUChart.adSU_zero V) e Z e'
    rw [← h1]
    have h3 := DFunLike.congr_fun (hcomp V) (Pi.single e Z)
    rwa [ContinuousLinearMap.comp_apply] at h3
  have hzero : ∀ e : X, ∀ Z : Lie N, D (Pi.single e Z) = 0 := by
    intro e Z
    let ψ : Lie N →ₗ[ℝ] ℝ := (D : (X → Lie N) →ₗ[ℝ] ℝ).comp (LinearMap.single ℝ (fun _ : X => Lie N) e)
    have hψ : ψ = 0 := hC.2.2.2 ψ fun V Z => hsingle e V Z
    exact LinearMap.congr_fun hψ Z
  ext b
  have hb : b = ∑ e : X, Pi.single e (b e) := (Finset.univ_sum_single b).symm
  rw [hb, map_sum]
  simp [hzero]

/-- Composition with a bijection of the index sets, an isometry of the sup norms. -/
def piIso {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β) :
    (β → Lie N) ≃ₗᵢ[ℝ] (α → Lie N) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ (Lie N) σ
  norm_map' b := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      exact norm_le_pi_norm b (σ i)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have := norm_le_pi_norm (fun i => b (σ i)) (σ.symm j)
      change ‖b j‖ ≤ ‖fun i => b (σ i)‖
      simpa using this

theorem piIso_apply {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β) (b : β → Lie N) (i : α) :
    piIso σ b i = b (σ i) := rfl

/-- The bijection `X → X + x`. -/
def shiftEquiv (x : Pt ℤ) (X : Finset (Link ℤ)) : X ≃ shiftLinks x X :=
  Equiv.ofBijective
    (fun e => ⟨(e.1.1 + x, e.1.2), Finset.mem_image.2 ⟨e.1, e.2, rfl⟩⟩)
    ⟨fun e e' h => by
      have h1 := congrArg Subtype.val h
      simp only [Prod.mk.injEq, add_left_inj] at h1
      exact Subtype.ext (Prod.ext h1.1 h1.2),
     fun y => by
      obtain ⟨e, he, hy⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨e, he⟩, Subtype.ext hy⟩⟩

/-- `translate` commutes with `expMul`. -/
theorem translate_expMul (x : Pt ℤ) (A : Field ℤ (Lie N)) (U : Field ℤ (SU N)) :
    translate x (expMul A U) = expMul (translate x A) (translate x U) := rfl

theorem extendZero_shift (x : Pt ℤ) (X : Finset (Link ℤ)) (b : shiftLinks x X → Lie N) :
    translate x (extendZero (shiftLinks x X) b) = extendZero X (piIso (shiftEquiv x X) b) := by
  funext e
  by_cases he : e ∈ X
  · have : ((e.1 + x, e.2) : Link ℤ) ∈ shiftLinks x X :=
      Finset.mem_image.2 ⟨e, he, rfl⟩
    simp only [translate, extendZero, this, he, dite_true, piIso_apply]
    rfl
  · have : ((e.1 + x, e.2) : Link ℤ) ∉ shiftLinks x X := by
      intro h
      obtain ⟨e', he', h'⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq, add_left_inj] at h'
      exact he (by rwa [Prod.ext h'.1 h'.2] at he')
    simp [translate, extendZero, this, he]

/-- The chart of `f ∘ θ_x` on `X + x` is the chart of `f` composed with the isometry. -/
theorem chart_shift_DerivNorm (f : Field ℤ (SU N) → ℝ) (x : Pt ℤ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) :
    chart (fun V => f (translate x V)) (shiftLinks x X) U =
      chart f X (translate x U) ∘ piIso (shiftEquiv x X) := by
  funext b
  simp only [chart, Function.comp_apply, translate_expMul, extendZero_shift]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ}

theorem isCk_shift {k : WithTop ℕ∞} {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hf : IsCk k f Y) (x : Pt ℤ) : IsCk k (fun V => f (translate x V)) (shiftLinks x Y) := by
  intro U
  rw [YMFlow.Lib.Torus.chart_shift_DerivNorm]
  have h := hf (translate x U)
  have h0 : (piIso (N := N) (shiftEquiv x Y)) (0 : shiftLinks x Y → Lie N) = 0 := map_zero _
  have h' : ContDiffAt ℝ k (chart f Y (translate x U)) (piIso (shiftEquiv x Y) 0) := by
    rw [h0]; exact h
  exact h'.comp 0 (piIso (shiftEquiv x Y)).contDiff.contDiffAt

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ}

/-- The derivatives of `f ∘ θ_x` have the norms of those of `f`. -/
theorem norm_derivX_shift (f : Field ℤ (SU N) → ℝ) (x : Pt ℤ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) (j : ℕ) :
    ‖derivX (fun V => f (translate x V)) (shiftLinks x X) U j‖ =
      ‖derivX f X (translate x U) j‖ := by
  unfold derivX
  rw [YMFlow.Lib.Torus.chart_shift_DerivNorm]
  have h := (piIso (N := N) (shiftEquiv x X)).norm_iteratedFDeriv_comp_right
    (chart f X (translate x U)) 0 j
  rw [h]
  simp

/-- A coefficient of `derivForm` is at most the norm of the derivative. -/
theorem norm_derivForm_le (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) : ‖derivForm G Y l es‖ ≤ ‖derivX G Y 1 l‖ := by
  unfold derivForm
  split_ifs with h
  · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∀ i, ‖ContinuousLinearMap.single ℝ (fun _ : Y => Lie N) (⟨es i, h i⟩ : Y)‖ ≤ 1 := by
      intro i
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => ?_
      have h0 : ContinuousLinearMap.single ℝ (fun _ : Y => Lie N) (⟨es i, h i⟩ : Y) Z =
          Pi.single (M := fun _ : Y => Lie N) (⟨es i, h i⟩ : Y) Z := rfl
      rw [h0, Pi.norm_single, one_mul]
    have h2 : (∏ i, ‖ContinuousLinearMap.single ℝ (fun _ : Y => Lie N) (⟨es i, h i⟩ : Y)‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun i _ => h1 i)
    calc _ ≤ ‖derivX G Y 1 l‖ * 1 := mul_le_mul_of_nonneg_left h2 (ContinuousMultilinearMap.opNorm_nonneg _)
      _ = _ := mul_one _
  · rw [ContinuousMultilinearMap.opNorm_zero]
    exact ContinuousMultilinearMap.opNorm_nonneg _

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Set Function Complex

theorem shiftProof : Facts.Holo.ShiftStmt := by
  intro c f hc hf hper a ha
  have key : ∀ S : Finset (Fin 4), ∫ k in kbox, f (YMFlow.Lib.Misc.cvec k a) =
      ∫ k in kbox, f (YMFlow.Lib.Misc.cvec k (fun i => if i ∈ S then 0 else a i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [ih]
      have hb : ∀ i, |(if i ∈ S then (0 : ℝ) else a i)| < c := by
        intro i; split_ifs
        · simpa using hc
        · exact ha i
      have := YMFlow.Lib.Misc.shift_one hc hf hper (fun i => if i ∈ S then 0 else a i) hb j (hb j)
      rw [update_eq_self] at this
      rw [this]
      congr 2
      ext k
      congr 1
      ext i
      by_cases hij : i = j
      · subst hij; simp [YMFlow.Lib.Misc.cvec]
      · simp [YMFlow.Lib.Misc.cvec, hij]
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  convert this using 1
  · rfl
  · congr 1; ext k; congr 1; ext i; simp [YMFlow.Lib.Misc.cvec]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

theorem ewave_mul_star (k : Dir → ℝ) (x : Pt ℤ) : ewave k x * star (ewave k x) = 1 := by
  rw [YMFlow.Lib.SUChart.star_ewave, ← ewave_add, add_neg_cancel, YMFlow.Lib.OneStep.ewave_zero]

theorem dirichletAvg_eq (ℓ : ℕ) (u : ℂ) :
    dirichletAvg ℓ u = (ℓ : ℂ)⁻¹ * ∑ n ∈ Ic ℓ, Complex.exp (Complex.I * (n : ℂ) * u) := rfl

theorem exp_int_period (n q : ℤ) (u : ℂ) :
    Complex.exp (Complex.I * (n : ℂ) * (u + 2 * Real.pi * q)) = Complex.exp (Complex.I * (n : ℂ) * u) := by
  have : Complex.I * (n : ℂ) * (u + 2 * Real.pi * q) =
      Complex.I * (n : ℂ) * u + ((n * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem dirichletAvg_mul {b ℓ : ℕ} (hb : Odd b) (hℓ : Odd ℓ) (u : ℂ) :
    dirichletAvg b ((ℓ : ℂ) * u) * dirichletAvg ℓ u = dirichletAvg (ℓ * b) u := by
  rw [dirichletAvg_eq, dirichletAvg_eq, dirichletAvg_eq]
  have h := sum_Ic_mul hℓ hb (fun s : ℤ => Complex.exp (Complex.I * (s : ℂ) * u))
  rw [← h]
  push_cast
  rw [mul_inv, mul_mul_mul_comm, Finset.sum_mul_sum, mul_comm ((b : ℂ)⁻¹) ((ℓ : ℂ)⁻¹)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Complex.exp_add]
  congr 1
  ring

/-- `D_ℓ(κ)` is real for real `κ`. -/
theorem dirichletAvg_conj (ℓ : ℕ) (κ : ℝ) :
    starRingEnd ℂ (dirichletAvg ℓ (κ : ℂ)) = dirichletAvg ℓ (κ : ℂ) := by
  rw [dirichletAvg_eq, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  have hsym : ∀ n ∈ Ic ℓ, -n ∈ Ic ℓ := fun n hn => by
    unfold Ic at hn ⊢
    rw [Finset.mem_Icc] at hn ⊢
    omega
  refine Finset.sum_nbij' (fun n => -n) (fun n => -n) (fun n hn => hsym n hn)
    (fun n hn => hsym n hn) (fun n _ => neg_neg n) (fun n _ => neg_neg n) fun n _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  push_cast
  ring

/-- The geometric sum: `Σ_{n<ℓ} e^{inκ} = e^{ihκ} ℓ D_ℓ(κ)` for `ℓ = 2h+1`. -/
theorem sum_range_eq (h : ℕ) (κ : ℂ) :
    ∑ n ∈ Finset.range (2 * h + 1), Complex.exp (Complex.I * (n : ℂ) * κ) =
      Complex.exp (Complex.I * (h : ℂ) * κ) * ((2 * h + 1 : ℕ) : ℂ) * dirichletAvg (2 * h + 1) κ := by
  have hne : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [dirichletAvg_eq, mul_assoc, ← mul_assoc ((2 * h + 1 : ℕ) : ℂ), mul_inv_cancel₀ hne,
    one_mul, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun m : ℤ => (m + h).toNat) (fun n : ℕ => (n : ℤ) - h) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Ic rfl] at hm
    rw [Finset.mem_range]; omega
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [mem_Ic rfl]; omega
  · intro m hm
    rw [mem_Ic rfl] at hm
    omega
  · intro n hn
    rw [Finset.mem_range] at hn
    omega
  · intro m hm
    rw [mem_Ic rfl] at hm
    rw [← Complex.exp_add]
    congr 1
    have : (((m + h).toNat : ℕ) : ℂ) = (m : ℂ) + h := by
      have : (((m + h).toNat : ℕ) : ℤ) = m + h := by omega
      exact_mod_cast this
    rw [this]; ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Matrix
open scoped ComplexConjugate
open YMFlow

theorem summable_link_of_fiber (g : Link ℤ → ℝ) (hg : ∀ e, 0 ≤ g e)
    (h : ∀ i, Summable fun x : Pt ℤ => g (x, i)) : Summable g := by
  rw [summable_prod_of_nonneg (f := g) hg]
  refine ⟨fun x => (hasSum_fintype fun i : Dir => g (x, i)).summable, ?_⟩
  simp only [tsum_fintype]
  exact summable_sum fun i _ => h i

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Filter
open scoped ENNReal NNReal

theorem fourierField_sub (A A' : Field ℤ ℝ) (hA : Summable fun e => |A e|)
    (hA' : Summable fun e => |A' e|) (k : Dir → ℝ) :
    fourierField (A - A') k = fourierField A k - fourierField A' k := by
  funext i
  unfold fourierField
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  have h1 : Summable fun x : Pt ℤ => (A (x, i) : ℂ) * star (ewave k x) :=
    Summable.of_norm_bounded ((YMFlow.Lib.Series.summable_dir (A := A) hA i)) fun x => by simp [norm_ewave]
  have h2 : Summable fun x : Pt ℤ => (A' (x, i) : ℂ) * star (ewave k x) :=
    Summable.of_norm_bounded ((YMFlow.Lib.Series.summable_dir (A := A') hA' i)) fun x => by simp [norm_ewave]
  exact Summable.tsum_sub h1 h2

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

/-- The translate `k + 2πz`. -/
def shiftK (k : Dir → ℝ) (z : Pt ℤ) : Dir → ℝ := fun a => k a + 2 * Real.pi * (z a : ℝ)

theorem exp_add_int (w : ℂ) (n : ℤ) : Complex.exp (w + (n : ℂ) * (2 * Real.pi * Complex.I)) =
    Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ewave_shift (k : Dir → ℝ) (z x : Pt ℤ) : ewave (shiftK k z) x = ewave k x := by
  unfold ewave kdot shiftK
  have : ∀ a : Dir, (k a + 2 * Real.pi * (z a : ℝ)) * (x a : ℝ) =
      k a * (x a : ℝ) + 2 * Real.pi * ((z a * x a : ℤ) : ℝ) := fun a => by push_cast; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ a : Dir, ((z a * x a : ℤ) : ℝ) = ((∑ a : Dir, z a * x a : ℤ) : ℝ) := by push_cast; rfl
  rw [h2]
  have := exp_add_int ((∑ a, k a * (x a : ℝ) : ℝ) * Complex.I) (∑ a : Dir, z a * x a)
  rw [← this]
  congr 1
  push_cast
  ring

theorem hvec_shift (k : Dir → ℝ) (z : Pt ℤ) : hvec (shiftK k z) = hvec k := by
  funext i
  unfold hvec shiftK
  have := exp_add_int (Complex.I * (k i : ℂ)) (z i)
  rw [← this]
  congr 2
  push_cast
  ring

theorem hvec_zero : hvec (0 : Dir → ℝ) = 0 := by
  funext i
  simp [hvec]

theorem piK_shift (k : Dir → ℝ) (z : Pt ℤ) : piK (shiftK k z) = piK k := by
  unfold piK; rw [hvec_shift]

theorem symbolK_shift (K : Kern) (k : Dir → ℝ) (z : Pt ℤ) :
    K.symbolK (shiftK k z) = K.symbolK k := by
  ext i i'
  unfold Kern.symbolK
  simp only [Matrix.of_apply]
  refine tsum_congr fun w => ?_
  congr 1
  have e : ∑ a : Dir, ((shiftK k z a : ℝ) : ℂ) * (w a : ℂ) =
      ∑ a : Dir, (k a : ℂ) * (w a : ℂ) + (∑ a : Dir, (z a : ℂ) * (w a : ℂ)) * (2 * Real.pi) := by
    unfold shiftK
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  have := exp_add_int (Complex.I * ∑ a : Dir, (k a : ℂ) * (w a : ℂ)) (∑ a : Dir, z a * w a)
  rw [← this]
  congr 1
  push_cast
  ring

theorem transInv_shift (K : Kern) (k : Dir → ℝ) (z : Pt ℤ) :
    K.transInv (shiftK k z) = K.transInv k := by
  unfold Kern.transInv; rw [symbolK_shift, hvec_shift]

theorem fourierField_shift (A : Field ℤ ℝ) (k : Dir → ℝ) (z : Pt ℤ) :
    fourierField A (shiftK k z) = fourierField A k := by
  funext i
  unfold fourierField
  simp only [ewave_shift]

/-- Every real momentum is a translate by `2πz` of a point of `[-π,π]⁴`. -/
theorem exists_shift (q : Dir → ℝ) : ∃ q' ∈ kbox, ∃ z : Pt ℤ, q = shiftK q' z := by
  refine ⟨fun a => q a - 2 * Real.pi * (⌊q a / (2 * Real.pi) + 1 / 2⌋ : ℝ), ?_,
    fun a => ⌊q a / (2 * Real.pi) + 1 / 2⌋, ?_⟩
  · have hpi := Real.pi_pos
    constructor <;> intro a
    · have h1 := Int.floor_le (q a / (2 * Real.pi) + 1 / 2)
      have hq : q a = (q a / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
      have h2 : 0 ≤ 2 * Real.pi * (q a / (2 * Real.pi) + 1 / 2 - (⌊q a / (2 * Real.pi) + 1 / 2⌋ : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      simp only
      nlinarith
    · have h1 := Int.lt_floor_add_one (q a / (2 * Real.pi) + 1 / 2)
      have hq : q a = (q a / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
      have h2 : 0 ≤ 2 * Real.pi * ((⌊q a / (2 * Real.pi) + 1 / 2⌋ : ℝ) + 1 -
          (q a / (2 * Real.pi) + 1 / 2)) := mul_nonneg (by positivity) (by linarith)
      simp only
      nlinarith
  · funext a
    simp [shiftK]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Matrix
open scoped ComplexConjugate
open YMFlow

theorem mem_plaqAround_iff (p : Plaq ℤ) (e : Link ℤ) :
    p ∈ plaqAround {e} ↔ ∃ s, p.links s = e := by
  unfold plaqAround
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, exists_eq_left]
  constructor
  · rintro ⟨_, s, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨?_, s, hs⟩
    subst hs
    obtain ⟨x, ij⟩ := p
    fin_cases s
    · exact ⟨(0, ij), by simp [Plaq.links]⟩
    · exact ⟨(1, ij), by simp [Plaq.links]⟩
    · exact ⟨(2, ij), by simp [Plaq.links]⟩
    · exact ⟨(0, ij), by simp [Plaq.links]⟩

theorem curl_eq_sum (A : Field ℤ ℝ) (p : Plaq ℤ) :
    curl A p = ∑ s : Fin 4, plaqSign s * A (p.links s) := by
  rw [Fin.sum_univ_four]
  simp [curl, plaqSign, Plaq.links]
  ring

/-- `curl* 1_p = Σ_s ±1_{p_s}`. -/
theorem curlTest_apply (p : Plaq ℤ) (e : Link ℤ) :
    curlTest p e = ∑ s : Fin 4, if p.links s = e then plaqSign s else 0 := by
  unfold curlTest curlStar
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases hp : p ∈ plaqAround {e}
  · rw [if_pos hp, curl_eq_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold unitField
    rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [if_neg hp]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]
    exact fun h => hp ((mem_plaqAround_iff p e).2 ⟨s, h⟩)

/-- The Fourier transform of `curl* 1_p`. -/
theorem fourierField_curlTest (p : Plaq ℤ) (k : Dir → ℝ) :
    fourierField (curlTest p) k =
      ∑ s : Fin 4, ((plaqSign s : ℂ) * star (ewave k (p.links s).1)) • Pi.single (p.links s).2 1 := by
  funext i
  unfold fourierField
  simp only [curlTest_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have h : ∀ s : Fin 4, (fun y : Pt ℤ =>
      ((if p.links s = (y, i) then plaqSign s else 0 : ℝ) : ℂ) * star (ewave k y)) =
      fun y => if y = (p.links s).1 then
        (if i = (p.links s).2 then (plaqSign s : ℂ) * star (ewave k (p.links s).1) else 0)
        else 0 := by
    intro s
    funext y
    by_cases hy : y = (p.links s).1 <;> by_cases hi : i = (p.links s).2
    · subst hy hi; simp
    · rw [if_pos hy, if_neg hi, if_neg]
      · simp
      · intro h; exact hi (congrArg Prod.snd h).symm
    · rw [if_neg hy, if_neg]
      · simp
      · intro h; exact hy (congrArg Prod.fst h).symm
    · rw [if_neg hy, if_neg]
      · simp
      · intro h; exact hy (congrArg Prod.fst h).symm
  have hsum : ∀ y : Pt ℤ, ((∑ s : Fin 4, if p.links s = (y, i) then plaqSign s else 0 : ℝ) : ℂ) *
      star (ewave k y) = ∑ s : Fin 4,
        ((if p.links s = (y, i) then plaqSign s else 0 : ℝ) : ℂ) * star (ewave k y) := by
    intro y
    rw [Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hsum]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [h s, tsum_ite_eq]
    split_ifs <;> simp
  · intro s _
    rw [h s]
    exact (hasSum_ite_eq _ _).summable

lemma dot_single (C : Matrix Dir Dir ℂ) (a b : ℂ) (i j : Dir) :
    star (a • Pi.single i (1 : ℂ)) ⬝ᵥ (C *ᵥ (b • Pi.single j (1 : ℂ))) = star a * b * C i j := by
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h : ∀ x, star (if x = i then a else 0) = if x = i then star a else 0 := fun x => by
    split_ifs <;> simp
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The integrand of the pairing of two curl test fields. -/
theorem star_fourier_dot (C : Matrix Dir Dir ℂ) (p p' : Plaq ℤ) (k : Dir → ℝ) :
    star (fourierField (curlTest p) k) ⬝ᵥ (C *ᵥ fourierField (curlTest p') k) =
      ∑ s : Fin 4, ∑ s' : Fin 4, ((plaqSign s * plaqSign s' : ℝ) : ℂ) *
        (ewave k (p.links s).1 * star (ewave k (p'.links s').1) *
          C (p.links s).2 (p'.links s').2) := by
  rw [fourierField_curlTest, fourierField_curlTest, star_sum, mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [dot_single]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  push_cast
  ring

lemma integrable_term (C : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hC : ∀ i j, IntegrableOn (fun k => C k i j) kbox) (x x' : Pt ℤ) (i j : Dir) (a : ℝ) :
    Integrable (fun k => (a : ℂ) * (ewave k x * star (ewave k x') * C k i j))
      (volume.restrict kbox) := by
  refine Integrable.const_mul ?_ _
  refine (hC i j).bdd_mul (c := 1) ?_ ?_
  · exact ((continuous_ewave x).mul (continuous_ewave x').star).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul, norm_star, norm_ewave, norm_ewave, one_mul]

/-- **Step 1**: the covariance is the Fourier pairing. -/
theorem curlCov_eq_fourierPair (C : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hC : ∀ i j, IntegrableOn (fun k => C k i j) kbox) (p p' : Plaq ℤ) :
    curlCov (covKernel C) p p' = fourierPair C (curlTest p) (curlTest p') := by
  unfold fourierPair
  simp_rw [star_fourier_dot]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ =>
    integrable_term C hC _ _ _ _ _]
  simp_rw [integral_finsetSum _ fun s' _ => integrable_term C hC _ _ _ _ _]
  simp_rw [integral_const_mul, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  unfold curlCov covKernel
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- `v = (-conj h₁, conj h₀, 0, 0)`. -/
def vS (k : Dir → ℝ) : Dir → ℂ := fun i =>
  if i = 0 then -star (hvec k 1) else if i = 1 then star (hvec k 0) else 0

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ}

theorem derivX_one_eq_zero (hC : _root_.YMFlow.Commutant.Stmt N) (f : Field ℤ (SU N) → ℝ)
    (hf : GaugeInv f) (X : Finset (Link ℤ)) (hCk : IsCk 1 f X) : derivX f X 1 1 = 0 := by
  have hd : DifferentiableAt ℝ (chart f X 1) 0 := (hCk 1).differentiableAt one_ne_zero
  have h0 := fderiv_chart_eq_zero hC f hf X hd
  have h1 : ‖derivX f X 1 1‖ = 0 := by
    unfold derivX
    rw [norm_iteratedFDeriv_one, h0, norm_zero]
  exact ContinuousMultilinearMap.opNorm_zero_iff.1 h1

theorem derivX_shift_one_eq_zero (hC : _root_.YMFlow.Commutant.Stmt N) (f : Field ℤ (SU N) → ℝ)
    (hf : GaugeInv f) (X : Finset (Link ℤ)) (hCk : IsCk 1 f X) (x : Pt ℤ) :
    derivX (fun V => f (translate x V)) (shiftLinks x X) 1 1 = 0 := by
  have h1 := norm_derivX_shift f x X 1 1
  have h2 : translate x (1 : Field ℤ (SU N)) = 1 := rfl
  rw [h2, derivX_one_eq_zero hC f hf X hCk,
    ContinuousMultilinearMap.opNorm_zero] at h1
  exact ContinuousMultilinearMap.opNorm_zero_iff.1 h1

theorem derivForm_one_eq_zero (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (h : derivX G Y 1 1 = 0) (es : Fin 1 → Link ℤ) : derivForm G Y 1 es = 0 := by
  unfold derivForm
  split_ifs
  · rw [h]
    ext m
    simp
  · rfl

theorem coverForm_one_eq_zero (hC : _root_.YMFlow.Commutant.Stmt N)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (hCk : ∀ X, IsCk 1 (a X) X)
    (hg : ∀ X, GaugeInv (a X)) : coverForm a 1 le_rfl = 0 := by
  funext es
  unfold coverForm
  have : ∀ t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 1 es = 0 := fun t =>
    derivForm_one_eq_zero _ _ (derivX_shift_one_eq_zero hC (a t.2) (hg t.2) t.2 (hCk t.2) t.1) es
  simp only [this, tsum_zero]
  rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

/-- The variables of the chart of the torus. -/
abbrev TV (L : ℕ+) (N : ℕ) : Type := ↥(Finset.univ : Finset (Link (Torus L))) → Lie N

/-- The coordinates `b ↦ (b_{τ(e)})_{e ∈ X}`. -/
def Psi (L : ℕ+) (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    TV L N →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun e : X =>
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ↥(Finset.univ : Finset (Link (Torus L))) => Lie N)
      ⟨YMFlow.Lib.SUChart.tau L x e, Finset.mem_univ _⟩

theorem Psi_apply (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (b : TV L N) (e : X) :
    Psi L x X b e = b ⟨YMFlow.Lib.SUChart.tau L x e, Finset.mem_univ _⟩ := rfl

theorem norm_Psi_le (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (b : TV L N) : ‖Psi L x X b‖ ≤ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  rw [Psi_apply]
  exact norm_le_pi_norm b _

theorem W_expMul (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (b : TV L N) (U : Field (Torus L) (SU N))
    (e : Link ℤ) (he : e ∈ X) :
    YMFlow.Lib.SUChart.W_DerivNorm L x (expMul (extendZero Finset.univ b) U) e = expMul (extendZero X (Psi L x X b)) (YMFlow.Lib.SUChart.W_DerivNorm L x U) e := by
  simp only [YMFlow.Lib.SUChart.W_apply, expMul, extendZero, he, dite_true, Finset.mem_univ]
  rfl

/-- The summand of `torusSum`, as a function of the field of the torus. -/
def summand (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) (U : Field (Torus L) (SU N)) : ℝ :=
  a X (YMFlow.Lib.SUChart.W_DerivNorm L x U)

theorem chart_summand (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    chart (summand a L x X) Finset.univ U = chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x U) ∘ Psi L x X := by
  funext b
  simp only [chart, Function.comp_apply, summand]
  exact hdep _ _ fun e he => W_expMul x X b U e he

theorem abs_summand_le (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) (h : cNorm (a X) X 1 ≠ ⊤) :
    |summand a L x X U| ≤ (cNorm (a X) X 1).toReal :=
  YMFlow.Lib.SUChart.abs_le_cNorm (a X) X _ h

/-- The summand has the derivative `0` at the flat field. -/
theorem hasFDerivAt_summand (hC : _root_.YMFlow.Commutant.Stmt N)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (hCk : IsCk 1 (a X) X) (hg : GaugeInv (a X))
    (x : Pt (Torus L)) :
    HasFDerivAt (chart (summand a L x X) Finset.univ 1)
      (0 : TV L N →L[ℝ] ℝ) 0 := by
  have hd : DifferentiableAt ℝ (chart (a X) X 1) 0 := (hCk 1).differentiableAt one_ne_zero
  have h0 := fderiv_chart_eq_zero hC (a X) hg X hd
  have h1 : HasFDerivAt (chart (a X) X 1) (0 : (X → Lie N) →L[ℝ] ℝ) (Psi L x X 0) := by
    rw [map_zero, ← h0]
    exact hd.hasFDerivAt
  have h2 := h1.comp (0 : TV L N)
    (Psi L x X).hasFDerivAt
  have h3 : chart (summand a L x X) Finset.univ 1 = chart (a X) X 1 ∘ Psi L x X :=
    chart_summand a X hdep x 1
  rw [h3]
  simpa using h2

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

theorem Tpow_one (b r : ℕ) : Tpow b r 1 = Tker b r := by
  funext f e
  simp only [Tpow, Kern.comp, Kern.idK]
  rw [tsum_eq_single e]
  · simp
  · intro g hg; simp [hg]

end YMFlow.Lib.Torus
