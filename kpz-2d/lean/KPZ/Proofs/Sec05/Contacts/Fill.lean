module

public import KPZ.Proofs.Sec05.Contacts.Comparison
import KPZ.Proofs.Sec05.Contacts.GaussianBarrier
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Filling the two omitted disks

The sum of two Gaussian barriers and the quadratic lateral barrier produce
the comparison in the proof of Lemma 5.7. All computations use planar slices.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

private noncomputable def squareSum (x : J → Plane) : ℝ := ∑ j, ‖x j‖ ^ 2

private theorem update_sum (f : J → Plane → ℝ) (x : J → Plane) (j : J) :
    (fun z : Plane => ∑ i, f i (Function.update x j z i)) =
      fun z => (∑ i ∈ Finset.univ.erase j, f i (x i)) + f j z := by
  funext z
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem sub_slice {f g : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y - g y) x = Δ f x - Δ g x ∧
      gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  refine ⟨hf.laplacian_sub hg, ?_⟩
  apply (toDual ℝ Plane).injective
  simp only [toDual_gradient, map_sub]
  exact ((hf.differentiableAt (by norm_num)).hasFDerivAt.sub
    (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv

private theorem sqSum_slice (x : J → Plane) (j : J) :
    Δ (fun z => squareSum (Function.update x j z)) (x j) = 4 ∧
      gradient (fun z => squareSum (Function.update x j z)) (x j) = (2 : ℝ) • x j := by
  unfold squareSum
  rw [update_sum (fun _ z => ‖z‖ ^ 2) x j]
  let a := ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2
  have hn : ContDiffAt ℝ 2 (fun z : Plane => ‖z‖ ^ 2) (x j) := (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun _ : Plane => a) (x j) := contDiffAt_const
  constructor
  · change Δ ((fun _ : Plane => a) + (fun z : Plane => ‖z‖ ^ 2)) (x j) = _
    rw [hc.laplacian_add hn, laplacian_const, Pi.zero_apply, zero_add, contact_laplacian_norm_sq]
    norm_num [Plane]
  · apply (toDual ℝ Plane).injective
    simp only [toDual_gradient, fderiv_const_add]
    rw [← toDual_gradient, contact_gradient_norm_sq]

omit [Fintype J] in
private theorem coordinate_slice {f : Plane → ℝ}
    (x : J → Plane) (i j : J) :
    Δ (fun z => f (Function.update x j z i)) (x j) = if i = j then Δ f (x j) else 0 := by
  split
  · next h => subst i; simp only [Function.update_self]
  · next h => simp only [Function.update_of_ne h, laplacian_const, Pi.zero_apply]

/-- Bracket in the barrier with one term for each of the two removed disks. -/
public noncomputable def contactFill (u A s : ℝ) (i₁ i₂ : J) (x : J → Plane) : ℝ :=
  1 - 4 * squareSum x - 4 * A * s - contactGaussian u s (x i₁) - contactGaussian u s (x i₂)

private theorem fill_slice (u A s : ℝ) (i₁ i₂ j : J) (x : J → Plane) :
    Δ (fun z => contactFill u A s i₁ i₂ (Function.update x j z)) (x j) =
      -16 - (if i₁ = j then Δ (contactGaussian u s) (x j) else 0) -
        (if i₂ = j then Δ (contactGaussian u s) (x j) else 0) ∧
    gradient (fun z => contactFill u A s i₁ i₂ (Function.update x j z)) (x j) =
      (-8 : ℝ) • x j - (if i₁ = j then gradient (contactGaussian u s) (x j) else 0) -
        (if i₂ = j then gradient (contactGaussian u s) (x j) else 0) := by
  let Y := fun z : Plane => Function.update x j z
  let p := fun z : Plane => squareSum (Y z)
  let f₁ := fun z : Plane => contactGaussian u s (Y z i₁)
  let f₂ := fun z : Plane => contactGaussian u s (Y z i₂)
  have hc : ContDiff ℝ 2 Y := contact_update_smooth x j
  have hp : ContDiff ℝ 2 p := by
    unfold p squareSum
    generalize (Finset.univ : Finset J) = S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((contDiff_norm_sq ℝ).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) i).contDiff.comp hc)).add ih
  have hf₁ : ContDiff ℝ 2 f₁ := (contactGaussian_contDiff u s).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) _).contDiff.comp hc)
  have hf₂ : ContDiff ℝ 2 f₂ := (contactGaussian_contDiff u s).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) _).contDiff.comp hc)
  have hbase : ContDiff ℝ 2 (fun z : Plane => 1 - 4 * p z - 4 * A * s) := by fun_prop
  have hbase' : (fun z : Plane => 1 - 4 * p z - 4 * A * s) =
      (fun _ : Plane => (1 - 4 * A * s)) - (4 : ℝ) • p := by
    funext z
    change 1 - 4 * p z - 4 * A * s = 1 - 4 * A * s - 4 * p z
    ring
  have hG (i : J) :
      gradient (fun z => contactGaussian u s (Y z i)) (x j) =
        if i = j then gradient (contactGaussian u s) (x j) else 0 := by
    by_cases h : i = j
    · subst i
      simp only [Y, Function.update_self, ite_true]
    · simp only [Y, Function.update_of_ne h, ite_eq_right h, gradient_fun_const]
  have hb := sub_slice (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => 1 - 4 * A * s) (x j))
    (show ContDiffAt ℝ 2 ((4 : ℝ) • p) (x j) from (hp.const_smul (4 : ℝ)).contDiffAt (x := x j))
  change Δ ((fun _ : Plane => 1 - 4 * A * s) - (4 : ℝ) • p) (x j) = _ ∧
    gradient ((fun _ : Plane => 1 - 4 * A * s) - (4 : ℝ) • p) (x j) = _ at hb
  have hg : gradient ((4 : ℝ) • p) (x j) = (4 : ℝ) • gradient p (x j) := by
    apply (toDual ℝ Plane).injective
    simp only [toDual_gradient, map_smul]
    exact ((hp.differentiable (by norm_num) (x j)).hasFDerivAt.const_smul (4 : ℝ)).fderiv
  have hp' : Δ p (x j) = 4 ∧ gradient p (x j) = (2 : ℝ) • x j := sqSum_slice x j
  have hd₁ : Δ f₁ (x j) = if i₁ = j then Δ (contactGaussian u s) (x j) else 0 :=
    coordinate_slice x i₁ j
  have hd₂ : Δ f₂ (x j) = if i₂ = j then Δ (contactGaussian u s) (x j) else 0 :=
    coordinate_slice x i₂ j
  have hg₁ : gradient f₁ (x j) = if i₁ = j then gradient (contactGaussian u s) (x j) else 0 := hG i₁
  have hg₂ : gradient f₂ (x j) = if i₂ = j then gradient (contactGaussian u s) (x j) else 0 := hG i₂
  have h₁ := sub_slice (x := x j) hbase.contDiffAt hf₁.contDiffAt
  have h₂ := sub_slice (x := x j) (hbase.sub hf₁).contDiffAt hf₂.contDiffAt
  change _ ∧ _
  refine ⟨?_, ?_⟩
  · change Δ (fun z => (1 - 4 * p z - 4 * A * s) - f₁ z - f₂ z) (x j) = _
    rw [h₂.1, h₁.1, hbase', hb.1, laplacian_const, Pi.zero_apply, laplacian_smul _ hp.contDiffAt,
      smul_eq_mul, hp'.1, hd₁, hd₂]
    norm_num
  · change gradient (fun z => (1 - 4 * p z - 4 * A * s) - f₁ z - f₂ z) (x j) = _
    rw [h₂.2, h₁.2, hbase', hb.2, gradient_fun_const, hg, hp'.2, zero_sub, smul_smul,
      ← neg_smul, hg₁, hg₂]
    norm_num

private theorem weighted_ite_sum (f : J → ℝ) (i : J) (b : ℝ) :
    (∑ j, f j * (if i = j then b else 0)) = f i * b := by
  classical
  simp only [mul_ite, mul_zero, eq_comm (a := i), Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem inner_ite_sum (B : J → Plane) (i : J) (v : Plane) :
    (∑ j, ⟪B j, if i = j then v else 0⟫) = ⟪B i, v⟫ := by
  classical
  simp only [apply_ite, inner_zero_right, eq_comm (a := i), Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem fill_operator (α : J → ℝ) (B : J → Plane) (u A s : ℝ) (i₁ i₂ : J)
    (x : J → Plane) (hα₁ : α i₁ = 1) (hα₂ : α i₂ = 1) :
    contactPiDiffusion α (contactFill u A s i₁ i₂) x +
      contactPiDrift B (contactFill u A s i₁ i₂) x =
    -4 * (∑ j, (4 * α j + 2 * ⟪B j, x j⟫)) -
      (Δ (contactGaussian u s) (x i₁) + ⟪B i₁, gradient (contactGaussian u s) (x i₁)⟫) -
      (Δ (contactGaussian u s) (x i₂) + ⟪B i₂, gradient (contactGaussian u s) (x i₂)⟫) := by
  unfold contactPiDiffusion contactPiDrift
  simp only [fun j => (fill_slice u A s i₁ i₂ j x).1,
    fun j => (fill_slice u A s i₁ i₂ j x).2, mul_sub, inner_sub_right, inner_smul_right,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL (i : J) :
      ∑ j, α j * (if i = j then Δ (contactGaussian u s) (x j) else 0) =
        α i * Δ (contactGaussian u s) (x i) := by
    calc
      _ = ∑ j, α j * (if i = j then Δ (contactGaussian u s) (x i) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all
      _ = _ := weighted_ite_sum α i _
  have hG (i : J) :
      ∑ j, ⟪B j, if i = j then gradient (contactGaussian u s) (x j) else 0⟫ =
        ⟪B i, gradient (contactGaussian u s) (x i)⟫ := by
    calc
      _ = ∑ j, ⟪B j, if i = j then gradient (contactGaussian u s) (x i) else 0⟫ := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all
      _ = _ := inner_ite_sum B i _
  rw [hL i₁, hL i₂, hG i₁, hG i₂, hα₁, hα₂]
  simp only [mul_comm _ (-16 : ℝ), ← Finset.mul_sum]
  ring

/-- The bracket in the barrier is a subsolution of the transformed equation. -/
private theorem contactFill_subsolution
    {α : J → ℝ} {B : J → Plane} {u A s : ℝ} (hu : 0 < u) (hs : 0 ≤ s)
    {i₁ i₂ : J} (hα₁ : α i₁ = 1) (hα₂ : α i₂ = 1) (x : J → Plane)
    (hB₁ : -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B i₁, x i₁⟫)
    (hB₂ : -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B i₂, x i₂⟫)
    (hA : (∑ j, (4 * α j + 2 * ⟪B j, x j⟫)) ≤ A) :
    ∃ D : ℝ, HasDerivAt (fun t => contactFill u A t i₁ i₂ x) D s ∧
      D ≤ contactPiDiffusion α (contactFill u A s i₁ i₂) x +
        contactPiDrift B (contactFill u A s i₁ i₂) x := by
  obtain ⟨d₁, hd₁, h₁⟩ := contactGaussian_supersolution hu hs (x i₁) _ hB₁
  obtain ⟨d₂, hd₂, h₂⟩ := contactGaussian_supersolution hu hs (x i₂) _ hB₂
  have hb : HasDerivAt (fun t : ℝ => 1 - 4 * squareSum x - 4 * A * t) (-(4 * A)) s := by
    simpa only [one_mul, mul_one, id_eq] using
      (((hasDerivAt_id s).const_mul (4 * A)).const_sub (1 - 4 * squareSum x))
  refine ⟨-(4 * A) - d₁ - d₂, ?_, ?_⟩
  · convert (hb.sub hd₁).sub hd₂ using 1
    rfl
  · rw [fill_operator _ _ _ _ _ _ _ _ hα₁ hα₂]
    rw [real_inner_smul_left] at h₁ h₂
    linarith only [hA, h₁, h₂]

/-- The diagonal drift is linear on differentiable spatial slices. -/
private theorem contactPiDrift_sub (B : J → Plane) {f g : (J → Plane) → ℝ} {x : J → Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    contactPiDrift B (fun y => f y - g y) x = contactPiDrift B f x - contactPiDrift B g x := by
  unfold contactPiDrift
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let Y : Plane → J → Plane := fun z => Function.update x j z
  have he : Y (x j) = x := Function.update_eq_self _ _
  have hY : ContDiffAt ℝ 2 Y (x j) := (contact_update_smooth x j).contDiffAt
  have hf' : ContDiffAt ℝ 2 (f ∘ Y) (x j) := (he.symm ▸ hf).comp _ hY
  have hg' : ContDiffAt ℝ 2 (g ∘ Y) (x j) := (he.symm ▸ hg).comp _ hY
  change ⟪B j, gradient (fun z => (f ∘ Y) z - (g ∘ Y) z) (x j)⟫ =
    ⟪B j, gradient (f ∘ Y) (x j)⟫ - ⟪B j, gradient (g ∘ Y) (x j)⟫
  rw [(sub_slice hf' hg').2, inner_sub_right]

private theorem contactFill_smooth (u A s : ℝ) (i₁ i₂ : J) :
    ContDiff ℝ 2 (contactFill u A s i₁ i₂) := by
  have hp : ContDiff ℝ 2 (squareSum (J := J)) := by
    unfold squareSum
    generalize (Finset.univ : Finset J) = S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((contDiff_norm_sq ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) i).contDiff).add ih
  unfold contactFill
  have h (i : J) : ContDiff ℝ 2 (fun x : J → Plane => contactGaussian u s (x i)) :=
    (contactGaussian_contDiff u s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) i).contDiff
  exact (((contDiff_const.sub (contDiff_const.mul hp)).sub contDiff_const).sub (h i₁)).sub (h i₂)

omit [DecidableEq J] in
private theorem contactFill_continuousOn {u : ℝ} (hu : 0 < u) (A : ℝ) (i₁ i₂ : J) :
    ContinuousOn (fun p : ℝ × (J → Plane) => contactFill u A p.1 i₁ i₂ p.2)
      (Ici 0 ×ˢ univ) := by
  have hp : Continuous (squareSum (J := J)) :=
    continuous_finsetSum _ fun _ _ => ((continuous_apply _).norm.pow 2)
  have h (i : J) : ContinuousOn (fun p : ℝ × (J → Plane) => contactGaussian u p.1 (p.2 i))
      (Ici 0 ×ˢ univ) := by
    let L (p : ℝ × (J → Plane)) := (p.1, p.2 i)
    have hL : Continuous L := continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact (contactGaussian_continuousOn u hu).comp hL.continuousOn fun _ hh => ⟨hh.1, mem_univ _⟩
  unfold contactFill
  exact (((continuousOn_const.sub (continuousOn_const.mul (hp.comp continuous_snd).continuousOn)).sub
    (continuousOn_const.mul continuous_fst.continuousOn)).sub (h i₁)).sub (h i₂)

omit [DecidableEq J] in
private theorem contactFill_nonpos_of_wall {u A s : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (i₁ i₂ : J) {x : J → Plane}
    (hx : x ∈ contactPiClosed (1 / 2)) (hxi : x ∉ contactPiOpen (1 / 2)) :
    contactFill u A s i₁ i₂ x ≤ 0 := by
  have he : ∃ j, ‖x j‖ = 1 / 2 := by
    by_contra! h
    exact hxi (contactPiOpen_mem.mpr fun j => lt_of_le_of_ne (contactPiClosed_mem.mp hx j) (h j))
  obtain ⟨j, hj⟩ := he
  have hp : 1 / 4 ≤ squareSum x := by
    have hh : ‖x j‖ ^ 2 ≤ squareSum x := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    norm_num [hj] at hh
    exact hh
  have hz₁ := contactGaussian_nonneg hu.le (s := s) (x i₁)
  have hz₂ := contactGaussian_nonneg hu.le (s := s) (x i₂)
  unfold contactFill
  linarith only [hp, hz₁, hz₂, mul_nonneg hA hs]

/-- Comparison with the barrier on the interval used to fill the holes. -/
public theorem contactFill_le {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) {B : ℝ → (J → Plane) → J → Plane}
    {u A τ : ℝ} (hu : 0 < u) (hA : 0 ≤ A) {i₁ i₂ : J} (hα₁ : α i₁ = 1) (hα₂ : α i₂ = 1)
    (hB : ∀ t ∈ Ioo 0 τ, ∀ x ∈ contactPiOpen (1 / 2),
      -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B t x i₁, x i₁⟫ ∧
      -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B t x i₂, x i₂⟫ ∧
      (∑ j, (4 * α j + 2 * ⟪B t x j, x j⟫)) ≤ A)
    {W : ℝ × (J → Plane) → ℝ}
    (hW : ContinuousOn W (Icc 0 τ ×ˢ contactPiClosed (1 / 2)))
    (hWn : ∀ q ∈ Icc 0 τ ×ˢ contactPiClosed (1 / 2), 0 ≤ W q)
    (hinit : ∀ x ∈ contactPiClosed (1 / 2), u ≤ ‖x i₁‖ → u ≤ ‖x i₂‖ → 1 ≤ W (0, x))
    (hsp : ∀ t ∈ Ioo 0 τ, ContDiffOn ℝ 2 (fun x => W (t, x)) (contactPiOpen (1 / 2)))
    (hder : ∀ t ∈ Ioo 0 τ, ∀ x ∈ contactPiOpen (1 / 2), ∃ D : ℝ,
      HasDerivAt (fun s => W (s, x)) D t ∧
        contactPiDiffusion α (fun y => W (t, y)) x +
          contactPiDrift (B t x) (fun y => W (t, y)) x ≤ D) :
    ∀ q ∈ Icc 0 τ ×ˢ contactPiClosed (1 / 2), contactFill u A q.1 i₁ i₂ q.2 ≤ W q := by
  let F (p : ℝ × (J → Plane)) := contactFill u A p.1 i₁ i₂ p.2
  have hf : ContinuousOn F (Icc 0 τ ×ˢ contactPiClosed (1 / 2)) :=
    (contactFill_continuousOn hu A i₁ i₂).mono (prod_mono (fun _ ht => ht.1) (subset_univ _))
  have hbase (x : J → Plane) : 0 ≤ squareSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomp := contact_pi_comparison hα B (hf.sub hW) (F := fun q => F q - W q)
  refine fun q hq => sub_nonpos.mp (hcomp ?_ ?_ ?_ ?_ q hq)
  · intro x hx
    apply sub_nonpos.mpr
    change contactFill u A 0 i₁ i₂ x ≤ W (0, x)
    unfold contactFill
    have hn₁ := contactGaussian_nonneg hu.le (s := 0) (x i₁)
    have hn₂ := contactGaussian_nonneg hu.le (s := 0) (x i₂)
    have hτ : 0 ≤ τ := by
      have hh := hq.1
      exact hh.1.trans hh.2
    have hw := hWn (0, x) ⟨⟨le_rfl, hτ⟩, hx⟩
    by_cases h₁ : u ≤ ‖x i₁‖
    · by_cases h₂ : u ≤ ‖x i₂‖
      · linarith only [hinit x hx h₁ h₂, hbase x, hn₁, hn₂]
      · linarith only [hw, hbase x, hn₁, contactGaussian_initial hu (le_of_not_ge h₂)]
    · linarith only [hw, hbase x, hn₂, contactGaussian_initial hu (le_of_not_ge h₁)]
  · intro t ht x hx hxi
    exact sub_nonpos.mpr ((contactFill_nonpos_of_wall hu hA ht.1 i₁ i₂ hx hxi).trans
      (hWn (t, x) ⟨ht, hx⟩))
  · intro t ht
    exact (contactFill_smooth u A t i₁ i₂).contDiffOn.sub (hsp t ht)
  · intro t ht x hx
    obtain ⟨h₁, h₂, h₃⟩ := hB t ht x hx
    obtain ⟨dF, hFd, hFs⟩ := contactFill_subsolution hu ht.1.le hα₁ hα₂ x h₁ h₂ h₃
    obtain ⟨dW, hWd, hWs⟩ := hder t ht x hx
    refine ⟨dF - dW, ?_, ?_⟩
    · change HasDerivAt ((fun s => F (s, x)) - (fun s => W (s, x))) _ t
      exact hFd.sub hWd
    · have hcd := (hsp t ht).contDiffAt ((contactPiOpen_isOpen _).mem_nhds hx)
      have hdF := (contactFill_smooth u A t i₁ i₂).contDiffAt (x := x)
      rw [contactPiDiffusion_sub α hdF hcd, contactPiDrift_sub (B t x) hdF hcd]
      linarith only [hFs, hWs]

omit [DecidableEq J] in
/-- The parameter choices in the proof of Lemma 5.7 leave at least half the lower bound. -/
public theorem contactFill_half {u A τ θ s : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hτ : 0 < τ)
    (hAτ : 4 * A * τ ≤ 1 / 8) (huτ : 4 * u / Real.sqrt (τ / 2) ≤ 1 / 4)
    (hsize : 4 * Fintype.card J * θ ^ 2 ≤ 1 / 8)
    (hs : s ∈ Icc (τ / 2) τ) (i₁ i₂ : J) {x : J → Plane} (hx : x ∈ contactPiClosed θ) :
    1 / 2 ≤ contactFill u A s i₁ i₂ x := by
  have hp : squareSum x ≤ Fintype.card J * θ ^ 2 := by
    unfold squareSum
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (norm_nonneg (x j)) (contactPiClosed_mem.mp hx j) 2)
  have he (z : Plane) : contactGaussian u s z ≤ 2 * u / Real.sqrt (τ / 2) :=
    (contactGaussian_decay hu.le ((half_pos hτ).trans_le hs.1) z).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (half_pos hτ)) (Real.sqrt_le_sqrt hs.1))
  have hsA := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA)
  have hg : (2 * u / Real.sqrt (τ / 2)) * 2 ≤ 1 / 4 := by
    convert huτ using 1
    ring
  unfold contactFill
  linarith only [hp, hsize, hsA, hAτ, hg, he (x i₁), he (x i₂)]

end KPZ.Contacts
