module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Four functions inequality for finite products of real lines

The two-point comparison on a chain integrates by symmetry. Fubini then
iterates the one-coordinate inequality over a finite product.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.FKG

private structure BoundedNonneg {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bounded : ∃ K : ℝ, ∀ x, f x ≤ K

private theorem BoundedNonneg.integrable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : BoundedNonneg f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨K, hK⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable K
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)] using hK x)

private theorem cross_le {p q r s : ℝ} (hs : 0 ≤ s) (hpr : p ≤ r) (hqr : q ≤ r)
    (hpq : p * q ≤ r * s) : p + q ≤ r + s := by
  rcases le_or_gt r 0 with hr | hr
  · linarith
  apply le_of_mul_le_mul_right _ hr
  calc
    (p + q) * r = p * r + r * q := by ring
    _ ≤ p * q + r * r := mul_add_mul_le_mul_add_mul hpr hqr
    _ ≤ r * s + r * r := add_le_add_left hpq _
    _ = (r + s) * r := by ring

private theorem integral_four_functions_line (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b c d : ℝ → ℝ} (ha : BoundedNonneg a) (hb : BoundedNonneg b)
    (hc : BoundedNonneg c) (hd : BoundedNonneg d)
    (h : ∀ x y, a x * b y ≤ c (min x y) * d (max x y)) :
    (∫ x, a x ∂μ) * (∫ x, b x ∂μ) ≤ (∫ x, c x ∂μ) * (∫ x, d x ∂μ) := by
  have twoPoint : ∀ x y : ℝ, x ≤ y →
      a x * b y + a y * b x ≤ c x * d y + c y * d x := by
    intro x y hxy
    apply cross_le (mul_nonneg (hc.nonneg y) (hd.nonneg x))
    · simpa only [min_eq_left hxy, max_eq_right hxy] using h x y
    · simpa only [min_eq_right hxy, max_eq_left hxy] using h y x
    · have hxx : a x * b x ≤ c x * d x := by simpa only [min_self, max_self] using h x x
      have hyy : a y * b y ≤ c y * d y := by simpa only [min_self, max_self] using h y y
      calc
        (a x * b y) * (a y * b x) = (a x * b x) * (a y * b y) := by ring
        _ ≤ (c x * d x) * (c y * d y) :=
          mul_le_mul hxx hyy (mul_nonneg (ha.nonneg y) (hb.nonneg y))
            (mul_nonneg (hc.nonneg x) (hd.nonneg x))
        _ = (c x * d y) * (c y * d x) := by ring
  have iab := (ha.integrable μ).mul_prod (hb.integrable μ)
  have iba := (hb.integrable μ).mul_prod (ha.integrable μ)
  have icd := (hc.integrable μ).mul_prod (hd.integrable μ)
  have idc := (hd.integrable μ).mul_prod (hc.integrable μ)
  have hi := integral_mono (iab.add iba) (icd.add idc) (fun (p : ℝ × ℝ) => by
    change a p.1 * b p.2 + b p.1 * a p.2 ≤ c p.1 * d p.2 + d p.1 * c p.2
    rw [mul_comm (b p.1), mul_comm (d p.1)]
    rcases le_total p.1 p.2 with hp | hp
    · exact twoPoint _ _ hp
    · rw [add_comm, add_comm (c p.1 * d p.2)]
      exact twoPoint _ _ hp)
  simp only [Pi.add_apply] at hi
  rw [integral_add iab iba, integral_add icd idc] at hi
  simp only [integral_prod_mul] at hi
  linarith only [hi, mul_comm (∫ x, b x ∂μ) (∫ x, a x ∂μ),
    mul_comm (∫ x, d x ∂μ) (∫ x, c x ∂μ)]

private theorem integral_four_functions_fin (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ)
    {a b c d : (Fin n → ℝ) → ℝ} (ha : BoundedNonneg a) (hb : BoundedNonneg b)
    (hc : BoundedNonneg c) (hd : BoundedNonneg d)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫ x, a x ∂Measure.pi (fun _ => μ)) * (∫ x, b x ∂Measure.pi (fun _ => μ)) ≤
      (∫ x, c x ∂Measure.pi (fun _ => μ)) * (∫ x, d x ∂Measure.pi (fun _ => μ)) := by
  induction n with
  | zero =>
    let x : Fin 0 → ℝ := fun i => i.elim0
    have hcst (f : (Fin 0 → ℝ) → ℝ) : f = fun _ => f x :=
      funext fun y => congrArg f (Subsingleton.elim y x)
    have hval (f : (Fin 0 → ℝ) → ℝ) : (∫ y, f y ∂Measure.pi (fun _ => μ)) = f x := by
      conv_lhs => rw [hcst f]
      simp [measureReal_def]
    rw [hval a, hval b, hval c, hval d]
    simpa only [inf_idem, sup_idem] using h x x
  | succ n ih =>
    let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he : MeasurePreserving e (μ.prod ν) (Measure.pi (fun _ => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ => μ) 0).symm
    have heval (x : ℝ) (z : Fin n → ℝ) : e (x, z) = Fin.cons x z := by
      simp [e, Fin.insertNthEquiv]
    let marginal (f : (Fin (n + 1) → ℝ) → ℝ) (x : ℝ) :=
      ∫ z, f (e (x, z)) ∂ν
    have hslice {f : (Fin (n + 1) → ℝ) → ℝ} (hf : BoundedNonneg f) (x : ℝ) :
        BoundedNonneg (fun z => f (e (x, z))) :=
      ⟨hf.measurable.comp (e.measurable.comp (measurable_const.prodMk measurable_id)),
        fun z => hf.nonneg _, Exists.imp (fun K hK z => hK (e (x, z))) hf.bounded⟩
    have hmarg {f : (Fin (n + 1) → ℝ) → ℝ} (hf : BoundedNonneg f) :
        BoundedNonneg (marginal f) := by
      refine ⟨(hf.measurable.comp e.measurable).stronglyMeasurable.integral_prod_right'.measurable,
        fun x => integral_nonneg (fun z => hf.nonneg _), ?_⟩
      obtain ⟨K, hK⟩ := hf.bounded
      exact ⟨∫ _ : Fin n → ℝ, K ∂ν, fun x =>
        integral_mono ((hslice hf x).integrable ν) (integrable_const _) (fun z => hK _)⟩
    have hsplit {f : (Fin (n + 1) → ℝ) → ℝ} (hf : BoundedNonneg f) :
        (∫ z, f z ∂Measure.pi (fun _ => μ)) = ∫ x, marginal f x ∂μ := by
      rw [← he.integral_comp' f]
      exact integral_prod _ (Integrable.of_bound (hf.measurable.comp e.measurable).aestronglyMeasurable
        (Classical.choose hf.bounded) (ae_of_all _ fun z => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)] using
            Classical.choose_spec hf.bounded (e z)))
    have hm : ∀ x y, marginal a x * marginal b y ≤
        marginal c (min x y) * marginal d (max x y) := by
      intro x y
      apply ih (hslice ha x) (hslice hb y) (hslice hc (min x y)) (hslice hd (max x y))
      intro z w
      simp only [heval]
      have hmin : Fin.cons x z ⊓ Fin.cons y w = Fin.cons (α := fun _ => ℝ) (min x y) (z ⊓ w) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.inf_apply, Fin.cons_zero]
        · simp only [Pi.inf_apply, Fin.cons_succ]
      have hmax : Fin.cons x z ⊔ Fin.cons y w = Fin.cons (α := fun _ => ℝ) (max x y) (z ⊔ w) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Pi.sup_apply, Fin.cons_zero]
        · simp only [Pi.sup_apply, Fin.cons_succ]
      simpa only [hmin, hmax] using h (Fin.cons x z) (Fin.cons y w)
    rw [hsplit ha, hsplit hb, hsplit hc, hsplit hd]
    exact integral_four_functions_line μ (hmarg ha) (hmarg hb) (hmarg hc) (hmarg hd) hm

private theorem integral_four_functions_pi {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] {a b c d : (ι → ℝ) → ℝ}
    (ha : BoundedNonneg a) (hb : BoundedNonneg b) (hc : BoundedNonneg c) (hd : BoundedNonneg d)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫ x, a x ∂Measure.pi (fun _ => μ)) * (∫ x, b x ∂Measure.pi (fun _ => μ)) ≤
      (∫ x, c x ∂Measure.pi (fun _ => μ)) * (∫ x, d x ∂Measure.pi (fun _ => μ)) := by
  let j := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) j
  have he : MeasurePreserving e (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) :=
    measurePreserving_piCongrLeft (fun _ => μ) j
  have hpull {f : (ι → ℝ) → ℝ} (hf : BoundedNonneg f) : BoundedNonneg (f ∘ e) :=
    ⟨hf.measurable.comp e.measurable, fun x => hf.nonneg _,
      Exists.imp (fun K hK x => hK (e x)) hf.bounded⟩
  rw [← he.integral_comp' a, ← he.integral_comp' b, ← he.integral_comp' c, ← he.integral_comp' d]
  apply integral_four_functions_fin μ _ (hpull ha) (hpull hb) (hpull hc) (hpull hd)
  intro x y
  have hinf : e (x ⊓ y) = e x ⊓ e y := by
    funext i
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Pi.inf_apply]
  have hsup : e (x ⊔ y) = e x ⊔ e y := by
    funext i
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Pi.sup_apply]
  simpa only [Function.comp_apply, hinf, hsup] using h (e x) (e y)

/-- The four functions inequality for continuous integrable functions under
product Lebesgue measure. -/
public theorem integral_four_functions {ι : Type*} [Fintype ι] {a b c d : (ι → ℝ) → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (hc₀ : ∀ x, 0 ≤ c x) (hd₀ : ∀ x, 0 ≤ d x)
    (ia : Integrable a) (ib : Integrable b) (ic : Integrable c) (id : Integrable d)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫ x, a x) * (∫ x, b x) ≤ (∫ x, c x) * (∫ x, d x) := by
  classical
  let interval (n : ℕ) := Set.Icc (-(n : ℝ)) (n : ℝ)
  let box (n : ℕ) : Set (ι → ℝ) := Set.univ.pi (fun _ => interval n)
  have hmeas (n : ℕ) : MeasurableSet (box n) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hbox (n : ℕ) :
      (volume : Measure (ι → ℝ)).restrict (box n) =
        Measure.pi (fun _ => (volume : Measure ℝ).restrict (interval n)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => interval n)
  have hfinite (n : ℕ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (interval n)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  have hineq (n : ℕ) :
      (∫ x in box n, a x) * (∫ x in box n, b x) ≤ (∫ x in box n, c x) * (∫ x in box n, d x) := by
    let B := box n
    have hbounded {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
        BoundedNonneg (B.indicator f) := by
      have hcompact : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
      obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hf.continuousOn
      refine ⟨hf.measurable.indicator (hmeas n), Set.indicator_nonneg (fun x _ => hf₀ x),
        ⟨max K 0, fun x => ?_⟩⟩
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact (le_abs_self _).trans ((hK x hx).trans (le_max_left _ _))
      · rw [Set.indicator_of_notMem hx]
        exact le_max_right _ _
    have hi (f : (ι → ℝ) → ℝ) :
        (∫ x, B.indicator f x ∂((volume : Measure (ι → ℝ)).restrict B)) = ∫ x in B, f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (hmeas n)] with x hx
      exact Set.indicator_of_mem hx _
    have hcut (x y : ι → ℝ) :
        B.indicator a x * B.indicator b y ≤ B.indicator c (x ⊓ y) * B.indicator d (x ⊔ y) := by
      by_cases hx : x ∈ B
      · by_cases hy : y ∈ B
        · have hxy_inf : x ⊓ y ∈ B := by
            intro i hi
            exact ⟨le_inf (hx i hi).1 (hy i hi).1, (inf_le_left (a := x i)).trans (hx i hi).2⟩
          have hxy_sup : x ⊔ y ∈ B := by
            intro i hi
            exact ⟨(hx i hi).1.trans le_sup_left, sup_le (hx i hi).2 (hy i hi).2⟩
          simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_mem hxy_inf, Set.indicator_of_mem hxy_sup] using h x y
        · rw [Set.indicator_of_notMem hy, mul_zero]
          exact mul_nonneg ((hbounded hc hc₀).nonneg _) ((hbounded hd hd₀).nonneg _)
      · rw [Set.indicator_of_notMem hx, zero_mul]
        exact mul_nonneg ((hbounded hc hc₀).nonneg _) ((hbounded hd hd₀).nonneg _)
    have hproduct := @integral_four_functions_pi _ _ _ (hfinite n) _ _ _ _
      (hbounded ha ha₀) (hbounded hb hb₀)
      (hbounded hc hc₀) (hbounded hd hd₀) hcut
    rw [← hbox n, hi a, hi b, hi c, hi d] at hproduct
    exact hproduct
  have hmono : Monotone box := by
    intro m n hmn x hx i hi
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨(neg_le_neg hmn').trans (hx i hi).1, (hx i hi).2.trans hmn'⟩
  have hcover : ⋃ n, box n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hcoord (i : ι) : ∃ n : ℕ, |x i| ≤ n := exists_nat_ge _
    choose N hN using hcoord
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup N, fun i _ => abs_le.mp ?_⟩
    exact (hN i).trans (Nat.cast_le.mpr (Finset.le_sup (f := N) (Finset.mem_univ i)))
  have htendsto {f : (ι → ℝ) → ℝ} (hf : Integrable f) :
      Tendsto (fun n => ∫ x in box n, f x) atTop (𝓝 (∫ x, f x)) := by
    simpa only [hcover, setIntegral_univ] using
      tendsto_setIntegral_of_monotone hmeas hmono hf.integrableOn
  exact le_of_tendsto_of_tendsto ((htendsto ia).mul (htendsto ib))
    ((htendsto ic).mul (htendsto id)) (Eventually.of_forall hineq)

end Phi44.Proofs.FKG
