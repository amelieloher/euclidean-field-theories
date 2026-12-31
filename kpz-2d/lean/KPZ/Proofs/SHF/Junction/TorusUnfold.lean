module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Corollary 3.5 of the SHF paper on a torus: unfolding the cell integrals

The kernels of a torus are the plane kernels summed over the periods. For kernels `Q_i ≥ 0`
on the plane that are invariant under common lattice translations of both ends and a function
`G ≥ 0` of `n + 1` points that is periodic in each point (`torus_unfold`):

`∫_{cell^{n+1}} ∏_i (∑_β Q_i(x_{i-1}, x_i + β)) G(x) dx`
`  = ∫_{(ℝ²)^{n+1}} 1_cell(y₀) ∏_i Q_i(y_{i-1}, y_i) G(y) dy`.

The proof is by induction on `n`, peeling off the first point; the key step uses that the
translates of the open cell cover the plane exactly once up to a null set (`torus_tile`).
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {l : ℝ≥0∞}

/-- Reindexing a lattice sum by a lattice vector. -/
public theorem torus_tsum_add {a : Plane} (ha : a ∈ lattice l) (f : Plane → ℝ≥0∞) :
    ∑' β : lattice l, f (a + β) = ∑' β : lattice l, f β := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨a + β, KPZ.add_mem_lattice ha β.2⟩
      invFun := fun β => ⟨-a + β, KPZ.add_mem_lattice (WeightAux.neg_mem_lattice ha) β.2⟩
      left_inv := fun β => Subtype.ext (neg_add_cancel_left _ _)
      right_inv := fun β => Subtype.ext (add_neg_cancel_left _ _) }
  exact e.tsum_eq (fun β : lattice l => f β)

/-- The translates of the open cell cover the plane exactly once, up to a null set. -/
public theorem torus_tile (hl : 0 < l) :
    ∀ᵐ z : Plane, ∑' β : lattice l, (cell l).indicator (1 : Plane → ℝ≥0∞) (z - β) = 1 := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  have hc := Maps.measurableSet_cell l
  have hci : Measurable ((cell l).indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hc
  have hm (β : lattice l) :
      Measurable fun z : Plane => (cell l).indicator (1 : Plane → ℝ≥0∞) (z - β) :=
    hci.comp (measurable_id.sub_const _)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measurable.tsum hm)
    measurable_const fun s hs _ => ?_
  have hsi : Measurable (s.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hs
  have h1 (β : lattice l) : ∫⁻ z in s, (cell l).indicator (1 : Plane → ℝ≥0∞) (z - β) =
      ∫⁻ y in cell l, s.indicator 1 (y + β) := by
    rw [← lintegral_indicator hs, ← lintegral_indicator hc]
    rw [← lintegral_add_right_eq_self _ (β : Plane)]
    refine lintegral_congr fun y => ?_
    by_cases h1 : y ∈ cell l <;> by_cases h2 : y + (β : Plane) ∈ s <;>
      simp [indicator, h1, h2]
  have h2 : ∑' β : lattice l, ∫⁻ y in cell l, s.indicator (1 : Plane → ℝ≥0∞) (y + β) =
      ∫⁻ y in cell l, ∑' β : lattice l, s.indicator (1 : Plane → ℝ≥0∞) (y + β) :=
    (lintegral_tsum fun β : lattice l =>
      (hsi.comp (measurable_id.add_const (β : Plane))).aemeasurable).symm
  rw [lintegral_tsum fun β => (hm β).aemeasurable, tsum_congr h1, h2,
    lintegral_cell_tsum_translate hl hsi, lintegral_indicator_one hs, setLIntegral_const,
    one_mul]

/-- Integration over `(ℝ²)^{n+1}` as an integral over the first point and the others. -/
public theorem torus_lintegral_cons {n : ℕ} {f : (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : Plane, ∫⁻ z : Fin n → Plane, f (Fin.cons a z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0
  calc
    _ = ∫⁻ p, f (e.symm p) := he.symm.lintegral_map_equiv f e.symm
    _ = _ := by
      change (∫⁻ p, f (e.symm p) ∂(volume : Measure Plane).prod volume) = _
      have hm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun a => lintegral_congr fun z => ?_
      change f (Fin.insertNth 0 a z) = f (Fin.cons a z)
      rw [Fin.insertNth_zero']

/-- `Fin.cons` is measurable in both arguments. -/
public theorem torus_measurable_cons {n : ℕ} :
    Measurable fun p : Plane × (Fin n → Plane) => (Fin.cons p.1 p.2 : Fin (n + 1) → Plane) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- The key step: for `R ≥ 0` invariant under common lattice translations of all points,
`∫ 1_cell(y₀) R(y) ∑_β q(y₀ + β) dy = ∫ q(z₀) R(z) dz`. -/
private theorem torus_unfold_step (hl : 0 < l) {n : ℕ} {R : (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hR : Measurable R) (hRper : ∀ z a, a ∈ lattice l → R (z + fun _ => a) = R z)
    {q : Plane → ℝ≥0∞} (hq : Measurable q) :
    ∫⁻ y : Fin (n + 1) → Plane, (cell l).indicator 1 (y 0) * (R y * ∑' β : lattice l,
      q (y 0 + β)) = ∫⁻ z, q (z 0) * R z := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  set ind := (cell l).indicator (1 : Plane → ℝ≥0∞) with hind
  have hci : Measurable ind := measurable_one.indicator (Maps.measurableSet_cell l)
  have h0 : Measurable fun y : Fin (n + 1) → Plane => y 0 := measurable_pi_apply 0
  have hF (β : lattice l) : Measurable fun y : Fin (n + 1) → Plane =>
      ind (y 0) * R y * q (y 0 + β) :=
    ((hci.comp h0).mul hR).mul (hq.comp (h0.add_const _))
  have hG (β : lattice l) : Measurable fun z : Fin (n + 1) → Plane =>
      ind (z 0 - β) * (R z * q (z 0)) :=
    (hci.comp (h0.sub_const _)).mul (hR.mul (hq.comp h0))
  have htr (β : lattice l) : ∫⁻ y : Fin (n + 1) → Plane, ind (y 0) * R y * q (y 0 + β) =
      ∫⁻ z, ind (z 0 - β) * (R z * q (z 0)) := by
    rw [← lintegral_add_right_eq_self _ (fun _ => -(β : Plane))]
    refine lintegral_congr fun z => ?_
    have hR' := hRper z (-(β : Plane)) (WeightAux.neg_mem_lattice β.2)
    simp only [Pi.add_apply, hR', ← sub_eq_add_neg, sub_add_cancel]
    ring
  have hae : ∀ᵐ z : Fin (n + 1) → Plane, ∑' β : lattice l, ind (z 0 - β) = 1 := by
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => (volume : Measure Plane))
      (torus_tile hl)
  calc ∫⁻ y : Fin (n + 1) → Plane, ind (y 0) * (R y * ∑' β : lattice l, q (y 0 + β))
      = ∫⁻ y : Fin (n + 1) → Plane, ∑' β : lattice l, ind (y 0) * R y * q (y 0 + β) := by
        refine lintegral_congr fun y => ?_
        rw [← mul_assoc, ENNReal.tsum_mul_left]
    _ = ∑' β : lattice l, ∫⁻ z, ind (z 0 - β) * (R z * q (z 0)) := by
        rw [lintegral_tsum fun β => (hF β).aemeasurable]
        exact tsum_congr htr
    _ = ∫⁻ z, q (z 0) * R z := by
        rw [← lintegral_tsum fun β => (hG β).aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [ENNReal.tsum_mul_right, hz, one_mul, mul_comm]

/-- **Unfolding the cell integrals.** For kernels `Q_i ≥ 0` invariant under common lattice
translations of both ends and `G ≥ 0` periodic in each point,
`∫ ∏_j 1_cell(x_j) ∏_i (∑_β Q_i(x_i, x_{i+1} + β)) G(x) dx`
`  = ∫ 1_cell(y₀) ∏_i Q_i(y_i, y_{i+1}) G(y) dy`.
-/
public theorem torus_unfold (hl : 0 < l) : ∀ (n : ℕ) (Q : Fin n → Plane → Plane → ℝ≥0∞)
    (G : (Fin (n + 1) → Plane) → ℝ≥0∞), (∀ i, Measurable (Function.uncurry (Q i))) →
    Measurable G → (∀ i x y a, a ∈ lattice l → Q i (x + a) (y + a) = Q i x y) →
    (∀ x (β : Fin (n + 1) → Plane), (∀ i, β i ∈ lattice l) → G (x + β) = G x) →
    ∫⁻ x : Fin (n + 1) → Plane, (∏ j, (cell l).indicator 1 (x j)) *
        ((∏ i : Fin n, ∑' β : lattice l, Q i (x i.castSucc) (x i.succ + β)) * G x) =
      ∫⁻ y : Fin (n + 1) → Plane, (cell l).indicator 1 (y 0) *
        ((∏ i : Fin n, Q i (y i.castSucc) (y i.succ)) * G y) := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  have hci : Measurable ((cell l).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator (Maps.measurableSet_cell l)
  intro n
  induction n with
  | zero =>
    intro Q G _ _ _ _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, one_mul, Fin.isValue]
  | succ n ih =>
    intro Q G hQ hG hQinv hGper
    set ind := (cell l).indicator (1 : Plane → ℝ≥0∞) with hind
    have hcons := torus_measurable_cons (n := n + 1)
    have hQm (i : Fin (n + 1)) {f g : (Fin (n + 2) → Plane) → Plane} (hf : Measurable f)
        (hg : Measurable g) : Measurable fun x => Q i (f x) (g x) :=
      (hQ i).comp (hf.prodMk hg)
    have hLm : Measurable fun x : Fin (n + 2) → Plane => (∏ j, ind (x j)) *
        ((∏ i : Fin (n + 1), ∑' β : lattice l, Q i (x i.castSucc) (x i.succ + β)) * G x) := by
      refine (Finset.measurable_prod _ fun j _ => hci.comp (measurable_pi_apply j)).mul
        ((Finset.measurable_prod _ fun i _ => Measurable.tsum fun β =>
          hQm i (measurable_pi_apply _) ((measurable_pi_apply _).add_const _)).mul hG)
    have hRm : Measurable fun y : Fin (n + 2) → Plane => ind (y 0) *
        ((∏ i : Fin (n + 1), Q i (y i.castSucc) (y i.succ)) * G y) :=
      (hci.comp (measurable_pi_apply 0)).mul ((Finset.measurable_prod _ fun i _ =>
        hQm i (measurable_pi_apply _) (measurable_pi_apply _)).mul hG)
    rw [torus_lintegral_cons hLm, torus_lintegral_cons hRm]
    refine lintegral_congr fun x0 => ?_
    -- the data of the induction hypothesis
    set Q' : Fin n → Plane → Plane → ℝ≥0∞ := fun i => Q i.succ with hQ'
    set G' : (Fin (n + 1) → Plane) → ℝ≥0∞ := fun x' =>
      (∑' β : lattice l, Q 0 x0 (x' 0 + β)) * G (Fin.cons x0 x') with hG'
    have hcons0 : Measurable fun x' : Fin (n + 1) → Plane =>
        (Fin.cons x0 x' : Fin (n + 2) → Plane) := hcons.comp (measurable_const.prodMk measurable_id)
    have hG'm : Measurable G' :=
      (Measurable.tsum fun β => (hQ 0).comp (measurable_const.prodMk
        ((measurable_pi_apply 0).add_const _))).mul (hG.comp hcons0)
    have hcons_add (x' β : Fin (n + 1) → Plane) :
        (Fin.cons x0 (x' + β) : Fin (n + 2) → Plane) = Fin.cons x0 x' + Fin.cons 0 β := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, Pi.add_apply, add_zero]
      · simp only [Fin.cons_succ, Pi.add_apply]
    have hcons_lat (β : Fin (n + 1) → Plane) (hβ : ∀ i, β i ∈ lattice l) :
        ∀ i, (Fin.cons 0 β : Fin (n + 2) → Plane) i ∈ lattice l := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using WeightAux.zero_mem_lattice l
      · simpa only [Fin.cons_succ] using hβ j
    have hG'per : ∀ x' (β : Fin (n + 1) → Plane), (∀ i, β i ∈ lattice l) →
        G' (x' + β) = G' x' := by
      intro x' β hβ
      simp only [hG', hcons_add, hGper _ _ (hcons_lat β hβ), Pi.add_apply]
      congr 1
      have h := torus_tsum_add (hβ 0) (fun z => Q 0 x0 (x' 0 + z))
      simp only [← add_assoc] at h
      exact h
    have hih := ih Q' G' (fun i => hQ i.succ) hG'm (fun i => hQinv i.succ) hG'per
    -- the diagonal invariance of the rest
    set R : (Fin (n + 1) → Plane) → ℝ≥0∞ := fun y' =>
      (∏ i : Fin n, Q' i (y' i.castSucc) (y' i.succ)) * G (Fin.cons x0 y') with hR
    have hRm : Measurable R :=
      (Finset.measurable_prod _ fun i _ => by
        have h := (hQ i.succ).comp ((measurable_pi_apply (X := fun _ : Fin (n + 1) => Plane)
          i.castSucc).prodMk (measurable_pi_apply i.succ))
        exact h).mul (hG.comp hcons0)
    have hRper : ∀ z a, a ∈ lattice l → R (z + fun _ => a) = R z := by
      intro z a ha
      simp only [hR, hcons_add, hGper _ _ (hcons_lat _ fun _ => ha), Pi.add_apply,
        hQ', hQinv _ _ _ _ ha]
    have hstep := torus_unfold_step hl hRm hRper (q := fun z => Q 0 x0 z) ((hQ 0).comp
      (measurable_const.prodMk measurable_id) : Measurable fun z => Q 0 x0 z)
    calc ∫⁻ x', (∏ j, ind ((Fin.cons x0 x' : Fin (n + 2) → Plane) j)) *
          ((∏ i : Fin (n + 1), ∑' β : lattice l, Q i ((Fin.cons x0 x' : Fin (n + 2) → Plane)
            i.castSucc) ((Fin.cons x0 x' : Fin (n + 2) → Plane) i.succ + β)) *
            G (Fin.cons x0 x'))
        = ∫⁻ x', ind x0 * ((∏ j, ind (x' j)) * ((∏ i : Fin n, ∑' β : lattice l,
            Q' i (x' i.castSucc) (x' i.succ + β)) * G' x')) := by
          refine lintegral_congr fun x' => ?_
          rw [Fin.prod_univ_succ (fun j => ind ((Fin.cons x0 x' : Fin (n + 2) → Plane) j)),
            Fin.prod_univ_succ (fun i : Fin (n + 1) => ∑' β : lattice l,
              Q i ((Fin.cons x0 x' : Fin (n + 2) → Plane) i.castSucc)
                ((Fin.cons x0 x' : Fin (n + 2) → Plane) i.succ + β))]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc,
            hQ', hG']
          ring
      _ = ind x0 * ∫⁻ y', ind (y' 0) * (R y' * ∑' β : lattice l, Q 0 x0 (y' 0 + β)) := by
          rw [lintegral_const_mul' _ _ (by simp only [hind, indicator, Pi.one_apply]; split_ifs
            <;> simp), hih]
          congr 1
          refine lintegral_congr fun y' => ?_
          simp only [hR, hG']
          ring
      _ = ind x0 * ∫⁻ z, Q 0 x0 (z 0) * R z := by rw [hstep]
      _ = ∫⁻ z, ind ((Fin.cons x0 z : Fin (n + 2) → Plane) 0) *
            ((∏ i : Fin (n + 1), Q i ((Fin.cons x0 z : Fin (n + 2) → Plane) i.castSucc)
              ((Fin.cons x0 z : Fin (n + 2) → Plane) i.succ)) * G (Fin.cons x0 z)) := by
          rw [← lintegral_const_mul' _ _ (by simp only [hind, indicator, Pi.one_apply]; split_ifs
            <;> simp)]
          refine lintegral_congr fun z => ?_
          rw [Fin.prod_univ_succ (n := n)]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc, hR,
            hQ']
          ring

end KPZ.SHF
