module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Group.Integral

/-!
# Cell mass deviations in L¹

The parent and child estimates of Paper 1, L7917–L7926 and L8120–L8125.
-/

public section

open MeasureTheory Set Function
open scoped BigOperators

namespace SigmaModel.Bg

private theorem sum_childMass {f : Amb 2 → ℝ} (hf : Integrable f) (a : Amb 2)
    {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L) (z : Lattice) :
    (∑ k : Fin 2 → Fin L, cellMass f a (h / L) (Cell.childIndex z k)) = cellMass f a h z := by
  have hd : 0 < h / (L : ℝ) := by positivity
  have hdis : Pairwise (Disjoint on fun k : Fin 2 → Fin L =>
      gridCell a (h / L) (Cell.childIndex z k)) := by
    intro j k hjk
    apply Cell.disjoint_gridCell a hd
    intro he
    exact hjk (congrArg Prod.snd (Cell.childIndex_injective hL (a₁ := (z, j)) (a₂ := (z, k)) he))
  unfold cellMass
  rw [← integral_iUnion_fintype (fun _ => Cell.measurableSet_gridCell _ _ _) hdis
    (fun _ => hf.integrableOn), Cell.iUnion_childCells a hh hL]

private theorem sum_gridIntegral_le {g : Amb 2 → ℝ} (hg : Integrable g)
    (hg0 : ∀ x, 0 ≤ g x) (a : Amb 2) {h : ℝ} (hh : 0 < h) (s : Finset Lattice) :
    (∑ z ∈ s, cellMass g a h z) ≤ ∫ x, g x := by
  have hs := Cell.hasSum_gridIntegral a hh hg
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum s fun _ _ => integral_nonneg hg0

private theorem abs_cellMass_le {f : Amb 2 → ℝ} (a : Amb 2) (h : ℝ) (z : Lattice) :
    |cellMass f a h z| ≤ cellMass (fun x => |f x|) a h z := by
  simpa only [cellMass, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict (gridCell a h z)) f)

private theorem childWeight_l1 {f : Amb 2 → ℝ} (hf : Integrable f) (a : Amb 2)
    {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L) (z : Lattice) :
    (∑ k : Fin 2 → Fin L,
      |cellMass f a (h / L) (Cell.childIndex z k) - cellMass f a h z / (L : ℝ) ^ 2|) ≤
      2 * cellMass (fun x => |f x|) a h z := by
  have hLn : (L : ℝ) ^ 2 ≠ 0 := by positivity
  calc
    _ ≤ ∑ k : Fin 2 → Fin L, (cellMass (fun x => |f x|) a (h / L) (Cell.childIndex z k)
        + cellMass (fun x => |f x|) a h z / (L : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have ht : |cellMass f a (h / L) (Cell.childIndex z k) -
          cellMass f a h z / (L : ℝ) ^ 2| ≤
          |cellMass f a (h / L) (Cell.childIndex z k)| +
            |cellMass f a h z / (L : ℝ) ^ 2| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le
          (cellMass f a (h / L) (Cell.childIndex z k)) (cellMass f a h z / (L : ℝ) ^ 2)
      refine ht.trans ?_
      rw [abs_div, abs_of_nonneg (sq_nonneg (L : ℝ))]
      exact add_le_add (abs_cellMass_le _ _ _) (div_le_div_of_nonneg_right
        (abs_cellMass_le _ _ _) (sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_childMass (by simpa only [Real.norm_eq_abs] using hf.norm)
        a hh hL, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
      simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, two_mul]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hLn]

private noncomputable def displacement (h : ℝ) (d : Lattice) : Amb 2 :=
  h • WithLp.toLp 2 (fun i => (d i : ℝ))

private theorem preimage_add_gridCell (a : Amb 2) (h : ℝ) (j k : Lattice) :
    (fun x => x + displacement h (j - k)) ⁻¹' gridCell a h j = gridCell a h k := by
  unfold gridCell
  rw [Cell.preimage_add_planeCell]
  congr 1
  ext i
  change a i + h * (j i : ℝ) - h * ((j i - k i : ℤ) : ℝ) =
    a i + h * (k i : ℝ)
  push_cast
  ring

private theorem cellMass_sub_le (f : Amb 2 → ℝ) (hf : Integrable f)
    (a : Amb 2) (h : ℝ) (j k : Lattice) :
    |cellMass f a h k - cellMass f a h j| ≤
      cellMass (fun x => |f (x + displacement h (j - k)) - f x|) a h k := by
  let v := displacement h (j - k)
  let p := measurePreserving_add_right (volume : Measure (Amb 2)) v
  have hm := p.setIntegral_preimage_emb (MeasurableEquiv.addRight v).measurableEmbedding
    f (gridCell a h j)
  change (∫ x in (fun x => x + displacement h (j - k)) ⁻¹' gridCell a h j, f (x + v)) =
    cellMass f a h j at hm
  rw [preimage_add_gridCell] at hm
  have hi : Integrable (fun x => f (x + v)) := hf.comp_add_right v
  rw [← abs_sub_comm, ← hm, cellMass, ← integral_sub hi.integrableOn hf.integrableOn]
  exact abs_cellMass_le _ _ _

private theorem pair_average_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (k : ι) :
    |g k - (∑ j, g j) / (Fintype.card ι : ℝ)| ≤
      (∑ j, |g k - g j|) / (Fintype.card ι : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he : g k - (∑ j, g j) / (Fintype.card ι : ℝ) =
      (∑ j, (g k - g j)) / (Fintype.card ι : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm _ (g k), sub_div, mul_div_cancel_right₀ _ hc.ne']
  rw [he, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le

private theorem childDiff_mem {L : ℕ} (z : Lattice) (j k : Fin 2 → Fin L) :
    Cell.childIndex z j - Cell.childIndex z k ∈
      Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ)) := by
  rw [Finset.mem_Icc]
  constructor <;> intro i
  all_goals
    have hj : ((j i : ℕ) : ℤ) < (L : ℤ) := by exact_mod_cast (j i).isLt
    have hk : ((k i : ℕ) : ℤ) < (L : ℤ) := by exact_mod_cast (k i).isLt
    simp only [Pi.sub_apply, Cell.childIndex]
    omega

private theorem displacement_norm_le {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L)
    {d : Lattice} (hd : d ∈ Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))) :
    ‖displacement (h / L) d‖ ≤ 2 * h := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hd
  have hδ : 0 < h / (L : ℝ) := by positivity
  have hsq : ‖displacement (h / L) d‖ ^ 2 ≤ 2 * h ^ 2 := by
    refine Cell.norm_sq_le_of_coords _ fun i => ?_
    have hi : |(d i : ℝ)| ≤ L := abs_le.mpr ⟨by exact_mod_cast hl i, by exact_mod_cast hu i⟩
    change |h / L * (d i : ℝ)| ≤ h
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left hi hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  nlinarith [norm_nonneg (displacement (h / L) d)]

private theorem sum_childIntegral_le {g : Amb 2 → ℝ} (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x)
    (a : Amb 2) {δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 0 < L) (s : Finset Lattice) :
    (∑ z ∈ s, ∑ k : Fin 2 → Fin L, cellMass g a δ (Cell.childIndex z k)) ≤ ∫ x, g x := by
  classical
  rw [← Finset.sum_product']
  let e : Lattice × (Fin 2 → Fin L) ↪ Lattice :=
    ⟨fun p => Cell.childIndex p.1 p.2, Cell.childIndex_injective hL⟩
  change (∑ p ∈ s ×ˢ Finset.univ, cellMass g a δ (e p)) ≤ _
  rw [← Finset.sum_map _ e (cellMass g a δ)]
  exact sum_gridIntegral_le hg hg0 a hδ _

private theorem partial_weight_variation (f : Amb 2 → ℝ) (hf : Integrable f)
    {V : ℝ} (hV : 0 ≤ V) (hv : HasTranslationVariation f V)
    (a : Amb 2) {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L) (s : Finset Lattice) :
    (∑ z ∈ s, ∑ k : Fin 2 → Fin L,
      |cellMass f a (h / L) (Cell.childIndex z k) - cellMass f a h z / (L : ℝ) ^ 2|) ≤
      18 * h * V := by
  classical
  let δ := h / (L : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D : Finset Lattice := Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))
  let cost := fun (d z : Lattice) (k : Fin 2 → Fin L) =>
    cellMass (fun x => |f (x + displacement δ d) - f x|) a δ (Cell.childIndex z k)
  have hcost (d z k) : 0 ≤ cost d z k := integral_nonneg fun _ => abs_nonneg _
  have hpair (z : Lattice) (k : Fin 2 → Fin L) :
      |cellMass f a δ (Cell.childIndex z k) - cellMass f a h z / (L : ℝ) ^ 2| ≤
        (∑ d ∈ D, cost d z k) / (L : ℝ) ^ 2 := by
    rw [← sum_childMass hf a hh hL z]
    let g := fun j : Fin 2 → Fin L => cellMass f a δ (Cell.childIndex z j)
    let : NeZero L := ⟨hL.ne'⟩
    have havg : |g k - (∑ j, g j) / (L : ℝ) ^ 2| ≤
        (∑ j, |g k - g j|) / (L : ℝ) ^ 2 := by
      simpa [Fintype.card_fun] using pair_average_bound g k
    refine havg.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    let e := fun j : Fin 2 → Fin L => Cell.childIndex z j - Cell.childIndex z k
    have he : Function.Injective e := fun j j' h => by
      have heq : Cell.childIndex z j = Cell.childIndex z j' := sub_left_inj.mp h
      exact congrArg Prod.snd
        (Cell.childIndex_injective hL (a₁ := (z, j)) (a₂ := (z, j')) heq)
    calc
      _ ≤ ∑ j : Fin 2 → Fin L, cost (e j) z k :=
        Finset.sum_le_sum fun j _ => cellMass_sub_le f hf a δ _ _
      _ = ∑ d ∈ Finset.univ.image e, cost d z k :=
        (Finset.sum_image (f := fun d => cost d z k) (fun _ _ _ _ h => he h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by
          intro d hd
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          exact childDiff_mem z j k)
        fun d _ _ => hcost d z k
  have hfixed (d : Lattice) (hd : d ∈ D) :
      (∑ z ∈ s, ∑ k : Fin 2 → Fin L, cost d z k) ≤ V * (2 * h) := by
    have hi : Integrable fun x => f (x + displacement δ d) :=
      hf.comp_add_right _
    have hg : Integrable fun x => |f (x + displacement δ d) - f x| :=
      (hi.sub hf).abs
    exact (sum_childIntegral_le hg (fun _ => abs_nonneg _) a hδ hL s).trans
      ((hv _).trans (mul_le_mul_of_nonneg_left (displacement_norm_le hh hL hd) hV))
  have hcard : (D.card : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
    have hc : D.card = (2 * L + 1) ^ 2 := by
      simp only [D, Pi.card_Icc, Int.card_Icc, Fin.prod_univ_two, ← pow_two]
      congr 1
      omega
    rw [hc]
    push_cast
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) * L + 1)
      (show (2 : ℝ) * L + 1 ≤ 3 * L by linarith) 2
    nlinarith only [h]
  calc
    _ ≤ ∑ z ∈ s, ∑ k : Fin 2 → Fin L, (∑ d ∈ D, cost d z k) / (L : ℝ) ^ 2 :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun k _ => hpair z k
    _ = (∑ d ∈ D, ∑ z ∈ s, ∑ k : Fin 2 → Fin L, cost d z k) / (L : ℝ) ^ 2 := by
      simp_rw [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2 → Fin L)))
        (t := D), Finset.sum_comm (s := s) (t := D)]
    _ ≤ (D.card : ℝ) * (V * (2 * h)) / (L : ℝ) ^ 2 := by
      gcongr
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hfixed
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ V * (2 * h))
      nlinarith only [h]

theorem CellPoincare.proof : CellPoincare.Stmt := by
  refine ⟨18, by norm_num, ?_⟩
  intro f hf V hV hv a h L hh hL
  dsimp only
  let weight := fun z => ∑ k : Fin 2 → Fin L,
    |cellMass f a (h / L) (Cell.childIndex z k) - cellMass f a h z / (L : ℝ) ^ 2|
  change Summable weight ∧ (∑' z, weight z) ≤ min (2 * (∫ x, |f x|)) (18 * h * V)
  have h0 : 0 ≤ weight := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 (s : Finset Lattice) : (∑ z ∈ s, weight z) ≤ 2 * (∫ x, |f x|) := by
    calc
      _ ≤ ∑ z ∈ s, 2 * cellMass (fun x => |f x|) a h z :=
        Finset.sum_le_sum fun z _ => childWeight_l1 hf a hh hL z
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_gridIntegral_le hf.abs
          (fun _ => abs_nonneg _) a hh s) (by norm_num)
  exact ⟨summable_of_sum_le h0 h1,
    le_min (Real.tsum_le_of_sum_le h0 h1)
      (Real.tsum_le_of_sum_le h0 (partial_weight_variation f hf hV hv a hh hL))⟩

end SigmaModel.Bg
