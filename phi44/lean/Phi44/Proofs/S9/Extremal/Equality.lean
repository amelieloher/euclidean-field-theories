module

public import Phi44.Proofs.S9.Extremal.Order
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Ordered probability laws with equal first moments, phi44.tex line 2793. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Extremal

private def upperRays : Set (Set ℝ) := insert Set.univ (Set.range Set.Ioi)

private theorem upperRays_univ : Set.univ ∈ upperRays := Set.mem_insert _ _

private theorem upperRays_piSystem : IsPiSystem upperRays := by
  intro S hS T hT _
  rcases hS with rfl | ⟨s, rfl⟩
  · simpa only [Set.univ_inter] using hT
  rcases hT with rfl | ⟨t, rfl⟩
  · exact Set.inter_univ _ ▸ Set.mem_insert_of_mem _ ⟨s, rfl⟩
  · exact Set.mem_insert_of_mem _ ⟨max s t, Set.Ioi_inter_Ioi.symm⟩

private theorem upperRays_generates : MeasurableSpace.generateFrom upperRays = borel ℝ := by
  rw [borel_eq_generateFrom_Ioi]
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_mono (Set.subset_insert _ _))
  apply MeasurableSpace.generateFrom_le
  intro S hS
  rcases hS with rfl | hS
  · exact MeasurableSet.univ
  · exact MeasurableSpace.measurableSet_generateFrom hS

private theorem upperRectangles_generate :
    MeasurableSpace.generateFrom (squareCylinders (fun _ : Site => upperRays)) =
      (inferInstance : MeasurableSpace Field) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro E ⟨s, t, ht, rfl⟩
    refine MeasurableSet.pi s.countable_toSet fun x _ => ?_
    have h := Set.mem_univ_pi.mp ht x
    rcases h with he | ⟨a, he⟩
    · rw [he]
      exact MeasurableSet.univ
    · rw [← he]
      exact measurableSet_Ioi
  · change MeasurableSpace.pi ≤ _
    refine iSup_le fun x => ?_
    change MeasurableSpace.comap (fun z : Field => z x) (borel ℝ) ≤ _
    rw [← upperRays_generates, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨T, hT, rfl⟩
    classical
    refine ⟨{x}, fun y => if y = x then T else Set.univ, Set.mem_univ_pi.mpr ?_, ?_⟩
    · intro y
      by_cases hy : y = x
      · exact ite_eq_left hy ▸ hT
      · exact ite_eq_right hy ▸ upperRays_univ
    · simp [Set.singleton_pi]

private noncomputable def ramp (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((n : ℝ) * (x - a)))

private theorem ramp_nonneg (a : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ ramp a n x :=
  le_min zero_le_one (le_max_left _ _)

private theorem ramp_le_one (a : ℝ) (n : ℕ) (x : ℝ) : ramp a n x ≤ 1 :=
  min_le_left _ _

private theorem ramp_monotone (a : ℝ) (n : ℕ) : Monotone (ramp a n) := by
  intro x y hxy
  unfold ramp
  gcongr

private theorem ramp_continuous (a : ℝ) (n : ℕ) : Continuous (ramp a n) := by
  unfold ramp
  fun_prop

private theorem ramp_eventually (a x : ℝ) :
    ∀ᶠ n in atTop, ramp a n x = Set.indicator (Set.Ioi a) (fun _ => (1 : ℝ)) x := by
  by_cases hx : a < x
  · obtain ⟨k, hk⟩ := exists_nat_ge ((x - a)⁻¹)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h : 1 ≤ (n : ℝ) * (x - a) := by
      have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← div_le_iff₀ (sub_pos.mpr hx)]
      exact (by simpa only [one_div] using hk.trans hk')
    rw [Set.indicator_of_mem (s := Set.Ioi a) hx, ramp, min_eq_left (h.trans (le_max_right _ _))]
  · have hh (n : ℕ) : (n : ℝ) * (x - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt hx))
    exact Eventually.of_forall fun n => by
      rw [Set.indicator_of_notMem (s := Set.Ioi a) hx, ramp, max_eq_left (hh n), min_eq_right zero_le_one]

private theorem ramp_increment (a : ℝ) (n : ℕ) {z w : ℝ} (h : z ≤ w) :
    ramp a n w - ramp a n z ≤ (n : ℝ) * (w - z) := by
  let d := (n : ℝ) * (w - z)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)
  have he : (n : ℝ) * (w - a) = (n : ℝ) * (z - a) + d := by dsimp only [d]; ring
  apply sub_le_iff_le_add.mpr
  unfold ramp
  rw [add_comm, ← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right hd) ?_
  rw [he]
  refine max_le (add_nonneg (le_max_left _ _) hd) ?_
  exact add_le_add_left (le_max_right (0 : ℝ) ((n : ℝ) * (z - a))) d

private theorem product_increment {ι : Type*} (S : Finset ι) (v w : ι → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hvw : ∀ i ∈ S, v i ≤ w i) (hw : ∀ i ∈ S, w i ≤ 1) :
    (∏ i ∈ S, w i) - (∏ i ∈ S, v i) ≤ ∑ i ∈ S, (w i - v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hvS i (hi : i ∈ S) := hv i (Finset.mem_insert_of_mem hi)
    have hrel i (hi : i ∈ S) := hvw i (Finset.mem_insert_of_mem hi)
    have hwS i (hi : i ∈ S) := hw i (Finset.mem_insert_of_mem hi)
    have hh := ih hvS hrel hwS
    have hp : (∏ i ∈ S, v i) ≤ ∏ i ∈ S, w i := Finset.prod_le_prod₀ hvS hrel
    have hw' : (∏ i ∈ S, w i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => (hvS i hi).trans (hrel i hi)) hwS
    have hjm : v j ≤ w j := hvw j (Finset.mem_insert_self _ _)
    have hj1 : v j ≤ 1 := hjm.trans (hw j (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    calc
      _ = (w j - v j) * (∏ i ∈ S, w i) + v j * ((∏ i ∈ S, w i) - (∏ i ∈ S, v i)) := by ring
      _ ≤ (w j - v j) + ((∏ i ∈ S, w i) - (∏ i ∈ S, v i)) :=
        add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hjm) hw')
          (mul_le_of_le_one_left (sub_nonneg.mpr hp) hj1)
      _ ≤ _ := add_le_add_right hh _

private theorem upperRectangle_eq_of_order {μ ν : Measure Field}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : StochasticLE μ ν)
    (hμ : ∀ x : Site, Integrable (fun φ => φ x) μ)
    (hν : ∀ x : Site, Integrable (fun φ => φ x) ν)
    (hmean : ∀ x : Site, (∫ φ, φ x ∂μ) = ∫ φ, φ x ∂ν)
    (s : Finset Site) (a : Site → ℝ) :
    μ ((s : Set Site).pi (fun x => Set.Ioi (a x))) =
      ν ((s : Set Site).pi (fun x => Set.Ioi (a x))) := by
  let F (n : ℕ) (z : s → ℝ) := ∏ x : s, ramp (a x) n (z x)
  let E := (s : Set Site).pi (fun x => Set.Ioi (a x))
  have hE : MeasurableSet E := MeasurableSet.pi s.countable_toSet fun _ _ => measurableSet_Ioi
  have hc (n : ℕ) : Continuous (F n) :=
    continuous_finsetProd _ fun _ _ => (ramp_continuous _ _).comp (continuous_apply _)
  have hm (n : ℕ) : Monotone (F n) := fun _ _ hxy =>
    Finset.prod_le_prod₀ (fun _ _ => ramp_nonneg _ _ _) fun x _ => ramp_monotone _ _ (hxy x)
  have hb (n : ℕ) (z : s → ℝ) : |F n z| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => ramp_nonneg _ _ _)]
    exact Finset.prod_le_one₀ (fun _ _ => ramp_nonneg _ _ _) (fun _ _ => ramp_le_one _ _ _)
  have he (φ : Field) : ∀ᶠ n in atTop, F n (restrictTo s φ) = E.indicator (fun _ => 1) φ := by
    have hpts : ∀ᶠ n in atTop, ∀ x : s,
        ramp (a x) n (φ x) = (Set.Ioi (a x)).indicator (fun _ => (1 : ℝ)) (φ x) :=
      eventually_all.mpr fun x => ramp_eventually (a x) (φ x)
    filter_upwards [hpts] with n hn
    by_cases hφ : φ ∈ E
    · rw [Set.indicator_of_mem hφ]
      unfold F
      simp only [restrictTo, hn, Set.indicator_of_mem (hφ _ (Subtype.property _)),
        Finset.prod_const_one]
    · rw [Set.indicator_of_notMem hφ]
      have hbad : ∃ x ∈ s, φ x ∉ Set.Ioi (a x) := by
        by_contra! h
        exact hφ (Set.mem_pi.mpr h)
      obtain ⟨x, hx, hx'⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : s))
        ((hn ⟨x, hx⟩).trans (Set.indicator_of_notMem hx' _))
  have hlim (P : Measure Field) [IsProbabilityMeasure P] :
      Tendsto (fun n => ∫ φ, F n (restrictTo s φ) ∂P) atTop (𝓝 (P.real E)) := by
    rw [← integral_indicator_one hE]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hc n).measurable.comp
        (Measurable.of_eval fun x => measurable_pi_apply x.val)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => ?_)
    · rw [Real.norm_eq_abs]
      exact hb n (restrictTo s φ)
    · exact tendsto_const_nhds.congr' ((he φ).mono fun _ hn => hn.symm)
  have hval (n : ℕ) : (∫ φ, F n (restrictTo s φ) ∂μ) = ∫ φ, F n (restrictTo s φ) ∂ν := by
    let L (z : s → ℝ) := ∑ x : s, (n : ℝ) * z x
    have hcL : Continuous L := continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
    have hmono : Monotone (fun z => L z - F n z) := by
      intro z w hzw
      have hh := product_increment Finset.univ
        (fun x : s => ramp (a x) n (z x)) (fun x : s => ramp (a x) n (w x))
        (fun _ _ => ramp_nonneg _ _ _) (fun x _ => ramp_monotone _ _ (hzw x))
        (fun _ _ => ramp_le_one _ _ _)
      have hd : (∑ x : s, (ramp (a x) n (w x) - ramp (a x) n (z x))) ≤ L w - L z := by
        unfold L
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x _
        rw [← mul_sub]
        exact ramp_increment (a x) n (hzw x)
      change L z - F n z ≤ L w - F n w
      linarith only [show F n w - F n z ≤ L w - L z from hh.trans hd]
    have hLi (ρ : Measure Field) (hx : ∀ x : Site, Integrable (fun φ => φ x) ρ) :
        Integrable (fun φ => L (restrictTo s φ)) ρ := by
      exact integrable_finsetSum (Finset.univ : Finset s) (fun x _ => (hx x).const_mul (n : ℝ))
    have hFi (ρ : Measure Field) [IsProbabilityMeasure ρ] :
        Integrable (fun φ => F n (restrictTo s φ)) ρ := by
      apply Integrable.of_bound ((hc n).measurable.comp
        (Measurable.of_eval fun x => measurable_pi_apply x.val)).aestronglyMeasurable 1
      exact ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hb n (restrictTo s φ)
    have hL (ρ : Measure Field) (hx : ∀ x : Site, Integrable (fun φ => φ x) ρ) :
        (∫ φ, L (restrictTo s φ) ∂ρ) = ∑ x : s, (n : ℝ) * ∫ φ, φ x ∂ρ := by
      unfold L restrictTo
      rw [integral_finsetSum _ (fun x : s => fun _ => (hx x).const_mul (n : ℝ))]
      simp only [integral_const_mul]
    have hh := cylinder_order_integral hμν s (F := fun z => L z - F n z)
      (hcL.sub (hc n)) hmono ((hLi μ hμ).sub (hFi μ)) ((hLi ν hν).sub (hFi ν))
    rw [integral_sub (hLi μ hμ) (hFi μ), integral_sub (hLi ν hν) (hFi ν), hL μ hμ, hL ν hν] at hh
    simp only [hmean] at hh
    exact le_antisymm (hμν _ _ (hc n) (hm n) ⟨1, hb n⟩) (by linarith only [hh])
  have hreal := tendsto_nhds_unique (hlim μ) ((hlim ν).congr fun n => (hval n).symm)
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _) |>.mp hreal

/-- Ordered laws with equal first moments agree, as in phi44.tex line 2793. -/
public theorem eq_of_order_and_means {μ ν : Measure Field}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : StochasticLE μ ν)
    (hμ : ∀ x : Site, Integrable (fun φ => φ x) μ)
    (hν : ∀ x : Site, Integrable (fun φ => φ x) ν)
    (hmean : ∀ x : Site, (∫ φ, φ x ∂μ) = ∫ φ, φ x ∂ν) : μ = ν := by
  let C := squareCylinders (fun _ : Site => upperRays)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    upperRectangles_generate.symm
    (isPiSystem_squareCylinders (fun _ => upperRays_piSystem) (fun _ => upperRays_univ))
    ?_ (fun _ => ?_) (fun _ => measure_ne_top _ _) ?_
  · ext f
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr ⟨0, Set.mem_univ _⟩⟩
  · exact ⟨∅, fun _ => Set.univ, by simp only [Set.mem_univ_pi]; exact fun _ => upperRays_univ,
      by ext φ; simp only [Set.mem_univ, Set.mem_pi, implies_true]⟩
  · rintro E ⟨s, t, ht, rfl⟩
    classical
    let s' := s.filter (fun x => t x ≠ Set.univ)
    have h (x : Site) (hx : x ∈ s') : ∃ a : ℝ, t x = Set.Ioi a := by
      have htx := Set.mem_univ_pi.mp ht x
      rcases htx with he | ⟨a, ha⟩
      · exact ((Finset.mem_filter.mp hx).2 he).elim
      · exact ⟨a, ha.symm⟩
    let a (x : Site) : ℝ := if hx : x ∈ s' then (h x hx).choose else 0
    have hE : (s : Set Site).pi t = (s' : Set Site).pi (fun x => Set.Ioi (a x)) := by
      ext φ
      simp only [Set.mem_pi, Finset.mem_coe]
      constructor
      · intro hf x hx
        rw [show Set.Ioi (a x) = t x by simpa only [a, dite_eq_left hx] using (h x hx).choose_spec.symm]
        exact hf x (Finset.mem_filter.mp hx).1
      · intro hf x hx
        by_cases hu : t x = Set.univ
        · rw [hu]
          exact Set.mem_univ _
        · have hx' : x ∈ s' := Finset.mem_filter.mpr ⟨hx, hu⟩
          simpa only [a, dite_eq_left hx', ← (h x hx').choose_spec] using hf x hx'
    rw [hE]
    exact upperRectangle_eq_of_order hμν hμ hν hmean s' a

end Phi44.Proofs.Extremal
