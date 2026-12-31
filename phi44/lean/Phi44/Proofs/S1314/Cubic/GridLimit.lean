module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Riemann sums over torus momentum indices

The regular, cut-off Riemann sum in Lemma 13.10 (paper line 4861).
Coordinates are divided by (2\pi), so the normalized momentum measure is
ordinary volume on the unit cube.
-/

open Filter MeasureTheory
open scoped Topology Pointwise

namespace Phi44.Proofs

private abbrev unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ico 0 1

private def integerGrid (d : ℕ) : Set (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

private noncomputable def gridPoint {d N : ℕ} (a : Fin d → Fin N) : Fin d → ℝ :=
  fun i => (a i).val / (N : ℝ)

private theorem gridPoint_mem {d N : ℕ} [NeZero N] (a : Fin d → Fin N) :
    gridPoint a ∈ unitCube d ∩ (N : ℝ)⁻¹ • integerGrid d := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  constructor
  · intro i _
    exact ⟨by unfold gridPoint; positivity, (div_lt_one hn).2 (by exact_mod_cast (a i).isLt)⟩
  · apply (BoxIntegral.unitPartition.mem_smul_span_iff (n := N)).mpr
    intro i
    refine ⟨(a i).val, ?_⟩
    change ((a i).val : ℝ) = N * ((a i).val / (N : ℝ))
    rw [mul_comm, div_mul_cancel₀ _ hn.ne']

private noncomputable def unitGridEquiv (d N : ℕ) [NeZero N] :
    (Fin d → Fin N) ≃ ↥(unitCube d ∩ (N : ℝ)⁻¹ • integerGrid d) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  refine Equiv.ofBijective (fun a => ⟨gridPoint a, gridPoint_mem a⟩) ⟨?_, ?_⟩
  · intro a b hab
    funext i
    apply Fin.ext
    have hh := congrFun (congrArg Subtype.val hab) i
    change ((a i).val : ℝ) / N = ((b i).val : ℝ) / N at hh
    exact_mod_cast (div_left_inj' hn.ne').mp hh
  · intro x
    have hgrid := (BoxIntegral.unitPartition.mem_smul_span_iff (n := N)).mp x.2.2
    choose z hz using hgrid
    have hz' (i : Fin d) : (z i : ℝ) = N * x.val i := hz i
    have hz_nonneg (i : Fin d) : 0 ≤ z i := by
      exact_mod_cast (show 0 ≤ (z i : ℝ) by rw [hz']; exact mul_nonneg hn.le (x.2.1 i (Set.mem_univ _)).1)
    have hz_lt (i : Fin d) : z i < (N : ℤ) := by
      exact_mod_cast (show (z i : ℝ) < (N : ℝ) by
        rw [hz']
        simpa only [mul_one] using mul_lt_mul_of_pos_left (x.2.1 i (Set.mem_univ _)).2 hn)
    let a (i : Fin d) : Fin N := ⟨(z i).toNat, by
      have := hz_lt i
      have := hz_nonneg i
      omega⟩
    refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
    change (((z i).toNat : ℕ) : ℝ) / N = x.val i
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hz_nonneg i)]
    exact (div_eq_iff hn.ne').2 ((hz' i).trans (mul_comm _ _))

/-- The uniform-grid quadrature of a continuous regular part converges to
its integral in normalized momenta. The two momentum variables of the
cubic integral use `d = 8`. -/
public theorem torus_fin_grid_tendsto {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ a : Fin d → Fin N, f (fun i => (a i).val / (N : ℝ))) / (N : ℝ) ^ d)
      atTop (𝓝 (∫ x in Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1), f x)) := by
  have hb : Bornology.IsBounded (unitCube d) := by
    refine (isCompact_Icc (a := fun _ : Fin d => (0 : ℝ)) (b := fun _ => 1)).isBounded.subset ?_
    intro x hx
    exact ⟨fun i => (hx i (Set.mem_univ _)).1, fun i => (hx i (Set.mem_univ _)).2.le⟩
  have hm : MeasurableSet (unitCube d) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hnull : volume (frontier (unitCube d)) = 0 := Set.OrdConnected.null_frontier inferInstance
  have h := tendsto_tsum_div_pow_atTop_integral (unitCube d) f hf hb hm hnull
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  let : NeZero N := ⟨hN.ne'⟩
  change (∑' x : ↥(unitCube d ∩ (N : ℝ)⁻¹ • integerGrid d), f x) / (N : ℝ) ^ Fintype.card (Fin d) =
    (∑ a : Fin d → Fin N, f (gridPoint a)) / (N : ℝ) ^ d
  rw [Fintype.card_fin, ← (unitGridEquiv d N).tsum_eq (fun x => f x), tsum_fintype]
  rfl

private theorem unitCube_subset_closed (d : ℕ) :
    unitCube d ⊆ Set.Icc (fun _ => 0) (fun _ => 1) :=
  fun _ hx => ⟨fun i => (hx i (Set.mem_univ _)).1, fun i => (hx i (Set.mem_univ _)).2.le⟩

private theorem unitCube_volume (d : ℕ) : volume (unitCube d) = 1 := by
  rw [volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

private theorem gridAverage_sub_le {d N : ℕ} (hN : 0 < N)
    (f g : (Fin d → ℝ) → ℝ) {r : ℝ} (h : ∀ x ∈ unitCube d, |f x - g x| ≤ r) :
    |(∑ a : Fin d → Fin N, f (gridPoint a)) / (N : ℝ) ^ d -
      (∑ a : Fin d → Fin N, g (gridPoint a)) / (N : ℝ) ^ d| ≤ r := by
  let : NeZero N := ⟨hN.ne'⟩
  have hn : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN) _
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ a : Fin d → Fin N, |f (gridPoint a) - g (gridPoint a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d → Fin N, r := Finset.sum_le_sum fun a _ => h _ (gridPoint_mem a).1
    _ = r * (N : ℝ) ^ d := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_pow, mul_comm]

/-- For jointly continuous cut-off summands the momentum Riemann sum
converges uniformly on compact sets of rate and stiffness parameters. -/
public theorem torus_fin_grid_uniform {P : Type*} [PseudoMetricSpace P]
    {s : Set P} (hs : IsCompact s) {d : ℕ}
    (f : P × (Fin d → ℝ) → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ s,
      |(∑ a : Fin d → Fin N, f (p, fun i => (a i).val / (N : ℝ))) / (N : ℝ) ^ d -
        ∫ x in Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1), f (p, x)| < ε := by
  classical
  let K : Set (Fin d → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)
  let A (N : ℕ) (p : P) := (∑ a : Fin d → Fin N, f (p, gridPoint a)) / (N : ℝ) ^ d
  let B (p : P) := ∫ x in unitCube d, f (p, x)
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod (isCompact_Icc : IsCompact K)).uniformContinuousOn_of_continuous hf.continuousOn) r hr
  obtain ⟨centers, hsub, hfin, hcover⟩ := hs.finite_cover_balls hδ
  have hpoint (p : P) : ∀ᶠ N : ℕ in atTop, |A N p - B p| < r := by
    have hc : Continuous fun x => f (p, x) := hf.comp (continuous_const.prodMk continuous_id)
    filter_upwards [Metric.tendsto_nhds.mp (torus_fin_grid_tendsto hc) r hr] with N hN
    rw [Real.dist_eq] at hN
    exact hN
  have hevent : ∀ᶠ N : ℕ in atTop, ∀ p ∈ hfin.toFinset, |A N p - B p| < r :=
    (eventually_all_finset _).2 fun p _ => hpoint p
  filter_upwards [eventually_gt_atTop (0 : ℕ), hevent] with N hN happrox p hp
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp (hcover hp)
  have hclose (x : Fin d → ℝ) (hx : x ∈ unitCube d) : |f (p, x) - f (c, x)| ≤ r := by
    have hxK := unitCube_subset_closed d hx
    apply le_of_lt
    rw [← Real.dist_eq]
    exact hδf (p, x) (Set.mk_mem_prod hp hxK) (c, x) (Set.mk_mem_prod (hsub hc) hxK) (by
      rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist p c)]
      exact hpc)
  have hAB : |A N p - A N c| ≤ r := gridAverage_sub_le hN (fun x => f (p, x)) (fun x => f (c, x)) hclose
  have hInt (c : P) : IntegrableOn (fun x => f (c, x)) (unitCube d) volume :=
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact K) |>.mono_set (unitCube_subset_closed d)
  have hBB : |B c - B p| ≤ r := by
    rw [abs_sub_comm]
    unfold B
    rw [← integral_sub (hInt p) (hInt c), ← Real.norm_eq_abs]
    let : IsFiniteMeasure (volume.restrict (unitCube d)) :=
      ⟨by rw [Measure.restrict_apply_univ, unitCube_volume]; exact ENNReal.one_lt_top⟩
    have hex : ∀ᵐ x ∂volume.restrict (unitCube d), ‖f (p, x) - f (c, x)‖ ≤ r := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
      rw [Real.norm_eq_abs]
      exact hclose x hx
    have h := norm_integral_le_of_norm_le_const hex
    rwa [measureReal_def, Measure.restrict_apply_univ, unitCube_volume, ENNReal.toReal_one, mul_one] at h
  change |A N p - B p| < ε
  calc
    _ = |(A N p - A N c) + ((A N c - B c) + (B c - B p))| := by ring_nf
    _ ≤ |A N p - A N c| + (|A N c - B c| + |B c - B p|) :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ < ε := by
      have hh := happrox c (hfin.mem_toFinset.mpr hc)
      dsimp [r] at hAB hh hBB
      linarith only [hAB, hh, hBB, hε]

end Phi44.Proofs
