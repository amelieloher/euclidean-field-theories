module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Gluing local ambient extensions for `FormAverageSmooth` (L228–L231). -/

public section

open Set Filter Function

namespace SigmaModel.Bg.HaarAverage

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

/-- Local ambient extensions on a compact set give a single global smooth extension. -/
theorem extend_from_compact {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E} (hK : IsCompact K) (F : E → V)
    (hF : ∀ x ∈ K, ∃ (U : Set E) (f : E → V), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ EqOn f F (K ∩ U)) :
    ∃ G : E → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ EqOn G F K := by
  classical
  choose U f ho hx hs he using fun x : K => hF x x.2
  have hbump (x : K) : ∃ b : E → ℝ, tsupport b ⊆ U x ∧
      ContDiff ℝ smoothOrder b ∧ (∀ y, 0 ≤ b y) ∧ b x = 1 := by
    obtain ⟨b, hb, -, hbs, hbr, hb1⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((ho x).mem_nhds (hx x))
    exact ⟨b, hb, hbs, fun y => (hbr (mem_range_self y)).1, hb1⟩
  choose b hb hbs hbn hb1 using hbump
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => support (b x))
    (fun x => (hbs x).continuous.isOpen_support)
    (fun x h => mem_iUnion.2 ⟨⟨x, h⟩, by simp [hb1]⟩)
  obtain ⟨c, hc, hcs, hcn⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq
    (n := (⊤ : ℕ∞))
  let d (y : E) := (∑ x ∈ t, b x y) + c y
  have hpos (y : E) : 0 < d y := by
    have hn : 0 ≤ ∑ x ∈ t, b x y := Finset.sum_nonneg fun x _ => hbn x y
    have hcy : 0 ≤ c y := (hcn (mem_range_self y)).1
    by_cases hy : y ∈ K
    · obtain ⟨x, hx', hxy⟩ := mem_iUnion₂.1 (ht hy)
      exact add_pos_of_pos_of_nonneg
        ((lt_of_le_of_ne (hbn x y) (mem_support.1 hxy).symm).trans_le
          (Finset.single_le_sum (fun j _ => hbn j y) hx')) hcy
    · exact add_pos_of_nonneg_of_pos hn (lt_of_le_of_ne hcy
        (mem_support.1 (show y ∈ support c by rw [hc]; exact hy)).symm)
  have hd : ContDiff ℝ smoothOrder d :=
    (ContDiff.sum fun x _ => hbs x).add hcs
  have hprod (x : K) : ContDiff ℝ smoothOrder (fun y => b x y • f x y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U x
    · exact (hbs x).contDiffAt.smul ((hs x).contDiffAt ((ho x).mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      have hclosed : IsClosed (tsupport (b x)) := isClosed_closure
      filter_upwards [hclosed.isOpen_compl.mem_nhds (fun h => hy (hb x h))] with z hz
      rw [notMem_support.mp (fun h => hz (subset_tsupport _ h)), zero_smul]
  refine ⟨fun y => (d y)⁻¹ • ∑ x ∈ t, b x y • f x y,
    (hd.inv fun y => (hpos y).ne').smul (ContDiff.sum fun x _ => hprod x), ?_⟩
  intro y hy
  have hcy : c y = 0 := notMem_support.mp (fun h => (show y ∈ Kᶜ from hc ▸ h) hy)
  have hterm (x : K) : b x y • f x y = b x y • F y := by
    by_cases h : y ∈ support (b x)
    · rw [he x ⟨hy, hb x (subset_tsupport _ h)⟩]
    · rw [notMem_support.mp h, zero_smul, zero_smul]
  simp only [hterm, ← Finset.sum_smul]
  have hdy : d y = ∑ x ∈ t, b x y := by simp [d, hcy]
  rw [← hdy, smul_smul, inv_mul_cancel₀ (hpos y).ne', one_smul]

end SigmaModel.Bg.HaarAverage
