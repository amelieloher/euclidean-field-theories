module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Statements.Gap.Cuts
public import SigmaModel.Proofs.Gap.DirectInfluence.Influence
public import SigmaModel.Proofs.Gap.DirectInfluence.BoundarySum
public import SigmaModel.Proofs.Gap.Annulus.Chain
public import SigmaModel.Proofs.Gap.Annulus.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# GapRingEntropyBase: entropy of the central annulus at exponent one (P2:L5966–5974)

The two rings `Y` of GapRingEntropy enclose a band `I` which contains the central annulus.
Given `Y`, the conditional density on `I` depends on the other coordinates only through the
direct influence across the width `b` of the rings (GapDirectInfluence, GapBoundarySum).
The entropy chain across `Y` and the projection to the central annulus give the bound.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapRingEntropyBase

/-- The width of the rings beats any multiple of the radius. -/
private theorem exists_width {K c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ K * Real.exp (-c * b) ≤ ε := by
  have h : Filter.Tendsto (fun b : ℕ => K * Real.exp (-(c * b))) Filter.atTop (nhds (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul K
  rw [mul_zero] at h
  obtain ⟨b, hb, h1⟩ := ((h.eventually_le_const hε).and (Filter.eventually_ge_atTop 1)).exists
  exact ⟨b, h1, by rwa [neg_mul]⟩

/-- The direct influence bound as a comparison of exterior masses. -/
private theorem cross_of_direct {X : Type} [MeasurableSpace X]
    (v : VertexLaw X) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hinc : v.increments C c)
    (I O : v.Sites) (hIO : Disjoint I O) (x y : v.Array) (hxy : ∀ i ∉ O, x i = y i) :
    Real.exp (-v.energy x) * v.mass (Finset.univ \ I) y ≤
      Real.exp (interaction C c I O) *
        (Real.exp (-v.energy y) * v.mass (Finset.univ \ I) x) := by
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  obtain ⟨lo, hi, hlo, hmass⟩ := h.mass_bounds
  have hpos : ∀ (S : v.Sites) (z : v.Array), 0 < v.mass S z := fun S z =>
    hlo.trans_le (hmass S z).1
  have hcd : ∀ z : v.Array, v.conditionalDensity I (Finset.univ \ I) z =
      Real.exp (-v.energy z) / v.mass (Finset.univ \ I) z := by
    intro z
    unfold VertexLaw.conditionalDensity
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), GapAnnulus.mass_univ]
  have := (abs_le.mp (GapDirectInfluence.proof X v C c hC hc hinc I O I hIO subset_rfl
    x y hxy)).2
  rw [hcd, hcd] at this
  have hx := div_pos (Real.exp_pos (-v.energy x)) (hpos (Finset.univ \ I) x)
  have hy := div_pos (Real.exp_pos (-v.energy y)) (hpos (Finset.univ \ I) y)
  have h2 := (Real.log_le_iff_le_exp (div_pos hx hy)).mp this
  rw [div_le_iff₀ hy, ← mul_div_assoc, div_le_iff₀ (hpos _ _), div_mul_eq_mul_div,
    le_div_iff₀ (hpos _ _), mul_assoc] at h2
  exact h2

end GapRingEntropyBase

/-- P2:L5966–5974. -/
theorem GapRingEntropyBase.proof_of (rings : GapRingEntropy.Stmt) :
    GapRingEntropyBase.Stmt := by
  intro X _ _ F hreg hsel A hA ε hε
  have hreg' := hreg
  obtain ⟨C, c, hC, hc, hinc⟩ := hreg'
  obtain ⟨C', c', hC', hc', hsum⟩ := GapBoundarySum.proof C c hC hc
  obtain ⟨b, hb, hsmall⟩ := GapRingEntropyBase.exists_width
    (K := C' * (8 * (A + 2))) hc' (half_pos hε)
  obtain ⟨r₀, hr₀⟩ := rings X F hreg hsel b hb A hA (ε / 2) (half_pos hε)
  refine ⟨max r₀ (max 4 (12 * b)), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro j r hr D hD hw hlong S T hS hT q
  have hlong' : (D.longest : ℝ) ≤ A * r := by rwa [Real.rpow_one] at hlong
  have hr4 : 4 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hrb : 12 * b ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hdisj : Disjoint ((S ∪ T) ∪ ∅) ((D.expand r).sites \ D.sites) := by
    rw [Finset.union_empty, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_sdiff] at hx'
    rcases Finset.mem_union.mp hx with h | h
    · exact hx'.2 (hS h)
    · exact Finset.disjoint_left.mp hT h hx'.1
  obtain ⟨s, t, hs, _, hs6, ht6, _, htb, hst, hent⟩ :=
    hr₀ j r ((le_max_left _ _).trans hr) (by omega) D hD hw hlong' (S ∪ T) ∅ hdisj q q
  have hsb : s + b ≤ r / 4 := by omega
  have htr : 3 * r / 4 ≤ t := by omega
  have h : GapAnnulus.Bounded (F j) := ⟨C, (hinc j).2.1.1⟩
  have mono : ∀ {k l : ℕ}, k ≤ l → (D.expand k).sites ⊆ (D.expand l).sites :=
    fun h => GapAnnulus.expand_sites_mono D h
  set I := (D.expand (t - 1)).sites \ (D.expand (s + b - 1)).sites with hI
  set Y := D.ring s b ∪ D.ring t b with hY
  set O := Finset.univ \ (I ∪ Y) with hO
  have memI : ∀ x, x ∈ I ↔
      x ∈ (D.expand (t - 1)).sites ∧ x ∉ (D.expand (s + b - 1)).sites :=
    fun x => Finset.mem_sdiff
  have memY : ∀ x, x ∈ Y ↔
      (x ∈ (D.expand (s + b - 1)).sites ∧ x ∉ (D.expand (s - 1)).sites) ∨
      (x ∈ (D.expand (t + b - 1)).sites ∧ x ∉ (D.expand (t - 1)).sites) := by
    intro x
    simp only [hY, Rectangle.ring, Finset.mem_union, Finset.mem_sdiff]
  have hIY : Disjoint I Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [memI] at hx
    rcases (memY x).mp hy with hy | hy
    · exact hx.2 hy.1
    · exact hy.2 hx.1
  have hP : Disjoint (I ∪ Y) (S ∪ T) := by
    rw [Finset.disjoint_left]
    intro x hx hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have h0 : x ∈ (D.expand (s - 1)).sites := GapAnnulus.sites_subset_expand D _ (hS hp)
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ((memI x).mp hx).2 (mono (by omega) h0)
      · rcases (memY x).mp hx with hx | hx
        · exact hx.2 h0
        · exact hx.2 (mono (by omega) h0)
    · refine Finset.disjoint_left.mp hT hp ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact mono (by omega) ((memI x).mp hx).1
      · rcases (memY x).mp hx with hx | hx
        · exact mono (by omega) hx.1
        · exact mono (by omega) hx.1
  have hIO : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro x hx hxO
    exact (Finset.mem_sdiff.mp hxO).2 (Finset.mem_union_left _ hx)
  have hsep : ∀ x ∈ I, ∀ y ∈ O, b ≤ siteDist x y := by
    intro x hx y hy
    rw [memI] at hx
    have hyn := (Finset.mem_sdiff.mp hy).2
    rw [Finset.mem_union, not_or, memI, memY] at hyn
    by_contra hc
    by_cases h0 : y ∈ (D.expand (s - 1)).sites
    · exact hx.2 (mono (by omega)
        (GapAnnulus.mem_expand_add D (m := siteDist x y) h0 le_rfl))
    · have hfar : y ∉ (D.expand (t + b - 1)).sites := by
        intro h1
        by_cases h2 : y ∈ (D.expand (s + b - 1)).sites
        · exact hyn.2 (Or.inl ⟨h2, h0⟩)
        by_cases h3 : y ∈ (D.expand (t - 1)).sites
        · exact hyn.1 ⟨h3, h2⟩
        · exact hyn.2 (Or.inr ⟨h1, h3⟩)
      exact hfar (mono (by omega) (GapAnnulus.mem_expand_add D (m := siteDist x y) (x := y)
        hx.1 (GapAnnulus.siteDist_symm y x).le))
  have hcard : ((boundary I).card : ℝ) ≤ 8 * (A + 2) * r := by
    have h1 := GapAnnulus.card_boundary_band_le D (m := s + b - 1) (n := t - 1)
      (by omega) (by omega)
    have h2 : (boundary I).card ≤ 8 * D.longest + 16 * r := by
      have hW : D.width ≤ D.longest := le_max_left _ _
      have hH : D.height ≤ D.longest := le_max_right _ _
      exact h1.trans (by omega)
    have h3 : ((boundary I).card : ℝ) ≤ 8 * (D.longest : ℝ) + 16 * (r : ℝ) := by
      exact_mod_cast h2
    calc ((boundary I).card : ℝ) ≤ 8 * (D.longest : ℝ) + 16 * (r : ℝ) := h3
      _ ≤ 8 * (A * r) + 16 * (r : ℝ) := by gcongr
      _ = 8 * (A + 2) * r := by ring
  set Δ := interaction C c I O with hΔdef
  have hΔ0 : 0 ≤ Δ :=
    mul_nonneg hC.le (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hΔ : Δ ≤ ε / 2 * r := by
    refine (hsum (F j).w (hinc j).1 I O hIO b hsep).trans ?_
    calc C' * ((boundary I).card : ℝ) * Real.exp (-c' * b)
        ≤ C' * (8 * (A + 2) * r) * Real.exp (-c' * b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC'.le) (Real.exp_pos _).le
      _ = C' * (8 * (A + 2)) * Real.exp (-c' * b) * r := by ring
      _ ≤ ε / 2 * r := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg r)
  have hchain := h.klDiv_chain hIY hP q hΔ0 (fun x y hxy =>
    GapRingEntropyBase.cross_of_direct (F j) hC hc (hinc j).2.1 I O hIO x y hxy)
  have hsub : D.central r ⊆ I ∪ Y := by
    intro x hx
    refine Finset.mem_union_left _ ((memI x).mpr ?_)
    unfold Rectangle.central Rectangle.ring at hx
    rw [Finset.mem_sdiff] at hx
    exact ⟨mono (by omega) hx.1, fun hc => hx.2 (mono (by omega) hc)⟩
  have hm : Measurable (fun (f : (I ∪ Y : (F j).Sites) → X) (x : D.central r) =>
      f ⟨x.1, hsub x.2⟩) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply _
  have hcomp : ∀ μ : Measure (F j).Array, marginal μ (D.central r) =
      (marginal μ (I ∪ Y)).map (fun f x => f ⟨x.1, hsub x.2⟩) := by
    intro μ
    rw [marginal, marginal, Measure.map_map hm (measurable_pi_iff.mpr fun x =>
      measurable_pi_apply _)]
    rfl
  have := h.isProbability_given (S ∪ T) q
  have := h.isProbability_law
  have hres : ∀ μ : Measure (F j).Array, IsProbabilityMeasure μ →
      IsFiniteMeasure (marginal μ (I ∪ Y)) := by
    intro μ _
    unfold marginal
    infer_instance
  have := hres ((F j).given (S ∪ T) q) inferInstance
  have := hres (F j).law inferInstance
  rw [GapAnnulus.given_empty] at hent
  change klDiv (marginal ((F j).given (S ∪ T) q) Y) (marginal (F j).law Y) ≤
    ENNReal.ofReal (ε / 2 * r) at hent
  change klDiv (marginal ((F j).given (S ∪ T) q) (D.central r))
    (marginal (F j).law (D.central r)) ≤ ENNReal.ofReal (ε * r)
  rw [hcomp, hcomp]
  refine (klDiv_map_le _ _ hm).trans (hchain.trans ?_)
  refine (add_le_add hent (ENNReal.ofReal_le_ofReal hΔ)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SigmaModel
