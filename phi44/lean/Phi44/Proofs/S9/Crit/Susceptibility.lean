module

public import Phi44.Proofs.S9.Crit.BoxComparison
public import Phi44.Proofs.S9.Crit.LocalLimit

/-! The finite susceptibility bound above the phase boundary, paper line 2888,
and its monotonicity in the bare mass, paper line 2898. -/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem box_eventually_contains (s : Finset Site) : ∀ᶠ r in atTop, s ⊆ box r := by
  classical
  have hx (x : Site) : ∀ᶠ r in atTop, x ∈ box r := by
    filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i => (x i).natAbs)] with r hr
    rw [box, Fintype.mem_piFinset]
    intro i
    have hi : (x i).natAbs ≤ r := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hr
    exact mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hi))
  exact (eventually_all_finset s).2 fun x _ => hx x

/-- An eventual torus susceptibility bound passes to the free state. -/
public theorem critical_susceptibility_le
    (hd : DataGibbsIsProbability.Stmt) (hp : PressureLimit.Stmt) (hGKS : GriffithsGinibre.Stmt)
    (hfree : FreeStateLaw.Stmt) (hnn : FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    {g : ℝ} (hg : 0 < g) (mass B : ℝ)
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop)
    (hB : ∀ᶠ M in atTop, ∑ z, ∫ φ, φ 0 * φ z ∂torusGibbs (L M) mass g ≤ B) :
    susceptibility g mass ≤ ENNReal.ofReal B := by
  have hfree' := (hfree g hg mass).2.2
  have hpos := hnn g hg mass (freeState g mass) (hfree g hg mass).1 hfree'
  rw [susceptibility, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hpos x)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto
    (tendsto_finsetSum s fun x _ => (critical_two_point_limit hfree'.2 0 x).2.2)
  filter_upwards [box_eventually_contains s] with r hr
  have hlarge : ∀ᶠ M in atTop, 2 * r < L M :=
    (tendsto_atTop.1 hL (2 * r + 1)).mono fun _ hm => hm
  obtain ⟨M, hM, hBM⟩ := (hlarge.and hB).exists
  exact (critical_box_sum_le_torus hM hd hp hGKS hg mass s hr).trans hBM

/-- Susceptibility is antitone by comparison of the finite-box moments. -/
public theorem critical_susceptibility_antitone (hGKS : GriffithsGinibre.Stmt)
    (hfree : FreeStateLaw.Stmt) {g : ℝ} (hg : 0 < g) : Antitone (susceptibility g) := by
  intro a b hab
  unfold susceptibility
  apply ENNReal.tsum_le_tsum
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto
    (critical_two_point_limit (hfree g hg b).2.2.2 0 x).2.2
    (critical_two_point_limit (hfree g hg a).2.2.2 0 x).2.2
  apply Eventually.of_forall
  intro r
  have h := ((hGKS g hg).2 (box r) (SiteData.uniform a 0) (SiteData.uniform b 0) 2 ![0, x]
    (fun _ => le_rfl) (fun _ _ => zero_le_one)).2.2 (fun _ => hab) (fun _ => rfl) (fun _ _ => rfl)
  simpa only [dataSpecification_uniform, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, boxGibbs] using h

end Phi44.Proofs
