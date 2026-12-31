module

public import SigmaModel.Proofs.Count.TransferSmooth.Frame
public import SigmaModel.Proofs.Count.TransferSmooth.Energy
public import SigmaModel.Proofs.Count.TransferSmooth.Coefficient

/-! # Comparison of the restored polynomial and root-product entries (L7071–L7077). -/

public section

namespace SigmaModel.CountTransfer

open LocSiteSums

private theorem product_difference (a b c d B t : ℝ) (ha : |a| ≤ B) (hd : |d| ≤ B)
    (hab : |a-c| ≤ t) (hbd : |b-d| ≤ t) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    |a*b-c*d| ≤ 2*B*t := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  calc
    _ ≤ |a*(b-d)| + |(a-c)*d| := abs_add_le _ _
    _ ≤ B*t+t*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) hB)
        (mul_le_mul hab hd (abs_nonneg _) ht)
    _ = _ := by ring

/-- At every positive level a common geometric bound controls root and polynomial differences. -/
theorem tower_data_near {n L : ℕ} {φ : ℝ → ℝ} {Cl : StepClass} {T V : CountTower}
    (h : TowerComparison n L φ Cl T V) (t : ℝ) (ht : 0 < t) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ (s : StepScales n) (b W K : ℝ)
      {e v : Amb n} (f : IsFrame e v) (D : BulkPart ℂ n),
      let R := (T.stepData Cl s i b W K).restoration D f
      let S := (V.stepData Cl s i b W K).restoration D f
      R.sym = turnCodes ∧ S.sym = turnCodes ∧ R.geom.c₀ = S.geom.c₀ ∧
      (∀ Y l, |rootCoefficient R Y l-rootCoefficient S Y l| ≤ t) ∧
      (∀ p ∈ polyOrders, ∀ d, |R.poly p.1 p.2 d-S.poly p.1 p.2 d| ≤ t) := by
  have hlim : Filter.Tendsto (fun i : ℕ => (1+2*Cl.B)*h.size*h.ratio^i)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.ratio_pos.le h.ratio_lt).const_mul
      ((1+2*Cl.B)*h.size)
  obtain ⟨i₀,hi₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds ht))
  refine ⟨i₀,?_⟩
  intro i hi s b W K e v f D R S
  have hnear := h.near (i+1) (by omega)
  have hB := h.valid.B_pos
  let d := h.size*h.ratio^(i+1)
  have hd : 0 ≤ d := mul_nonneg h.constant_pos.le (pow_nonneg h.ratio_pos.le _)
  have hlt : (1+2*Cl.B)*d < t := by
    have hh := hi₀ (i+1) (by omega)
    simpa [d,mul_assoc] using hh
  have htr := h.plus.2.2.2
  have hvr := h.minus.2.2.2
  refine ⟨h.plus.2.2.1,h.minus.2.2.1,htr.c₀_eq.trans hvr.c₀_eq.symm,?_,?_⟩
  · intro Y l
    have he (z : Lattice) (μ ν : Fin 2) :
        R.geom.edge R.lvl (toPlane z) μ ν = T.root (i+1) z μ ν := by
      change T.root (i+1) (toLattice (toPlane z)) μ ν = _
      rw [toLattice_toPlane]
    have he' (z : Lattice) (μ ν : Fin 2) :
        S.geom.edge S.lvl (toPlane z) μ ν = V.root (i+1) z μ ν := by
      change V.root (i+1) (toLattice (toPlane z)) μ ν = _
      rw [toLattice_toPlane]
    have hT (z : Lattice) (μ ν : Fin 2) : |T.root (i+1) z μ ν| ≤ Cl.B := by
      simpa using edge_entry_le h.valid.c_pos.le
        (htr.adapted (i+1)).regular.root.bound z μ ν
    have hV (z : Lattice) (μ ν : Fin 2) : |V.root (i+1) z μ ν| ≤ Cl.B := by
      simpa using edge_entry_le h.valid.c_pos.le
        (hvr.adapted (i+1)).regular.root.bound z μ ν
    have hdiff (z : Lattice) (μ ν : Fin 2) :
        |T.root (i+1) z μ ν-V.root (i+1) z μ ν| ≤ d :=
      edge_entry_le h.rate_pos.le hnear.1.root z μ ν
    unfold rootCoefficient
    simp only [he,he']
    rw [← mul_sub,abs_mul]
    have hw : |coarseEndWeight Periods.plane l.1 Y / 2| ≤ 1 := by
      unfold coarseEndWeight
      split_ifs <;> norm_num
    refine (mul_le_mul hw (product_difference _ _ _ _ _ _ (hT _ _ _) (hV _ _ _)
      (hdiff _ _ _) (hdiff _ _ _) hB.le hd) (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    nlinarith
  · intro p hp r
    have hR : R.poly = T.formal.poly (i+1) :=
      (congrArg (fun k => ((T.stepData Cl s i b W K).formalOut k).poly) h.plus.1).symm
    have hS : S.poly = V.formal.poly (i+1) :=
      (congrArg (fun k => ((V.stepData Cl s i b W K).formalOut k).poly) h.minus.1).symm
    rw [hR,hS]
    exact (poly_entry_le hnear.2 p hp r).trans (by nlinarith [mul_nonneg hB.le hd])

end SigmaModel.CountTransfer
