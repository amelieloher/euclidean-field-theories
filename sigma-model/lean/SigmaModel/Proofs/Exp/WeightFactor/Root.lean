module

public import SigmaModel.Proofs.Exp.WeightFactor.Geometry
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! # Root kernel perturbations for WeightFactorContinuity (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

/-- The coefficient distance controls every absolute convolution row. -/
theorem root_row_difference {ε ε' : EdgeCoef} {a t : ℝ} (ha : 0 ≤ a)
    (h : ε.DistLe ε' a t) (e : EdgeOf Lattice) :
    Summable (fun f => |edgeKer ε e f - edgeKer ε' e f|) ∧
      (∑' f, |edgeKer ε e f - edgeKer ε' e f|) ≤ t := by
  classical
  let F (p : Lattice × (Fin 2 × Fin 2)) :=
    Real.exp (a * euclNorm p.1) * |ε p.1 p.2.1 p.2.2 - ε' p.1 p.2.1 p.2.2|
  have hsum (S : Finset (Lattice × (Fin 2 × Fin 2))) : ∑ p ∈ S, F p ≤ t := by
    let B := S.image Prod.fst
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (t := B ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)))
      (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩)
      (fun p _ _ => by dsimp [F]; positivity)).trans ?_
    rw [Finset.sum_product]
    simpa only [F, Fintype.sum_prod_type, Finset.mul_sum] using h B
  have hs := summable_of_sum_le (f := F) (fun p => by dsimp [F]; positivity) hsum
  let q (f : EdgeOf Lattice) : Lattice × (Fin 2 × Fin 2) := (f.1 - e.1, e.2, f.2)
  have hq : Function.Injective q := by
    intro p p' hp
    exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst hp))
      (congrArg (fun k : Lattice × (Fin 2 × Fin 2) => k.2.2) hp)
  have hle (f : EdgeOf Lattice) : |edgeKer ε e f - edgeKer ε' e f| ≤ F (q f) := by
    unfold edgeKer F q
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (by
      unfold euclNorm
      positivity)))
  have hsub := (hs.comp_injective hq).of_nonneg_of_le (fun f => abs_nonneg _) hle
  refine ⟨hsub, (hsub.tsum_le_tsum hle (hs.comp_injective hq)).trans ?_⟩
  apply Real.tsum_le_of_sum_le (fun p => by dsimp [F]; positivity)
  intro S
  rw [← Finset.sum_image (fun _ _ _ _ h => hq h)]
  exact hsum _

private theorem roots_injective {ε ε' : ℕ → EdgeCoef} {c d R c' d' R' : ℝ}
    (h : StepGeometry.ofRoots c d R ε = StepGeometry.ofRoots c' d' R' ε') :
    ε = ε' := by
  funext i z μ ν
  have he := congrArg (fun S : StepGeometry => S.edge i (toPlane z) μ ν) h
  simpa only [StepGeometry.ofRoots, LocSiteSums.toLattice_toPlane] using he

/-- The regular roots of two nearby steps have the stated row distance. -/
theorem root_distance {X Y : StepData} {a t : ℝ} {σ : ℕ → ℕ → ℝ}
    (h : X.IsNear Y a σ t)
    {Cl : StepClass} {n L k : ℕ} {U W Kc P H : ℝ}
    (hX : X.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.IsRegular Cl n L σ U W Kc P H k)
    (ha : 0 ≤ a) :
    (∀ e, Summable (fun f => |X.O.root e f - Y.O.root e f|) ∧
      (∑' f, |X.O.root e f - Y.O.root e f|) ≤ t) ∧
    (∀ e, Summable (fun f => |X.O.root' e f - Y.O.root' e f|) ∧
      (∑' f, |X.O.root' e f - Y.O.root' e f|) ≤ t) := by
  obtain ⟨εX, κX, CX, hSX, hOX, _⟩ := hX.kernels
  obtain ⟨εY, κY, CY, hSY, hOY, _⟩ := hY.kernels
  obtain ⟨ε, ε', c, d, R, hS, hS', hε⟩ := h.root
  have he : εX = ε := roots_injective (hSX.symm.trans hS)
  have he' : εY = ε' := roots_injective (hSY.symm.trans hS')
  have hl : Y.lvl = X.lvl := by rw [h.same]
  obtain ⟨_, _, _, hR, hR'⟩ := hOX.step
  obtain ⟨_, _, _, hT, hT'⟩ := hOY.step
  rw [hR, hR', hT, hT', he, he', hl]
  exact ⟨root_row_difference ha (hε X.lvl (by simp)),
    root_row_difference ha (hε (X.lvl + 1) (by simp))⟩

end SigmaModel.WeightFactor
