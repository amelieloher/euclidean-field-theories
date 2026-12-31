module

public import SigmaModel.Proofs.Obs.EdgeMap.CoarsePaths
public import SigmaModel.Proofs.Obs.EdgeMap.Gradient

/-! Coarse divergence of path averages, L976–L980. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- The absolutely convergent product sum of two real summable families. -/
theorem product_tsum_real {I J : Type} {f : I → ℝ} {g : J → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : I × J => f p.1*g p.2) ∧
    (∑' p : I × J, f p.1*g p.2) = (∑' i, f i)*(∑' j, g j) := by
  have hs : Summable (fun p : I × J => f p.1*g p.2) := by
    apply Summable.of_norm
    simpa only [norm_mul] using hf.norm.mul_of_nonneg hg.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

/-- Divergence commutes with the absolutely convergent pair sum of paths. -/
theorem pathSum_div (w : Lattice → Lattice → ℝ)
    (hs : ∀ f : EdgeOf Lattice, Summable (fun p : Lattice × Lattice =>
      w p.1 p.2 * pathCharge p.1 p.2 f)) (x : Lattice) :
    (∑ μ, (pathSum w (x-unitStep μ,μ) - pathSum w (x,μ))) =
      ∑' p : Lattice × Lattice, w p.1 p.2 *
        ((if x=p.2 then 1 else 0)-(if x=p.1 then 1 else 0)) := by
  rw [Fin.sum_univ_two]
  simp only [pathSum]
  rw [← (hs (x-unitStep 0,0)).tsum_sub (hs (x,0)),
    ← (hs (x-unitStep 1,1)).tsum_sub (hs (x,1)),
    ← ((hs (x-unitStep 0,0)).sub (hs (x,0))).tsum_add
      ((hs (x-unitStep 1,1)).sub (hs (x,1)))]
  apply tsum_congr
  intro p
  have h := pathCharge_div p.1 p.2 x
  rw [Fin.sum_univ_two] at h
  rw [← h]
  ring

/-- A partition of unity routes a zero-mass charge along the coarse paths. -/
theorem pathSum_route (χ G : Lattice → ℝ) (hχ : HasSum χ 1) (hG : HasSum G 0)
    (hs : ∀ f : EdgeOf Lattice, Summable (fun p : Lattice × Lattice =>
      χ p.1 * G p.2 * pathCharge p.1 p.2 f)) (x : Lattice) :
    (∑ μ, (pathSum (fun Z Y => χ Z*G Y) (x-unitStep μ,μ) -
      pathSum (fun Z Y => χ Z*G Y) (x,μ))) = G x := by
  rw [pathSum_div _ hs]
  let g (Y : Lattice) := if x = Y then G Y else 0
  let f (Z : Lattice) := if x = Z then χ Z else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := {x}) (fun z hz => by
    have hh : z ≠ x := by simpa using hz
    simp [g, Ne.symm hh])
  have hf : Summable f := summable_of_ne_finset_zero (s := {x}) (fun z hz => by
    have hh : z ≠ x := by simpa using hz
    simp [f, Ne.symm hh])
  have hg' : (∑' Y, g Y) = G x := by
    rw [tsum_eq_single x]
    · simp [g]
    · intro y hy; simp [g, Ne.symm hy]
  have hf' : (∑' Z, f Z) = χ x := by
    rw [tsum_eq_single x]
    · simp [f]
    · intro z hz; simp [f, Ne.symm hz]
  have he (p : Lattice × Lattice) :
      χ p.1*G p.2*((if x=p.2 then 1 else 0)-(if x=p.1 then 1 else 0)) =
        χ p.1*g p.2-f p.1*G p.2 := by
    simp only [g,f]
    split_ifs <;> ring
  simp_rw [he]
  obtain ⟨h1, h1'⟩ := product_tsum_real hχ.summable hg
  obtain ⟨h2, h2'⟩ := product_tsum_real hf hG.summable
  rw [h1.tsum_sub h2, h1', h2', hg', hf', hχ.tsum_eq, hG.tsum_eq]
  ring

end SigmaModel.ObsEdgeMap
