module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Replace.Sobolev.PowerVariation

/-! CompactDiscreteSobolev, P2:L1351–1354. -/

public section

namespace SigmaModel.DiscreteSobolev

open Function

private theorem grad_summable (φ : Site 0 0 → Amb 3) (hφ : HasFiniteSupport φ) :
    Summable (fun e : Bond 0 => ‖φ e.tip - φ e.1‖^2) := by
  have hs (i : Fin 2) : Summable (fun x : Site 0 0 => ‖φ (x+step 0 0 i)-φ x‖^2) :=
    summable_of_hasFiniteSupport (finiteSupport_map_zero
      (finiteSupport_shiftDiff hφ (step 0 0 i)) (fun v => ‖v‖^2) (by simp))
  have h : Summable (fun e : Fin 2 × Site 0 0 => ‖φ (e.2+step 0 0 e.1)-φ e.2‖^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2
      ⟨hs, hasSum_fintype _ |>.summable⟩
  unfold Bond.tip
  exact h.prod_symm

private theorem direction_bound (φ : Site 0 0 → Amb 3) (hφ : HasFiniteSupport φ)
    (i : Fin 2) :
    (∑' x : Site 0 0, ‖φ (x+step 0 0 i)-φ x‖^2) ≤
      ∑' e : Bond 0, ‖φ e.tip - φ e.1‖^2 := by
  have hs : Summable (fun x : Site 0 0 => ‖φ (x+step 0 0 i)-φ x‖^2) :=
    summable_of_hasFiniteSupport (finiteSupport_map_zero
      (finiteSupport_shiftDiff hφ (step 0 0 i)) (fun v => ‖v‖^2) (by simp))
  exact Summable.tsum_le_tsum_of_inj (fun x => (x,i))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
    hs (grad_summable φ hφ)

end SigmaModel.DiscreteSobolev

namespace SigmaModel

open Function DiscreteSobolev

theorem CompactDiscreteSobolev.proof : CompactDiscreteSobolev.Stmt := by
  refine ⟨2, by norm_num, ?_⟩
  intro k hk φ hφ
  let f := fun x : ℤ × ℤ => ‖φ x‖^k
  have hf : HasFiniteSupport f :=
    finiteSupport_map_zero hφ (fun v => ‖v‖^k) (by simp [show k ≠ 0 by omega])
  have hgrid := grid_sq_le f hf (fun x => by dsimp [f]; positivity)
  have h0 := variation_bound k hk φ hφ (step 0 0 0)
  have h1 := variation_bound k hk φ hφ (step 0 0 1)
  have hh0 := direction_bound φ hφ 0
  have hh1 := direction_bound φ hφ 1
  let S := 2*(k:ℝ)*Real.sqrt (∑' x, ‖φ x‖^(2*k-2)) *
    Real.sqrt (∑' e : Bond 0, ‖φ e.tip - φ e.1‖^2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hA : (∑' x : ℤ × ℤ, |f (x+(1,0))-f x|) ≤ S :=
    h0.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh0) (by positivity))
  have hB : (∑' x : ℤ × ℤ, |f (x+(0,1))-f x|) ≤ S :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh1) (by positivity))
  have hbound : (∑' x, f x ^ 2) ≤ S^2 := by
    rw [pow_two]
    exact hgrid.trans (mul_le_mul hA hB (tsum_nonneg fun _ => abs_nonneg _) hS)
  have h := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq hS] at h
  simp only [f, ← pow_mul, mul_comm k 2, S] at h
  simp only [← Real.sqrt_eq_rpow]
  exact h

end SigmaModel
