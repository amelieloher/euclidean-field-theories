module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.FiniteSupport.Basic

/-! Discrete line and grid estimates for P2:L1351–1354. -/

public section

namespace SigmaModel.DiscreteSobolev

open Function

theorem finiteSupport_map_zero {ι V W : Type*} [Zero V] [Zero W] {f : ι → V}
    (hf : HasFiniteSupport f) (g : V → W) (hg : g 0 = 0) :
    HasFiniteSupport (fun i => g (f i)) := by
  apply hf.subset
  intro i hi
  simp only [Function.mem_support] at hi ⊢
  exact fun h => hi (by rw [h, hg])

theorem line_le_variation (f : ℤ → ℝ) (hf : HasFiniteSupport f) (x : ℤ) :
    f x ≤ ∑' i : ℤ, |f (i+1) - f i| := by
  obtain ⟨b, hb⟩ := hf.bddBelow
  let a := min b x - 1
  have hax : a ≤ x := by dsimp [a]; omega
  have hab : a < b := by dsimp [a]; omega
  have ha : f a = 0 := by
    by_contra hn
    exact (not_le.mpr hab) (hb hn)
  let n := (x-a).toNat
  have hn : a + (n : ℤ) = x := by
    dsimp [n]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hshift : HasFiniteSupport (fun i : ℤ => f (i+1)) :=
    hf.comp_of_injective (fun i j h => by omega)
  have hd : HasFiniteSupport (fun i : ℤ => |f (i+1)-f i|) :=
    finiteSupport_map_zero (hshift.sub hf) abs (by simp)
  calc
    f x = ∑ j ∈ Finset.range n, (f (a+((j+1 : ℕ):ℤ))-f (a+(j:ℤ))) := by
      rw [Finset.sum_range_sub (fun j : ℕ => f (a+(j:ℤ)))]
      simp [hn, ha]
    _ ≤ ∑ j ∈ Finset.range n, |f (a+(j:ℤ)+1)-f (a+(j:ℤ))| := by
      apply Finset.sum_le_sum
      intro j _
      push_cast
      rw [← add_assoc]
      exact le_abs_self _
    _ ≤ ∑' i : ℤ, |f (i+1)-f i| := by
      let emb : ℕ ↪ ℤ := ⟨fun j => a+(j:ℤ), fun i j h => by
        dsimp at h
        omega⟩
      change (∑ j ∈ Finset.range n, |f (emb j+1)-f (emb j)|) ≤ _
      rw [← Finset.sum_map (f := fun i : ℤ => |f (i+1)-f i|) (e := emb)]
      exact Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_of_hasFiniteSupport hd)

theorem finiteSupport_shiftDiff {G V : Type*} [AddGroup G] [SubtractionMonoid V]
    {f : G → V} (hf : HasFiniteSupport f) (a : G) :
    HasFiniteSupport (fun x => f (x+a)-f x) := by
  have hs : HasFiniteSupport (fun x => f (x+a)) :=
    hf.comp_of_injective (add_left_injective a)
  exact hs.sub hf

theorem grid_sq_le (f : ℤ × ℤ → ℝ) (hf : HasFiniteSupport f) (hn : ∀ x, 0 ≤ f x) :
    (∑' x, f x ^ 2) ≤
      (∑' x, |f (x+(1,0))-f x|) * (∑' x, |f (x+(0,1))-f x|) := by
  let dx := fun x : ℤ × ℤ => |f (x+(1,0))-f x|
  let dy := fun x : ℤ × ℤ => |f (x+(0,1))-f x|
  have hdx : Summable dx :=
    summable_of_hasFiniteSupport (finiteSupport_map_zero (finiteSupport_shiftDiff hf _) abs
      (by simp))
  have hdy : Summable dy :=
    summable_of_hasFiniteSupport (finiteSupport_map_zero (finiteSupport_shiftDiff hf _) abs
      (by simp))
  let A := fun y : ℤ => ∑' x : ℤ, dx (x,y)
  let B := fun x : ℤ => ∑' y : ℤ, dy (x,y)
  have hA : Summable A := hdx.prod_symm.prod
  have hB : Summable B := hdy.prod
  have hAn (y : ℤ) : 0 ≤ A y := tsum_nonneg fun _ => abs_nonneg _
  have hBn (x : ℤ) : 0 ≤ B x := tsum_nonneg fun _ => abs_nonneg _
  have hlineA (x y : ℤ) : f (x,y) ≤ A y := by
    have hs : HasFiniteSupport (fun i : ℤ => f (i,y)) :=
      hf.comp_of_injective (fun i j h => congrArg Prod.fst h)
    simpa [A, dx] using line_le_variation _ hs x
  have hlineB (x y : ℤ) : f (x,y) ≤ B x := by
    have hs : HasFiniteSupport (fun i : ℤ => f (x,i)) :=
      hf.comp_of_injective (fun i j h => congrArg Prod.snd h)
    simpa [B, dy] using line_le_variation _ hs y
  have hprod : Summable (fun z : ℤ × ℤ => B z.1 * A z.2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hBn z.1) (hAn z.2))).2
    refine ⟨fun x => hA.mul_left (B x), ?_⟩
    simp_rw [tsum_mul_left]
    exact hB.mul_right _
  have hsum : Summable (fun x => f x ^ 2) :=
    summable_of_hasFiniteSupport (finiteSupport_map_zero hf (fun x => x^2) (by simp))
  calc
    _ ≤ ∑' z : ℤ × ℤ, B z.1 * A z.2 :=
      hsum.tsum_le_tsum (fun z => by
        rw [pow_two]
        exact mul_le_mul (hlineB z.1 z.2) (hlineA z.1 z.2) (hn z) (hBn z.1))
        hprod
    _ = (∑' x, B x) * (∑' y, A y) := (hB.tsum_mul_tsum hA hprod).symm
    _ = _ := by
      have hAeq : (∑' y, A y) = ∑' z, dx z := by
        calc
          _ = ∑' z : ℤ × ℤ, dx z.swap := hdx.prod_symm.tsum_prod.symm
          _ = _ := (Equiv.prodComm ℤ ℤ).tsum_eq dx
      rw [hAeq, ← hdy.tsum_prod]
      exact mul_comm _ _

end SigmaModel.DiscreteSobolev
