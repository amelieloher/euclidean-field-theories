module

public import SigmaModel.Defs.Obs.Class
import Mathlib.Data.Fintype.Powerset

/-! The smooth and signed-cover budgets for `LocRoughMoment` (L2789–L2797).

The order-zero jet estimate is from this project's
`SigmaModel/Proofs/Loc/SiteSums/SmoothOscillation.lean`.
-/

public section

namespace SigmaModel.LocRough

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
variable {n r M : ℕ} {u δ : ℝ} {F : TermFamily ℝ n G}

omit [Fintype G] in
private theorem jet_value_bound {o : G} {Y : Finset (EdgeOf G)} {f : Config G n → ℝ} {a : ℝ}
    (h : T.JetLe r u o Y f a) (hu : 0 < u) (p : Config G n) (hp : T.Short u Y p) :
    |f p| ≤ a := by
  obtain ⟨c, hsum, hc⟩ := h
  have hA (m : ℕ) (j : Fin m) (x : G) (v : Amb n) :
      ‖Matrix.toEuclideanLin (((0 : Fin m → G → Skew n) j x :
        Skew n) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  have hnonneg (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ c m :=
    (norm_nonneg _).trans
      (hc m (by simpa using hm) p (fun e he => (hp e he).trans_lt (by linarith)) 0 (hA m))
  have hzero := hc 0 (Nat.zero_le _) p
    (fun e he => (hp e he).trans_lt (by linarith)) 0 (hA 0)
  rw [iteratedFDeriv_zero_apply] at hzero
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 p = p := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (0 : Fin 0 → G → Skew n) 0 p)‖ ≤ c 0 at hzero
  simpa only [hrot, Real.norm_eq_abs] using hzero.trans
    ((Finset.single_le_sum hnonneg (by simp : 0 ∈ Finset.range (r + 1))).trans hsum)


theorem smooth_abs_le (hF : F.IsRegular T r M u 64 δ) (hu : 0 < u)
    (q : Config G n) :
    |∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0| ≤ Fintype.card G * δ := by
  obtain ⟨N, hN, hsum⟩ := hF.bound
  have hN₀ (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) : 0 ≤ N o P Y := by
    have h := jet_value_bound T (hN o P Y) hu (fun _ => q o)
      (by simp [Periods.Short, Periods.diff, hu.le])
    exact (abs_nonneg _).trans h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : G, δ := Finset.sum_le_sum fun o _ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ P, ∑ Y, Real.exp (64 * T.load M P) * N o P Y := by
          refine Finset.sum_le_sum fun P _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun Y _ => ?_)
          refine le_trans ?_ (le_mul_of_one_le_left (hN₀ o P Y)
            (Real.one_le_exp (by positivity)))
          split_ifs with hy
          · exact jet_value_bound T (hN o P Y) hu q hy
          · simpa using hN₀ o P Y
        _ ≤ δ := by
          simpa only [Fintype.sum_prod_type] using hsum o Finset.univ
    _ = _ := by simp


private theorem weight_abs_sum {V : WeightFamily ℝ n G} {ω : ℝ}
    (hV : V.IsRegular T M u 64 ω) (q : Config G n) :
    (∑ p : Finset G × Finset (EdgeOf G), |V p.1 p.2 q|) ≤ Fintype.card G * ω := by
  obtain ⟨N, hN, hsum⟩ := hV.bound
  let w (p : Finset G × Finset (EdgeOf G)) := |V p.1 p.2 q|
  have hw₀ (p) : 0 ≤ w p := abs_nonneg _
  have hsite (x : G) : (∑ p, if x ∈ p.1 then w p else 0) ≤ ω := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (hsum x _ fun p hp => (Finset.mem_filter.mp hp).2)
    have hn : w p ≤ N p.1 p.2 := by simpa only [w, Real.norm_eq_abs] using hN p.1 p.2 q
    exact hn.trans (le_mul_of_one_le_left ((hw₀ p).trans hn) (Real.one_le_exp (by positivity)))
  calc
    _ ≤ ∑ p, ∑ x : G, if x ∈ p.1 then w p else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : V p.1 p.2 q = 0
      · simp only [w, hp, abs_zero, ite_self, Finset.sum_const_zero, le_refl]
      · obtain ⟨e, he⟩ := (hV.active p.1 p.2 q hp).1
        have hx := (hV.active p.1 p.2 q hp).2.1
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
        have h := Finset.single_le_sum (f := fun x : G => if x ∈ p.1 then w p else 0)
          (fun x _ => by split_ifs <;> positivity) (Finset.mem_univ e.1)
        rwa [ite_eq_left hx] at h
    _ = ∑ x : G, ∑ p, if x ∈ p.1 then w p else 0 := Finset.sum_comm
    _ ≤ ∑ _ : G, ω := Finset.sum_le_sum fun x _ => hsite x
    _ = _ := by simp

theorem cover_abs_le {V : WeightFamily ℝ n G} {ω : ℝ}
    (hV : V.IsRegular T M u 64 ω) (q : Config G n) :
    |T.coverSum V u q| ≤ Real.exp (Fintype.card G * ω) := by
  let w (p : Finset G × Finset (EdgeOf G)) := |V p.1 p.2 q|
  unfold Periods.coverSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Finset.abs_prod]
  calc
    _ ≤ ∑ Γ : Finset (Finset G × Finset (EdgeOf G)), ∏ p ∈ Γ, w p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun Γ _ _ => Finset.prod_nonneg fun p _ => abs_nonneg _)
    _ = ∏ p, (1 + w p) := by rw [Finset.prod_one_add, Finset.powerset_univ]
    _ ≤ Real.exp (∑ p, w p) := Real.prod_one_add_le_exp_sum _ fun _ => abs_nonneg _
    _ ≤ _ := Real.exp_le_exp.mpr (weight_abs_sum T hV q)

end SigmaModel.LocRough
