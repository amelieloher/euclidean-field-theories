module

public import SigmaModel.Proofs.Drift.OneStep.SchurFirstChange
public import SigmaModel.Proofs.Drift.OneStep.ScalarFormSegment
public import SigmaModel.Proofs.Drift.OneStep.SharpFirstDirection
import SigmaModel.Proofs.Drift.OneStep.ScalarCorrectionRow
import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Scalar directional comparison on the plane

L2418–L2420. The change at common scalar precision uses the
sharp diagonal. The change of the base precision at a fixed
direction is bounded by the mixed second derivative.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep DriftMapRegularity

theorem scalar_zero_of_strip {h : ℝ} (hh : 0 < h) {k : Lattice → ℝ}
    (hs : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, k (-x) = k x) (hn : driftStripNorm k h = 0) : k = 0 := by
  have h := DriftSchur.stripKernelDecay hh (show 0 ≤ (0 : ℝ) by norm_num) hs he
    (by simp [hn])
  funext x
  exact abs_eq_zero.mp (le_antisymm (by simpa using h x) (abs_nonneg _))

/-- A scalar first-direction estimate at two bases with the same affine
coefficient, with the current insertion bounded. -/
theorem schur_first_base_change (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ M : ℝ, 0 < M ∧
      ∀ k k' v : Lattice → ℝ, IsDriftScalar F h 0 k → IsDriftScalar F h 0 k' →
        IsForm F k → IsForm F k' → driftAffine k = driftAffine k' →
        Summable (fun x => |v x| * Real.exp (h * latticeSize x)) →
        (∑' x, v x) = 0 →
        (∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x) →
        driftAffine v = 0 →
        ∀ U : ℝ, 0 < U → driftStripNorm v h ≤ ENNReal.ofReal U →
        ∀ s x, |squareSchurDirection φ L s k' v 1 x -
          squareSchurDirection φ L s k v 1 x| ≤
          M * Real.exp (-c * (squarePeriods s).dist 0 x) *
            (driftStripNorm (k'-k) h).toReal * U := by
  obtain ⟨c, h₀, hc, hh₀, estimate⟩ := square_schur_first_change hSchur φ hφ F
  refine ⟨c,h₀,hc,hh₀,fun h hh hr => ?_⟩
  obtain ⟨L₀, estimate⟩ := estimate h hh hr
  refine ⟨L₀,fun L _ hL => ?_⟩
  obtain ⟨M,hM,estimate⟩ := estimate L hL
  refine ⟨M,hM,fun k k' v hk hk' hF hF' haff hv hz hSym hvA U hU hvN s z => ?_⟩
  have hΔ := DriftSchur.weighted_sub hk'.1 hk.1
  have he := even_of_turn fun x => (hk.2.2.1 x).1
  have he' := even_of_turn fun x => (hk'.2.2.1 x).1
  have hΔsym (x : Lattice) : (k'-k) (quarterTurn x) = (k'-k) x ∧
      (k'-k) (swapAxes x) = (k'-k) x :=
    ⟨congrArg₂ (· - ·) (hk'.2.2.1 x).1 (hk.2.2.1 x).1,
     congrArg₂ (· - ·) (hk'.2.2.1 x).2 (hk.2.2.1 x).2⟩
  have hΔeven := even_of_turn fun x => (hΔsym x).1
  have hfin := DriftSchur.stripNorm_finite hh hΔ hΔeven
  let N := (driftStripNorm (k'-k) h).toReal
  by_cases hN : N = 0
  · have hn : driftStripNorm (k'-k) h = 0 := by
      rw [← ENNReal.ofReal_toReal hfin]
      simp [N] at hN
      simp [hN]
    have heq := sub_eq_zero.mp (scalar_zero_of_strip hh hΔ hΔeven hn)
    rw [heq]
    simp only [sub_self, abs_zero]
    positivity
  have hn : 0 < N := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hN)
  have hplain {q : Lattice → ℝ} (hs : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) :
      Summable q := by
    refine hs.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hΔz : ∑' x, (k'-k) x = 0 := by
    change (∑' x : Lattice, (k' x-k x)) = 0
    rw [(hplain hk'.1).tsum_sub (hplain hk.1), hk.2.1, hk'.2.1, sub_zero]
  have hΔa : driftAffine (k'-k) = 0 := by
    rw [affine_sub_of_moments (scalar_affine_moment hh hk'.1 he')
      (scalar_affine_moment hh hk.1 he), haff, sub_self]
  let K : Fin 2 → Lattice → ℝ := ![k'-k,v]
  let B : Fin 2 → ℝ := ![N,U]
  let u : Fin 2 → ℝ := ![1,0]
  let w : Fin 2 → ℝ := ![0,1]
  have hB (j : Fin 2) : 0 ≤ B j := by fin_cases j <;> first | exact hn.le | exact hU.le
  have hK (j : Fin 2) : Summable (fun x => |K j x| * Real.exp (h*latticeSize x)) := by
    fin_cases j <;> first | exact hΔ | exact hv
  have hKz (j : Fin 2) : ∑' x, K j x = 0 := by fin_cases j <;> first | exact hΔz | exact hz
  have hKS (j : Fin 2) (x : Lattice) : K j (quarterTurn x) = K j x ∧
      K j (swapAxes x) = K j x := by fin_cases j <;> first | exact hΔsym x | exact hSym x
  have hKA (j : Fin 2) : driftAffine (K j) = 0 := by fin_cases j <;> first | exact hΔa | exact hvA
  have hKN (j : Fin 2) : driftStripNorm (K j) h ≤ ENNReal.ofReal (B j) := by
    fin_cases j
    · exact (ENNReal.ofReal_toReal hfin).ge
    · exact hvN
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IsDriftScalar F h 0 (scalarFamily k K (0+t • (u-0))) := by
    have heq : scalarFamily k K (0+t • (u-0)) = scalarMix k k' t := by
      funext x
      simp [scalarFamily, scalarMix, K, u, Fin.sum_univ_two]
      ring
    rw [heq]
    exact scalarForm_segment hh hk hk' hF hF' _ ht.1 ht.2
  have h₁ : (∑ j, B j * |u j - (0 : Fin 2 → ℝ) j|) ≤ N := by simp [B,u,Fin.sum_univ_two]
  have h₂ : (∑ j, B j * |w j|) ≤ U := by simp [B,w,Fin.sum_univ_two]
  have h := estimate k K B hB hk.1 hK hKz hKS hKA hKN 0 u w N U hn hU hbase h₁ h₂ s 0 z
  have he₁ (t : ℝ) : scalarFamily k K (u+t • w) = k'+t • v := by
    funext x
    simp [scalarFamily, K,u,w,Fin.sum_univ_two]
    ring
  have he₀ (t : ℝ) : scalarFamily k K ((0 : Fin 2 → ℝ)+t • w) = k+t • v := by
    funext x
    simp [scalarFamily, K,w,Fin.sum_univ_two]
  simpa only [he₁, he₀, squareSchurDirection, iteratedDeriv_one, N] using h

end SigmaModel.DriftMapOneStepBounds
