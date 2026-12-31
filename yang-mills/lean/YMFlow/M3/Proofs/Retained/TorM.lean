module

public import YMFlow.M3.Proofs.Retained.TorI
public import YMFlow.M3.Proofs.Retained.TorK

/-!
# x.retained, stage D14: the one-loop energy along a coarse line

Along `B₀ = sA` the derivatives of `F₁` are, in `ℝ[s]/(s³)`, the contractions of the vertices `w1J`, `w2J` of `W₁ - log J` and the traces
of the propagator `CJt` (the inverse of the free Hessian) with the vertices `V3t`, `V4t` (`line1`, `line2`). `line_inv`: `CJt` inverts `V2t`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}

theorem frM_nM {F : XT K Lc → ℝ} {x : XT K Lc} (h : ContDiffAt ℝ (2 : ℕ) F x) : frM F x = nM (eF K Lc) F x := by
  funext i j
  show D2 F x _ _ = D2 F x (eJ K Lc (jF K Lc j)) (eJ K Lc (jF K Lc i))
  rw [eJ_jF, eJ_jF]
  exact D2_symm h _ _

/-- The propagator along the line. -/
def CJt (K : Construction N ε) (W0 : LocalAction N c Cj) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A : Field (Torus Lc) (Lie N)) : JT K Lc → JT K Lc → T3 :=
  emb (jF K Lc) fun i j => tT fun s => (nM (eF K Lc) (Phs K W0 (cc (s • A)) (s • A)) 0)⁻¹ i j

section Line

variable (T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ) (A : Field (Torus Lc) (Lie N))

include T

theorem TorL.nM_c2 (i j) : C2 fun s => nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0 i j := T.d2 A _ _

theorem TorL.pos : ∀ᶠ s : ℝ in 𝓝 0, 0 < (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0).det := by
  filter_upwards [T.cht A, T.near A one_pos] with s C hs
  rw [← frM_nM (sm_le C.smΨ (by norm_num))]
  exact frM_det_pos T.S C T.O hs.1 hs.2.1

theorem TorL.inv_c2 (i j) : C2 fun s => (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j :=
  inv_sm (M := fun s : ℝ => nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0) (T.nM_c2 A) (T.pos A).self_of_nhds i j

/-- **The propagator inverts the free Hessian.** -/
theorem TorL.line_inv (i k : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    mm (CJt K (W 0) cc A) (V2t K (W 0) cc A) (jF K Lc i) (jF K Lc k) = if i = k then 1 else 0 := by
  unfold CJt
  rw [mm_emb jF_inj]
  have h1 : ∀ j, tT (fun s => (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j * nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0 j k) =
      (tT fun s => (nM (eF K Lc) (Phs K (W 0) (cc (s • A)) (s • A)) 0)⁻¹ i j) * V2t K (W 0) cc A (jF K Lc j) (jF K Lc k) := fun j =>
    tT_mul (T.inv_c2 A i j) (T.nM_c2 A j k)
  rw [← Finset.sum_congr rfl fun j _ => h1 j, ← tT_sum _ _ fun j => (T.inv_c2 A i j).mul (T.nM_c2 A j k),
    tT_congr (g := fun _ => if i = k then 1 else 0) ?_]
  · rw [tT_const]; split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  · filter_upwards [T.pos A] with s hs
    have q := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hs.ne')) i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at q
    exact q

end Line

end YMFlow.M3.Proofs.Retained
