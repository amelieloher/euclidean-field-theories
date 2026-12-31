module

public import SigmaModel.Proofs.Lift.CopyMatrices.Bounds
import SigmaModel.Proofs.Tools.Kernels.BlockColumns

/-!
# Propagating the original coarse gradient

LiftCopyGradient, L4153–L4164. Keep the terminal edge index throughout the
backwards composition of the nonnegative one-step majorants.
-/

public section

namespace SigmaModel.LiftProductProof

open scoped Matrix
open LiftCopyProof

variable {X : TorusChain} {n L k : ℕ}

noncomputable section

/-- A field evaluated backwards from its terminal level. -/
structure BackwardField (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n) (k : ℕ) where
  q : ∀ j, Config (X.Grp j) n
  B : ∀ j, LiftLabel (X.Grp j) n → ℝ
  rel : ∀ j < k, B j = U j (q j) (q (j+1)) *ᵥ B (j+1)

namespace BackwardField

variable {U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n}

@[expose] def grad (F : BackwardField U k) (j : ℕ) (e : EdgeOf (X.Grp j)) : ℝ :=
  ‖liftAtSite (F.B j) (e.1 + (X.per j).step e.2) - liftAtSite (F.B j) e.1‖

end BackwardField

private theorem compose_bound {Z A B D : Type} [Fintype B] [Fintype D]
    {a : Z → A ≃ A} {b : Z → B ≃ B} {d : Z → D ≃ D} {r s : ℝ}
    (K : RowBound a b r) (P : RowBound b d s) (hs : 0 ≤ s)
    (v : B → ℝ) (w : D → ℝ)
    (hv : ∀ f, v f ≤ ∑ y, P.val f y * w y) (x : A) :
    ∑ f, K.val x f * v f ≤ ∑ y, (K.mul P hs).val x y * w y := by
  calc
    _ ≤ ∑ f, K.val x f * ∑ y, P.val f y * w y :=
      Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hv f) (K.nonneg x f)
    _ = _ := by
      simp only [RowBound.mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- The product of edge majorants contracts the row budget at each step. -/
theorem gradient_majorant {φ : ℝ → ℝ} {j : ℕ} {ρ H₀ : ℝ}
    (hρ : 0 ≤ ρ) (hj : j ≤ k) (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n)
    (hU : ∀ t, j ≤ t → t < k → LiftStepMajorized X (ordinaryGrid φ L) t (U t) ρ H₀) :
    ∃ J : RowBound (edgeShift X L k j) (edgeShift X L k k) (ρ^(k-j)),
      ∀ (F : BackwardField U k) e, F.grad j e ≤ ∑ f, J.val e f * F.grad k f := by
  classical
  let P (t : ℕ) := ∃ J : RowBound (edgeShift X L k t) (edgeShift X L k k) (ρ^(k-t)),
    ∀ (F : BackwardField U k) e, F.grad t e ≤ ∑ f, J.val e f * F.grad k f
  refine Nat.decreasingInduction' (P := P) ?_ hj ?_
  · intro t htk hjt ht
    obtain ⟨J, H, hJ, _, rJ, _, cJ, _, hact⟩ := hU t hjt htk
    obtain ⟨Q, hQ⟩ := ht
    let R : RowBound (edgeShift X L k t) (edgeShift X L k (t+1)) ρ :=
      ⟨J, hJ, rJ, fun z e f => by
        simpa only [edgeShift_apply, siteShift_apply, shift_scale (φ := φ) htk z] using
          cJ e f (L^(k-(t+1)) • z)⟩
    have hb : ρ ^ (k-t) = ρ * ρ^(k-(t+1)) := by
      rw [show k-t = k-(t+1)+1 by omega, pow_succ']
    have hs : 0 ≤ ρ^(k-(t+1)) := pow_nonneg hρ _
    change ∃ J : RowBound (edgeShift X L k t) (edgeShift X L k k) (ρ^(k-t)), _
    rw [hb]
    refine ⟨R.mul Q hs, fun F e => ?_⟩
    have he := (hact (F.q t) (F.q (t+1)) (F.B (t+1))).1 e
    have he' : F.grad t e ≤ ∑ f, R.val e f * F.grad (t+1) f := by
      simpa only [BackwardField.grad, liftSpatialGrad, ← F.rel t htk] using he
    exact he'.trans (compose_bound R Q hs _ _ (hQ F) e)
  · change ∃ J : RowBound (edgeShift X L k k) (edgeShift X L k k) (ρ^(k-k)), _
    rw [Nat.sub_self, pow_zero]
    refine ⟨⟨unitMass, unitMass_nonneg, fun e => (unitMass_sum e).le,
      fun z => unitMass_equiv (edgeShift X L k k z)⟩, ?_⟩
    intro F e
    simp [unitMass]

/-- The first-copy error is dominated by a covariant kernel on the terminal edges. -/
theorem error_majorant {φ : ℝ → ℝ} {i m : ℕ} {ρ H₀ : ℝ} (hρ : 0 ≤ ρ)
    (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n)
    (hU : ∀ j ∈ Finset.Ico i (i+(m+1)),
      LiftStepMajorized X (ordinaryGrid φ L) j (U j) ρ H₀) :
    let k := i+(m+1)
    ∃ H : RowBound (siteShift X L k i) (edgeShift X L k k) (H₀*ρ^m),
      ∀ (F : BackwardField U k) x,
        ‖liftAtSite (F.B i) x -
          liftAtSite (F.B (i+1)) ((X.per i).blockOf (ordinaryGrid φ L) (X.per (i+1)) x)‖ ≤
          ∑ e, H.val x e * F.grad k e := by
  dsimp only
  let k := i+(m+1)
  have hi : i < k := by omega
  obtain ⟨J, H, hJ, hH, rJ, rH, cJ, cH, hact⟩ :=
    hU i (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩)
  have hQ₀ := gradient_majorant (L := L) (k := k) hρ (by omega : i+1 ≤ k) U
    (fun j hj hjk => hU j (Finset.mem_Ico.mpr ⟨by omega, hjk⟩))
  have hm : k-(i+1) = m := by omega
  rw [hm] at hQ₀
  obtain ⟨Q, hQ⟩ := hQ₀
  let R : RowBound (siteShift X L k i) (edgeShift X L k (i+1)) H₀ :=
    ⟨H, hH, rH, fun z x e => by
      simpa only [edgeShift_apply, siteShift_apply, shift_scale (φ := φ) hi z] using
        cH x e (L^(k-(i+1)) • z)⟩
  refine ⟨R.mul Q (pow_nonneg hρ _), fun F x => ?_⟩
  have he := (hact (F.q i) (F.q (i+1)) (F.B (i+1))).2 x
  have he' : ‖liftAtSite (F.B i) x -
      liftAtSite (F.B (i+1)) ((X.per i).blockOf (ordinaryGrid φ L) (X.per (i+1)) x)‖ ≤
        ∑ e, R.val x e * F.grad (i+1) e := by
    simpa only [BackwardField.grad, liftSpatialGrad, ← F.rel i hi] using he
  exact he'.trans (compose_bound R Q (pow_nonneg hρ _) _ _ (hQ F) x)

/-- Column mass of a site-to-edge kernel, with the full descendant count. -/
theorem edge_columns {φ : ℝ → ℝ} {i : ℕ} {r : ℝ} (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k) (hi : i ≤ k)
    (H : RowBound (siteShift X L k i) (edgeShift X L k k) r) (e : EdgeOf (X.Grp k)) :
    ∑ x, H.val x e ≤ (L : ℝ) ^ (2*(k-i)) * r := by
  let g := ordinaryGrid φ (L^(k-i))
  have hg : g.IsLawful := ordinaryGrid_isLawful φ (pow_pos hL _)
  have hc₀ := LiftBandFine.coarse_pow φ L X hX i (k-i) (by omega)
  have hi' : i+(k-i) = k := by omega
  have hc : (X.per i).IsCoarse g (X.per k) := by
    rw [hi'] at hc₀
    exact hc₀
  have hs := Tools.column_sum_le_of_covariant_finite (ObsEnergy.blockSiteEquiv hg hc)
    (Equiv.refl (EdgeOf (X.Grp k))) H.val H.nonneg (fun t a b u v => ?_) H.row e
  · have he : g.block.card = (L^(k-i))^2 := DriftSchur.ordinaryBlock_card hg
    simpa only [Fintype.card_coe, he, Nat.cast_pow,
      ← pow_mul, Nat.mul_comm (k-i) 2] using hs
  · simp only [ObsEnergy.blockSiteEquiv_apply, Equiv.refl_apply]
    have htr := Tools.siteOf_translate hc a u ((X.per k).lift t)
    rw [(X.per k).proj_lift] at htr
    rw [htr]
    simpa only [siteShift_apply, edgeShift_apply, Nat.sub_self, pow_zero, one_nsmul,
      g, LiftBandFine.ordinary_mat, (X.per k).proj_lift] using
      H.cov ((X.per k).lift t) ((X.per i).siteOf g (X.per k) a u) (b, v)

end
end SigmaModel.LiftProductProof
