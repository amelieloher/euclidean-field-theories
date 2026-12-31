module

public import SigmaModel.Proofs.Pin.LocalBounds.KernelChart

/-! Derivative support of the one-step lift on the good patch, L4539–L4543. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof LiftOneSmoothProof Tools ObsTorus
open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

/-- The exact row and read ranges supplied by LiftOneRange. -/
structure KernelRange (D : LiftStepData n L) (X : TorusChain) (i : ℕ) : Prop where
  vanish : ∀ (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n),
    Real.log D.strength^18 < X.liftParentDist D.grid i x.1 b.1 →
    ∀ q V, D.kernel X i q V x b = 0
  agree : ∀ (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n) q q' V V',
    Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ Real.log D.strength^18} →
    Set.EqOn V V' {Z | X.liftParentDist D.grid i x.1 Z ≤ Real.log D.strength^18} →
    D.kernel X i q V x b = D.kernel X i q' V' x b

noncomputable def kernelDeriv (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (z : LiftLabel (Sites X i) n) : ℝ :=
  liftBasisDeriv z (fun p => D.kernel X i (p ∘ Sum.inl) (p ∘ Sum.inr) x b) (Sum.elim q V)

theorem parent_distance_le (x : X.Grp i) (Y : X.Grp (i+1)) :
    H.U.dist (H.T.blockOf D.grid H.U x) Y ≤ X.liftParentDist D.grid i x Y + L := by
  have h := LiftChordProof.parentDist_lower X H.lawful i H.period.1 x Y
  rw [H.side_eq] at h
  exact (le_mul_of_one_le_right (dist_nonneg _ _ _) H.side).trans h

theorem parent_distance_le_fine (x y : X.Grp i) :
    H.U.dist (H.T.blockOf D.grid H.U x) (H.T.blockOf D.grid H.U y) ≤
      H.T.dist x y + 2*L := by
  let Y := H.T.blockOf D.grid H.U y
  have h := parent_distance_le H x Y
  have hh := placeDist_triangle H.T (H.T.sitePlace x) (H.T.sitePlace y)
    (D.grid.blockPlace (H.U.lift Y))
  rw [site_place_dist] at hh
  have hnear := place_near_parent H.lawful H.T H.U H.period.1 y
  rw [H.side_eq] at hnear
  have he : X.liftParentDist D.grid i x Y ≤ H.T.dist x y + L := by
    rw [LiftChordProof.parentDist_eq_place X D.grid i H.period.1]
    exact hh.trans (add_le_add_right hnear _)
  linarith

omit [NeZero L] in
private theorem radius_le (hL : (L : ℝ) ≤ H.s) : H.s^18 + 2*L ≤ H.s^26 := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have he : H.s ≤ H.s^18 := by simpa using pow_le_pow_right₀ hs (show 1 ≤ 18 by decide)
  calc
    _ ≤ 3*H.s^18 := by linarith
    _ ≤ H.s * H.s^18 := mul_le_mul_of_nonneg_right (by linarith [H.log]) (by positivity)
    _ = H.s^19 := (pow_succ' H.s 18).symm
    _ ≤ _ := pow_le_pow_right₀ hs (by decide)

theorem value_zero (hL : (L : ℝ) ≤ H.s) (h : KernelRange D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (hf : H.s^26 < H.U.dist (H.T.blockOf D.grid H.U x.1) b.1) :
    D.kernel X i q V x b = 0 := by
  apply h.vanish x b _ q V
  have hh := parent_distance_le H x.1 b.1
  linarith [radius_le H hL, Nat.cast_nonneg (α := ℝ) L]

theorem derivative_zero_source (hL : (L : ℝ) ≤ H.s) (h : KernelRange D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (z : LiftLabel (Sites X i) n)
    (hf : H.s^26 < H.U.dist (H.T.blockOf D.grid H.U x.1) b.1) :
    kernelDeriv D X i q V x b z = 0 := by
  unfold kernelDeriv liftBasisDeriv
  apply LocScore.wordDeriv_singleton
  have he : (fun t : ℝ => D.kernel X i
        (LocScore.siteCurve z.1 (Bg.planeGenerator z.2) (Sum.elim q V) t ∘ Sum.inl)
        (LocScore.siteCurve z.1 (Bg.planeGenerator z.2) (Sum.elim q V) t ∘ Sum.inr) x b) =
      fun _ => 0 := by
    funext t
    exact value_zero H hL h _ _ x b hf
  rw [he]
  exact hasDerivAt_const _ _

theorem derivative_zero_site (hL : (L : ℝ) ≤ H.s) (h : KernelRange D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (z : LiftLabel (Sites X i) n)
    (hf : H.s^26 < H.U.dist (H.T.blockOf D.grid H.U x.1) (actualParent H z.1)) :
    kernelDeriv D X i q V x b z = 0 := by
  classical
  unfold kernelDeriv liftBasisDeriv
  apply LocScore.wordDeriv_singleton
  let γ := LocScore.siteCurve z.1 (Bg.planeGenerator z.2) (Sum.elim q V)
  have he : (fun t : ℝ => D.kernel X i (γ t ∘ Sum.inl) (γ t ∘ Sum.inr) x b) =
      fun _ => D.kernel X i q V x b := by
    funext t
    apply h.agree x b
    · intro y hy
      have hne : Sum.inl y ≠ z.1 := by
        intro he
        have hh := parent_distance_le_fine H x.1 y
        rw [← he] at hf
        change H.s^26 < H.U.dist (H.T.blockOf D.grid H.U x.1)
          (H.T.blockOf D.grid H.U y) at hf
        change H.T.dist x.1 y ≤ H.s^18 at hy
        linarith [radius_le H hL]
      apply Subtype.ext
      change (γ t (Sum.inl y) : Amb n) = _
      rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew z.2), ite_eq_right hne]
      rfl
    · intro Y hY
      have hne : Sum.inr Y ≠ z.1 := by
        intro he
        have hh := parent_distance_le H x.1 Y
        rw [← he] at hf
        change H.s^26 < H.U.dist (H.T.blockOf D.grid H.U x.1) Y at hf
        change X.liftParentDist D.grid i x.1 Y ≤ H.s^18 at hY
        linarith [radius_le H hL, Nat.cast_nonneg (α := ℝ) L]
      apply Subtype.ext
      change (γ t (Sum.inr Y) : Amb n) = _
      rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew z.2), ite_eq_right hne]
      rfl
  change HasDerivAt (fun t => D.kernel X i (γ t ∘ Sum.inl) (γ t ∘ Sum.inr) x b) 0 0
  rw [he]
  exact hasDerivAt_const _ _

end SigmaModel.PinLocalBoundsAux
