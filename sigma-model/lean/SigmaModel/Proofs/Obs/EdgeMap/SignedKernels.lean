module

public import SigmaModel.Proofs.Obs.EdgeMap.Correction

/-! Signed reindexing of kernel identities for square averaging, L980–L984. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

/-- A signed relabeling of an index set. -/
structure SignedEquiv (X Y : Type) where
  equiv : X ≃ Y
  sign : X → ℝ
  sign_sq : ∀ x, sign x * sign x = 1

/-- Relabel the row and column of a kernel, including the two orientation signs. -/
def signedPull {X Y X' Y' : Type} (e : SignedEquiv X X') (f : SignedEquiv Y Y')
    (K : X' → Y' → ℝ) (x : X) (y : Y) : ℝ :=
  e.sign x * f.sign y * K (e.equiv x) (f.equiv y)

theorem signedPull_mul {X Y Z X' Y' Z' : Type}
    (e : SignedEquiv X X') (f : SignedEquiv Y Y') (g : SignedEquiv Z Z')
    (K : X' → Y' → ℝ) (J : Y' → Z' → ℝ) :
    kerMul (signedPull e f K) (signedPull f g J) =
      signedPull e g (kerMul K J) := by
  funext x z
  simp only [kerMul,signedPull,← tsum_mul_left]
  rw [← f.equiv.tsum_eq]
  apply tsum_congr
  intro y
  calc
    _ = e.sign x*g.sign z*(f.sign y*f.sign y) *
        (K (e.equiv x) (f.equiv y)*J (f.equiv y) (g.equiv z)) := by ring
    _ = _ := by rw [f.sign_sq,mul_one]

theorem signedPull_transpose {X Y X' Y' : Type}
    (e : SignedEquiv X X') (f : SignedEquiv Y Y') (K : X' → Y' → ℝ) :
    kerT (signedPull e f K) = signedPull f e (kerT K) := by
  funext y x
  simp only [kerT,signedPull,mul_comm (e.sign x)]

theorem signedPull_abs {X Y X' Y' : Type}
    (e : SignedEquiv X X') (f : SignedEquiv Y Y') {K : X' → Y' → ℝ}
    (h : ObsFold.AbsBound K) : ObsFold.AbsBound (signedPull e f K) := by
  obtain ⟨r,s,hr,hs,h⟩ := h
  have habs {U V : Type} (e : SignedEquiv U V) (x : U) : |e.sign x| = 1 := by
    have h := e.sign_sq x
    have h' : |e.sign x| * |e.sign x| = 1 := by rw [← abs_mul,h,abs_one]
    nlinarith [abs_nonneg (e.sign x)]
  have he (x : X) (y : Y) : ‖signedPull e f K x y‖ = ‖K (e.equiv x) (f.equiv y)‖ := by
    simp only [signedPull,Real.norm_eq_abs,abs_mul,habs,one_mul]
  refine ⟨r,s,hr,hs,fun x => ?_,fun y => ?_⟩
  · simp only [Bg.KernelBound,zero_mul,Real.exp_zero,one_mul,he] at *
    exact ⟨f.equiv.summable_iff.mpr (h.1 (e.equiv x)).1,
      (f.equiv.tsum_eq _).le.trans (h.1 (e.equiv x)).2⟩
  · simp only [Bg.KernelBound,zero_mul,Real.exp_zero,one_mul,he] at *
    exact ⟨e.equiv.summable_iff.mpr (h.2 (f.equiv y)).1,
      (e.equiv.tsum_eq _).le.trans (h.2 (f.equiv y)).2⟩

/-- Both edge-map identities are invariant under signed relabeling of the four index sets. -/
theorem map_identity_pull {E H X Y : Type}
    (e : SignedEquiv E E) (f : SignedEquiv H H)
    (x : SignedEquiv X X) (y : SignedEquiv Y Y)
    (T : E → H → ℝ) (D : E → X → ℝ) (D' : H → Y → ℝ)
    (Q : Y → X → ℝ) (W : E → Y → ℝ) (B : H → H → ℝ)
    (hD : signedPull e x D = D) (hD' : signedPull f y D' = D')
    (hQ : signedPull y x Q = Q) (hW : signedPull e y W = W)
    (hB : signedPull f f B = B)
    (h1 : kerMul (kerT T) D = kerMul D' Q)
    (h2 : kerMul (kerMul T B) D' = W) :
    kerMul (kerT (signedPull e f T)) D = kerMul D' Q ∧
      kerMul (kerMul (signedPull e f T) B) D' = W := by
  constructor
  · rw [signedPull_transpose,← hD, signedPull_mul,h1,← signedPull_mul,hD',hQ]
  · rw [← hD', ← hB, signedPull_mul, signedPull_mul,h2,hW]

end SigmaModel.ObsEdgeMap
