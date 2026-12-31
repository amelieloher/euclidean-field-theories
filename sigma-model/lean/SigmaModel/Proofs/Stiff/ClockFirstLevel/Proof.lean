module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Stiff.InitialGrid.Main
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm

/-!
# ClockFirstLevel: level zero from the bounds on the histories

`ClockFirstLevel.Stmt`, P2:L2890–2901, L2993. `CompactInitialGrid` gives the energies, the kernels
and their bounds at the width `h`. At level zero the formal polynomials of the trajectory vanish
(`ZeroLevel`), so the jets of level zero are the errors against the nearest neighbour energy, with
the constant 1, which is at most every `r.e m`. The tensor errors pass from the width `h` to
`h₁ ≤ h`.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix

namespace SigmaModel

namespace ClockFirstLevel

/-- `(b⁻¹)^x = b^(-x)` for a nonnegative strength. -/
private theorem inv_rpow_eq {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : b⁻¹ ^ x = b ^ (-x) := by
  rw [Real.inv_rpow hb, Real.rpow_neg hb]

/-- An error with the constant 1 at the width `h` is an error with any constant `c ≥ 1` at a
smaller width. -/
private theorem tensor_error {d m R : ℕ} [NeZero R] (hm : 0 < m) {h h₁ c x y : ℝ}
    (hh : h₁ ≤ h) (hc : 1 ≤ c) (hy : 0 ≤ y) (hxy : x = y)
    {T : DriftTensor d (Site R R) m}
    (hT : driftTensorNorm (fun x y => siteDist x y) h T ≤ ENNReal.ofReal x) :
    driftTensorNorm (fun x y => siteDist x y) h₁ T ≤ ENNReal.ofReal (c * y) := by
  refine (DriftMapOneStepBounds.tensorNorm_rate_mono _ (fun _ _ => Nat.cast_nonneg _)
    hm hh T).trans (hT.trans (ENNReal.ofReal_le_ofReal ?_))
  exact hxy.le.trans (le_mul_of_one_le_left hy hc)

end ClockFirstLevel

open ClockFirstLevel in
/-- Level zero of the clock from the bounds on the histories. P2:L2890–2901, L2993. -/
theorem ClockFirstLevel.proof : ClockFirstLevel.Stmt := by
  intro d hd r hS hL hF hκ hZ v hv hv' C c hC hc
  have hτ : 0 < r.t.τ := hL.valid.2.2.2.2.1
  have hh : 0 < r.h := hS.width.1
  have hs₀ : 1 ≤ r.s₀ := by
    have := hS.margin.2
    omega
  obtain ⟨b₀, hb₀, H⟩ := CompactInitialGrid.proof d hd r.F hF v r.h r.cK r.csp r.η r.α
    (by linarith) hh hv hS.entry.1 hS.entry.2 hS.space.1 hS.space.2 hS.increment hv'
    hS.history.1 (lt_min hS.history.2.1 hS.history.2.2.1) r.A r.E hS.strip.1 hS.strip.2.1
    r.L (by have := hS.side.1; omega) r.t.τ C c r.M' r.p r.CL hτ hC hc hS.regular.2.1
    hS.regular.2.2 hS.strip.2.2.1 r.M hS.regular.1 r.s₀ hs₀
  refine ⟨b₀, hb₀, ?_⟩
  intro β hβ R R' _ _ hR hRR Z Z' hZi hZi' hsym h1 h2 h3
  have hβ0 : 0 ≤ β := zero_le_one.trans (hb₀.trans hβ)
  obtain ⟨K, K', hK, hK', hsymU, hbound, hker, hfirst, hjet, hinc, hinc', hpair, hstrip⟩ :=
    H β hβ R R' hR hRR Z Z' hZi hZi' hsym h1 h2 h3
  refine ⟨K, K', ?_⟩
  obtain ⟨hZK, hZjets⟩ := hZ β⁻¹
  obtain ⟨hF4, hG6⟩ := hZjets R' (by omega)
  have hw : r.h₁ ≤ r.h := hS.width.2.2.2
  refine
    { actual := ⟨hK, hinc⟩
      reference := ⟨hK', hinc'⟩
      symmetry := hsymU
      pair := hpair
      bound := by rwa [hκ]
      kernel := hker
      strip := hstrip
      affine := fun h => absurd h (lt_irrefl 0)
      jets := ?_
      first := fun _ => hfirst }
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun y => referenceLift R' laplaceForm K' y - ((r.T 0).eval β⁻¹).K 0 y) =
        referenceLift R' laplaceForm K' - laplaceForm := by
      funext y
      rw [hZK y]
      rfl
    rw [e, inv_rpow_eq hβ0]
    exact hfirst.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (Real.rpow_nonneg hβ0 _) (hS.errors 2)))
  · rw [hF4]
    refine tensor_error (by norm_num) hw (hS.errors 4) (Real.rpow_nonneg (by positivity) _) ?_
      (hjet 4 (Or.inl rfl))
    rw [inv_rpow_eq hβ0]
    congr 1
    norm_num
  · rw [hG6]
    refine tensor_error (by norm_num) hw (hS.errors 6) (Real.rpow_nonneg (by positivity) _) ?_
      (hjet 6 (Or.inr rfl))
    rw [inv_rpow_eq hβ0]
    congr 1
    norm_num

end SigmaModel
