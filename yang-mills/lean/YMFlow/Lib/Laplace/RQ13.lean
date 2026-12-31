module

public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Laplace.RQ10

/-!
# The coordinates of the critical field

`ustarT V` is a critical point of `Φ(·, V)` in the region of radius `r` (`1` if there is none), and
`cfun B ∈ ℝ^{free links × basis}` the coordinates of `log U_*(exp B)`. With the critical-field statement
(l.criticalfield (i)): `cfun` is `C^∞` where `|exp B_f| < r'`, `cfun 0 = 0`, and `exp(ext(cfun B)) = U_*(exp B)`.

Taken from `YMFlow.M3.Proofs.Reproduction.CritC`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

open Classical in
/-- A critical point in the region (`1` if there is none). -/
def ustarT (K : Construction N ε) (W0 : LocalAction N c Cj) (r : ℝ) (Lc : ℕ+)
    (V : Field (Torus Lc) (SU N)) : Field (Torus (K.fineSide Lc)) (SU N) :=
  if h : ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U then Classical.choose h else 1

theorem ustarT_spec (K : Construction N ε) (W0 : LocalAction N c Cj) (r : ℝ) (Lc : ℕ+)
    {V : Field (Torus Lc) (SU N)} (h : ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U) :
    IsCriticalT K W0 r V (ustarT K W0 r Lc V) := by
  unfold ustarT
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem isCritFamT_ustarT (K : Construction N ε) (W0 : LocalAction N c Cj) {r r' : ℝ} (Lc : ℕ+)
    (hex : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U) :
    _root_.YMFlow.M2.IsCritFamT K W0 r r' (ustarT K W0 r Lc) :=
  fun V hV => ustarT_spec K W0 r Lc (hex V hV)

/-- The coordinates of `log U_*(exp B)` on the free links. -/
def cfun (K : Construction N ε) (W0 : LocalAction N c Cj) (r : ℝ) (Lc : ℕ+) (B : Field (Torus Lc) (Lie N)) :
    EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) :=
  WithLp.toLp 2 (fun p => inner ℝ (lieBasis N p.2) (logSU (ustarT K W0 r Lc (expField B) p.1.1)))

theorem contDiffAt_cfun (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) {r r' : ℝ}
    (Lc : ℕ+)
    (hex : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U)
    (hsm : ∀ Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N),
      _root_.YMFlow.M2.IsCritFamT K W0 r r' Ustar →
        ∀ V₀ : Field (Torus Lc) (SU N), (∀ f, absSU (V₀ f) < r') →
          ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
            SmoothSlicesAt j (_root_.YMFlow.M2.coarseChart
              (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0)
    {B₀ : Field (Torus Lc) (Lie N)} (hB₀ : ∀ f, absSU (expSU (B₀ f)) < r') :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cfun K W0 r Lc) B₀ := by
  refine contDiffAt_euclidean.2 fun p => ?_
  exact contDiffAt_of_coarseChart H (fun V => inner ℝ (lieBasis N p.2) (logSU (ustarT K W0 r Lc V p.1.1))) B₀
    (fun j => hsm _ (isCritFamT_ustarT K W0 Lc hex) (expField B₀) hB₀ p.1.1 p.2 j)

theorem expField_zero' {L : ℕ+} (hN : 0 < N) : expField (0 : Field (Torus L) (Lie N)) = 1 := by
  have := hN
  funext e
  exact YMFlow.Lib.SUChart.expSU_zero'

/-- `cfun 0 = 0`: the flat field is the critical point at `V = 1`. -/
theorem cfun_zero (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) {r : ℝ} (hr : 0 ≤ r)
    (Lc : ℕ+) (h1 : ∃! U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r (1 : Field (Torus Lc) (SU N)) U) :
    cfun K W0 r Lc 0 = 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hU : ustarT K W0 r Lc 1 = 1 :=
    h1.unique (ustarT_spec K W0 r Lc h1.exists) (isCriticalT_one H K W0 Lc hr)
  unfold cfun
  rw [expField_zero' hN, hU]
  ext p
  simp [YMFlow.Lib.SUChart.logSU_one]

/-- `exp(ext(cfun B)) = U_*(exp B)`. -/
theorem expField_extL_cfun (K : Construction N ε) (W0 : LocalAction N c Cj) {r η : ℝ} (Lc : ℕ+)
    (hη : ∀ V : SU N, absSU V ≤ η → expSU (logSU V) = V) (hrη : r / 2 ≤ η) {B : Field (Torus Lc) (Lie N)}
    (hcrit : IsCriticalT K W0 r (expField B) (ustarT K W0 r Lc (expField B)))
    (hhalf : ∀ e, absSU (ustarT K W0 r Lc (expField B) e) ≤ r / 2) :
    expField (extL K.b (K.fineSide Lc) (cfun K W0 r Lc B)) = ustarT K W0 r Lc (expField B) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  funext e
  by_cases he : inTreeT K.b e
  · rw [expField, extL_tree _ he, YMFlow.Lib.SUChart.expSU_zero', hcrit.2.1.1 e he]
  · rw [expField, show e = (⟨e, he⟩ : FreeT K.b (K.fineSide Lc)).1 from rfl, extL_free, coordE_apply]
    have hs : ∑ a, (cfun K W0 r Lc B) (⟨e, he⟩, a) • lieBasis N a =
        logSU (ustarT K W0 r Lc (expField B) e) := by
      simp only [cfun, PiLp.toLp_apply]
      exact (lieBasis N).sum_repr' _
    rw [hs]
    exact hη _ ((hhalf e).trans hrη)

end YMFlow.Lib.Laplace
