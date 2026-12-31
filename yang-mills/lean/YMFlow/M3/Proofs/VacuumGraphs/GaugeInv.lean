module

public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.Critical.RY5

/-!
# Gauge invariance of `Φ` under gauge transformations which are one at the coarse points

`Q_e(g·U) = g(by) Q_e(U) g(by+b e_i)⁻¹` (part (iii) of the averaging axiom on fields with small plaquettes),
so `Q_e(g·U) = Q_e(U)` when `g` is one on `bℤ⁴`; `W₀` is gauge invariant; hence `Φ(g·U, V) = Φ(U, V)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `Q_e(g·U) = Q_e(U)` for `g` one at the coarse points and `U` with small plaquettes. -/
theorem qLocal_gaugeAct (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus (K.fineSide Lc)) N)
    (hg : ∀ x, InCoarseT K.b x → g x = 1) (U : Field (Torus (K.fineSide Lc)) (SU N))
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (e : Link (Torus Lc)) :
    K.qLocal (gaugeAct g U) e = K.qLocal U e := by
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have hT : ∀ p, absSU (hol (gaugeAct g U) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj]; exact hU p
  have fT : ∀ ω, K.Q h (gaugeAct g U) ω e = K.qLocal (gaugeAct g U) e := fun ω =>
    K.Q_flat h _ ω e fun p _ => hT p
  have fU : ∀ ω, K.Q h U ω e = K.qLocal U e := fun ω => K.Q_flat h _ ω e fun p _ => hU p
  have key := YMFlow.Lib.Misc.Q_gauge_pointwise K h g U e (fun ω ω' => by rw [fU, fU])
    (fun ω ω' => by rw [fT, fT]) (fun _ => 0)
  rw [fT, fU, hg _ (YMFlow.Lib.Critical.inCoarseT_cp h _), hg _ (YMFlow.Lib.Critical.inCoarseT_cp h _)] at key
  simpa using key

/-- `Φ(g·U, V) = Φ(U, V)` for `g` one at the coarse points and `U` with small plaquettes. -/
theorem torusPhi_gaugeAct (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+}
    (g : Gauge (Torus (K.fineSide Lc)) N) (hg : ∀ x, InCoarseT K.b x → g x = 1)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (V : Field (Torus Lc) (SU N)) :
    torusPhi K W0 (gaugeAct g U) V = torusPhi K W0 U V := by
  unfold torusPhi
  rw [YMFlow.Lib.Critical.onTorus_gaugeAct]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [qLocal_gaugeAct K g hg U hU f]

end YMFlow.M3.Proofs.VacuumGraphs
