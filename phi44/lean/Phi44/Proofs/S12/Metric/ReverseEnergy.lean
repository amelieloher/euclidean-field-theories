module

public import Phi44.Proofs.S12.Metric.ReverseData

/-!
# The flow equation along the reversed chain

The step from depth `d + 1` to depth `d` is the same renormalization
step as that from level `j` to level `j + 1`. This is the energy
identification required for paper line 4017.
-/

namespace Phi44.Proofs

private theorem metric_transport_energy_trans {a b c : ℕ} (h : a = b) (h' : b = c)
    (H : TorusField a → ℝ) :
    transportEnergy h' (transportEnergy h H) = transportEnergy (h.trans h') H := by
  subst b
  subst c
  rfl

private theorem metric_transport_energy_cast {a b : ℕ} (h : a = b) (H : TorusField a → ℝ) :
    transportEnergy h H = fun φ => H (castField h.symm φ) := by
  subst b
  rfl

/-- At every reversed depth the energy is the corresponding forward
energy on the side of the reversed chain. -/
public theorem metric_reverse_energy_level (C : ObservationChain) (e n d j : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d ≤ n) (hj : e + (n - d) = j + 1)
    (hs : C.side j = chainSide C.b (C.extSide (e + n)) d) :
    transferReverseEnergy C e n he hn d = transportEnergy hs (C.H j) := by
  cases d with
  | zero =>
    rw [metric_reverse_energy_top]
    have hj' : j = e + n - 1 := by omega
    subst j
    rfl
  | succ d =>
    have h : d < n := by omega
    have hc : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d :=
      metric_reverse_side C e n d (j + 1) he hn (by omega) (by omega)
    rw [metric_reverse_energy_step C e n d j he hn h hj hc]
    have heq : C.stepEnergy j (by omega) = transportEnergy (C.side_step j (by omega)) (C.H j) :=
      (metric_transport_energy_cast _ _).symm
    rw [heq, metric_transport_energy_trans]

private theorem metric_rg_transport {b a a' : ℕ} [NeZero b] [NeZero a] [NeZero a']
    (h : a = a') (H : TorusField (b * a) → ℝ) :
    rgStep b a' (transportEnergy (congrArg (b * ·) h) H) =
      transportEnergy h (rgStep b a H) := by
  subst a'
  rfl

/-- The reversed energies of a depth chain satisfy the exact flow
equation at every step. -/
public theorem metric_reverse_rg_step {b Q M : ℕ} [NeZero b] [NeZero Q]
    (mass g : ℝ) (e n d : ℕ) (he : 0 < e) (hn : e + n ≤ M + 1) (hd : d < n) :
    let C := depthChain b Q M mass g
    let H := transferReverseEnergy C e n he hn
    H d = rgStep b (chainSide b (C.extSide (e + n)) d) (H (d + 1)) := by
  intro C H
  let j := e + (n - (d + 1)) - 1
  have hj : e + (n - (d + 1)) = j + 1 := by dsimp [j]; omega
  have hjM : j + 1 ≤ M := by dsimp [j]; omega
  have hs : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d :=
    metric_reverse_side C e n d (j + 1) he hn (by omega) (by omega)
  change transferReverseEnergy C e n he hn d =
    rgStep C.b (chainSide C.b (C.extSide (e + n)) d) (transferReverseEnergy C e n he hn (d + 1))
  rw [metric_reverse_energy_level C e n d (j + 1) he hn (by omega) (by omega) hs,
    metric_reverse_energy_step C e n d j he hn hd hj hs, metric_rg_transport hs]
  apply congrArg (transportEnergy hs)
  have hstep : C.stepEnergy j (by exact hjM) = stepEnergy b Q M mass g j := by
    rw [stepEnergy_eq _ _ _ _ _ _ hjM]
    exact (metric_transport_energy_cast _ _).symm
  change flowEnergy b Q M mass g (j + 1) = rgStep b _ (C.stepEnergy j hjM)
  rw [hstep, flowEnergy_succ _ _ _ _ _ _ hjM]
  rfl

end Phi44.Proofs
