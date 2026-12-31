module

public import Phi44.Defs.S9.TunedFlow

/-!
# Combining statements about the setup

`TunedSetup.Eventually` is closed under monotone consequences and finite conjunctions, and the odd integer `b` of the setup
is eventually at least `3`.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

namespace MobilityAux

/-- Monotonicity of `TunedSetup.Eventually`. -/
public theorem tunedEventually_mono {A B : Phi44.TunedSetup → Prop} (h : ∀ D, A D → B D)
    (hA : Phi44.TunedSetup.Eventually A) : Phi44.TunedSetup.Eventually B := by
  unfold Phi44.TunedSetup.Eventually at *
  filter_upwards [hA] with k hk
  filter_upwards [hk] with b hb
  intro hb0 ho
  filter_upwards [hb hb0 ho] with θ hθ
  intro Q hQ hr
  filter_upwards [hθ Q hQ hr] with C hC
  filter_upwards [hC] with K hK
  exact h _ hK

/-- Conjunction in `TunedSetup.Eventually`. -/
public theorem tunedEventually_and {A B : Phi44.TunedSetup → Prop} (hA : Phi44.TunedSetup.Eventually A)
    (hB : Phi44.TunedSetup.Eventually B) : Phi44.TunedSetup.Eventually (fun D => A D ∧ B D) := by
  unfold Phi44.TunedSetup.Eventually at *
  filter_upwards [hA, hB] with k hkA hkB
  filter_upwards [hkA, hkB] with b hbA hbB
  intro hb ho
  filter_upwards [hbA hb ho, hbB hb ho] with θ hθA hθB
  intro Q hQ hr
  filter_upwards [hθA Q hQ hr, hθB Q hQ hr] with C hCA hCB
  filter_upwards [hCA, hCB] with K hKA hKB
  exact ⟨hKA, hKB⟩

/-- The odd integer `b` of the setup is eventually `≥ 3`. -/
public theorem tunedEventually_three_le_b : Phi44.TunedSetup.Eventually (fun D => 3 ≤ D.b) := by
  unfold Phi44.TunedSetup.Eventually
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with b hb
  intro hb0 ho
  refine Filter.Eventually.of_forall fun θ Q hQ hr => ?_
  exact Filter.Eventually.of_forall fun C => Filter.Eventually.of_forall fun K => hb

end MobilityAux

end Phi44.Proofs
