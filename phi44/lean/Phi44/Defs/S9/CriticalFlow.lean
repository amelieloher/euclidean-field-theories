module

public import Phi44.Defs.S9.TunedFlow

/-!
# The critical flow (paper, Section 9.3, lines 2903–2928)

"The limits of the coupling and the stiffness of the tuned tori form the critical flow, and the limit of its stiffnesses is
the number `ν_∞` of Theorem A" (line 2906).

Rulings D7 and D9.3: the tuned tori and the critical flow are the fields of the one structure `TunedFlow D g`
(`Phi44.Defs.S9.TunedFlow`), and no object of this section is defined by a limit or a choice. This module only
re-exports it (users of the earlier names import this path). The earlier names and their replacements:

| earlier name (removed) | replacement |
|---|---|
| `tunedMass b Q M θ g C̄ K'` | `T.lam M`, with `T.isTunedMass` (`IsTunedMass`) |
| `tunedNu b Q θ g C̄ K' M m`, `tunedG …` | `T.nu M m`, `T.coup M m`, with `T.isFlowCoords` (`IsFlowCoords`) |
| `criticalNu b Q θ g C̄ K' m`, `criticalG …` (`limUnder`) | `T.critNu m`, `T.critG m`, with `T.tendsto_nu`, `T.tendsto_coup` |
| `flowStiffness b Q θ g C̄ K'` (`limUnder`) | no object: Proposition 9.5 (`Phi44.CriticalFlow.Stmt`) asserts `∃ ν_∞` with `T.critNu → ν_∞` and its bounds; it is `stiffness g` of Part I by Section 10 (rule 3: one object `ν_∞`) |

Here `T : TunedFlow D g` for a setup `D : TunedSetup` (`b = D.b`, `θ = D.θ`, `Q = D.Q`, `C̄ = D.Cbar`, `K' = D.K'`);
statements quantify over all `T` (the fields are determined at `M ≥ 1`), and `TunedFlowExists.Stmt` states that there is one.
-/
