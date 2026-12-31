module

public import KPZ.Proofs.Sec09a.LevelCap.Cap
public import KPZ.Proofs.Sec09a.LevelCap.Displacement

/-!
# Estimate (9.10) and the displacement bounds after it

See Section 9.3. `KPZ.levelCap_of` is the bounds (9.10) from
Lemma 9.8 (`LevelCap/Cap.lean`), `KPZ.levelDisplacement_of` the displacement bounds
from Lemma 9.6(ii) (`LevelCap/Displacement.lean`), `LevelCap/Window.lean` the arithmetic
of the window `u + 2⌈u e^{3ℓ/32}⌉ < s e^ℓ`.
-/
