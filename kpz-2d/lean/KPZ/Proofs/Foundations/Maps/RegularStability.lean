module

public import KPZ.Statements.Foundations.Transform
import KPZ.Proofs.Foundations.Maps.CameronMartin
import KPZ.Proofs.Foundations.Maps.Isometry
import KPZ.Proofs.Foundations.Maps.Resample

/-!
# Stability of regular white noise

`RegularStability`: regular white noise is stable under composition with linear isometries
(`Maps.isRegularWhiteNoise_comp_isometry`), under Cameron–Martin shifts
(`Maps.isRegularWhiteNoise_shift`) and under resampling off a measurable region
(`Maps.isRegularWhiteNoise_resample`).
-/

namespace KPZ.Foundations

/-- **Stability of regular white noise** (`RegularStability`). -/
public theorem regularStability : RegularStability.Stmt := by
  intro l Ω _ P _ ξ hξ
  exact ⟨fun _ U => Maps.isRegularWhiteNoise_comp_isometry hξ U,
    fun f => Maps.isRegularWhiteNoise_shift hξ f,
    fun _ hξ' hind _ hS => Maps.isRegularWhiteNoise_resample hξ hξ' hind hS⟩

end KPZ.Foundations
