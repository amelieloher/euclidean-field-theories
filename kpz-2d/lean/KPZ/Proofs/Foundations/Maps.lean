module

public import KPZ.Proofs.Foundations.Maps.MapNoise
public import KPZ.Proofs.Foundations.Maps.RegularStability
public import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps

/-!
# White noise under isometries, space-time maps, Cameron–Martin shifts and resampling

Root module. It proves

* `KPZ.mapNoise_isWhiteNoise` (`MapNoise.Stmt`): the image of a white noise under a measure-scaling
  map of space-time is a white noise (`KPZ.mapNoise` is the image
  noise of `Statements/Transform.lean`);
* `KPZ.spaceTimeMaps` (`SpaceTimeMaps.Stmt`): the time shift with translation, the time reversal
  and the change of units satisfy its hypothesis;
* `KPZ.Foundations.regularStability` (`RegularStability.Stmt`): regular white noise is stable
  under linear isometries, Cameron–Martin shifts and resampling.

The finite-dimensional Cameron–Martin theorem is in `Maps/CameronMartinFinite.lean`.
-/
