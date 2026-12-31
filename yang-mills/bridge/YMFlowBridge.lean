import YMFlowBridge.Defs.Read
import YMFlowBridge.Defs.Sampler
import YMFlowBridge.Defs.Cover
import YMFlowBridge.Defs.Average
import YMFlowBridge.Defs.Energy
import YMFlowBridge.Defs.Multiplier
import YMFlowBridge.Statements.Group
import YMFlowBridge.Statements.Params
import YMFlowBridge.Statements.Local
import YMFlowBridge.Statements.Average
import YMFlowBridge.Statements.Flow
import YMFlowBridge.Statements.Hessian
import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Assembly
import YMFlowBridge.Tests
import YMFlowBridge.Smoke

/-! # The Bridge

Root module of the Bridge: the statements (`Defs/`, `Statements/`, `Assembly.lean`), their tests, the smoke test of the
environment, and nothing else. Proofs live in `Proofs/<X>.lean` (see `README.md`); they are not imported here. Files here are not `module`s,
because they import OpenAI's code. -/
