module

public import KPZ.Proofs.Foundations.InformationMore.Split
public import KPZ.Statements.Foundations.EntropySplit
public import KPZ.Proofs.Foundations.Information.ChainRule
import KPZ.Proofs.Foundations.Information.LogLikelihood
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional information: entropy split and transport under a map

`condMutualInfoEntropySplit` (`H(X | 𝒢) = I(X; 𝒜 | 𝒢) + H(X | 𝒜 ∨ 𝒢)`) and
`condMutualInfoComap` (invariance under a measurable map), for the information estimates of
Section 9.1, Step 3 of the proof of Lemma 9.11 and Step 4 of the proof of Lemma 9.13.
The proofs rest on the chain rule for the log
likelihood ratio of `KPZ.Proofs.Foundations.Information`.
-/
