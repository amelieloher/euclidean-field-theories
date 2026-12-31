/-
Copyright 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology
public import KPZ.Proofs.Foundations.RandomMeasure.Random
public import KPZ.Proofs.Foundations.RandomMeasure.GeneralTightness
public import KPZ.Proofs.Foundations.RandomMeasure.PlanePairInterface

/-! # The random-measure layer

Positive locally finite (Radon) measures on a locally compact second-countable Hausdorff space,
the vague topology, its Polishness and metrisability, random measures and their convergence in
law, the tightness criterion from bounds on compact sets, and the determination of laws by
finitely many compact-test pairings. This module only imports the others.

Adapted from `Critical2DKPZ/RandomMeasure/` (S. Armstrong, Critical2DKPZ, public Lean library).
-/
