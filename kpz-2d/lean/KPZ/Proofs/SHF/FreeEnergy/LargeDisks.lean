module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Assembly

/-!
# Corollary 1.2 of the SHF paper (large disks)

Source: `paper-shf/sections/01-introduction.tex:258-264` (Corollary 1.2 `c.BCT`), proof
`06-fluctuations.tex:200-212`.

`KPZ.SHF.largeDisks_of : TheoremC.Stmt → LargeDisks.Stmt` (`LargeDisks/Assembly.lean`). Theorem C
is used through its part (e) (the `L¹` bound for the disk `B̄_1` at time one), which
replaces Lemma 6.2 in Step 1 (`LargeDisks/Disk.lean`, `LargeDisks/Many.lean`).

Files: `Translate.lean` (translates of reference limit points), `Disk.lean` (one disk),
`Grid.lean` (disjoint disks in a disk), `Count.lean` (Markov count), `Many.lean` (Step 1),
`Assembly.lean` (Step 2).
-/
