module

public import YMFlow.M1.Proofs.Sbar.Fam
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem mulPS_inv_mulPS (σ' σ : PointSym) : Lib.LatticeSym.mulPS (inversePointSym σ') (Lib.LatticeSym.mulPS σ' σ) = σ := by
  refine Prod.ext (Equiv.ext fun i => by simp [Lib.LatticeSym.mulPS, inversePointSym]) (funext fun k => ?_)
  simp [Lib.LatticeSym.mulPS, inversePointSym]

theorem inv_mulPS_mulPS (σ' σ : PointSym) : Lib.LatticeSym.mulPS σ' (Lib.LatticeSym.mulPS (inversePointSym σ') σ) = σ := by
  have h := mulPS_inv_mulPS (inversePointSym σ') σ
  rwa [Lib.LatticeSym.inv_inv_PS] at h

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem mem_idx (p : PointSym × Finset (Link (Torus L))) :
    p ∈ idx L α ↔ Lib.OneStep.Ret L α p.2 ∧ p.2.Nonempty := by
  simp [idx]

theorem key_mulPS (τ σ : PointSym) (X : Finset (Link (Torus L))) :
    key (Lib.LatticeSym.mulPS τ σ, X) = τ.imageSet (key (σ, X)) := Lib.LatticeSym.imageSet_mul τ σ _

theorem eY_inv (σ' : PointSym) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    eY d.E α (σ'.imageSet Y) V = eY d.E α Y ((σ'.toSym : Sym ℤ).pull V) := by
  unfold eY
  congr 1
  refine Finset.sum_nbij' (fun p => (Lib.LatticeSym.mulPS (inversePointSym σ') p.1, p.2))
    (fun p => (Lib.LatticeSym.mulPS σ' p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨(mem_idx _).2 ((mem_idx p).1 h1), ?_⟩
    rw [key_mulPS, h2, Lib.LatticeSym.imageSet_inv_imageSet]
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨(mem_idx _).2 ((mem_idx p).1 h1), ?_⟩
    rw [key_mulPS, h2]
  · intro p _
    simp [inv_mulPS_mulPS]
  · intro p _
    simp [mulPS_inv_mulPS]
  · intro p _
    unfold tm
    simp only
    rw [← Lib.LatticeSym.pull_mul, inv_mulPS_mulPS]

end

end YMFlow.M1.Sbar
