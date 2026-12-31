module

public import YMFlow.M1.Proofs.Sbar.Count
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus11

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem torusTerm_eq_comp (f : Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) :
    torusTerm f x = fun U : Field (Torus L) (SU N) =>
      f (U ∘ (fun l : Link ℤ => (proj L l.1 + x, l.2))) := by
  funext U
  unfold torusTerm
  congr 1
  funext l
  simp only [translate, periodic, projLink, Function.comp_apply]
  rw [Lib.Misc.proj_add, Lib.Torus.proj_liftPt]

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tm_supDeriv_le (p : PointSym × Finset (Link (Torus L))) (Y : Finset (Link ℤ))
    (hk : key p = Y) (j : ℕ) : supDeriv (tm d.E p) Y j ≤ supDeriv (d.E p.2) p.2 j := by
  subst hk
  exact (Lib.Taylor.supDeriv_pull_le' (p.1.toSym : Sym ℤ) (et_dependsOn d.E p.2 (d.E_dep p.2)) j).trans
    (et_supDeriv_le d.E p.2 (d.E_dep p.2) j)

theorem eY_supDeriv_le (Y : Finset (Link ℤ)) (j : ℕ) (hj : j ≤ 6) :
    supDeriv (eY d.E α Y) Y j ≤ ENNReal.ofReal (Lib.OneStep.fac L) *
      ∑ p ∈ (idx L α).filter (fun p => key p = Y), supDeriv (d.E p.2) p.2 j := by
  unfold supDeriv
  refine iSup_le fun U => ?_
  have h := Lib.Taylor.derivX_avg_le ((idx L α).filter (fun p => key p = Y)) (tm d.E) (Lib.OneStep.fac L) Y U j (fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have := tm_isCk d (p := p)
    rw [h2] at this
    exact Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) this U hj)
  refine h.trans ?_
  rw [Lib.OneStep.ofReal_fac_eq]
  gcongr with p hp
  exact (Lib.Taylor.le_supDeriv _ _ U j).trans (tm_supDeriv_le d p Y (Finset.mem_filter.1 hp).2 j)

theorem sdiam_key_lt (p : PointSym × Finset (Link (Torus L))) (hp : p ∈ idx L α)
    (hL4 : 4 ≤ (L : ℕ)) : sdiam (key p) < (L : ℕ) := by
  obtain ⟨⟨hr1, hr2⟩, hne⟩ := (mem_idx p).1 hp
  have h1 := sdiam_imageSet_le p.1 (liftSet p.2)
  have h2 := sdiam_liftSet_le hne hr2
  unfold key
  omega

theorem eT_supDeriv_le (hL4 : 4 ≤ (L : ℕ)) (x : Pt (Torus L)) (Y : Finset (Link ℤ)) (j : ℕ)
    (hj : j ≤ 6) :
    supDeriv (torusTerm (eY d.E α Y) x) (torusImage x Y) j ≤ ENNReal.ofReal (Lib.OneStep.fac L) *
      ∑ p ∈ (idx L α).filter (fun p => key p = Y), supDeriv (d.E p.2) p.2 j := by
  have hψ : ∀ p ∈ (idx L α).filter (fun p => key p = Y),
      Set.InjOn (fun l : Link ℤ => (proj L l.1 + x, l.2)) (Y : Set (Link ℤ)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have := sdiam_key_lt p h1 hL4
    rw [h2] at this
    exact injOn_psi x Y this
  have hdep : ∀ p ∈ (idx L α).filter (fun p => key p = Y), DependsOn (tm d.E p) (Y : Set (Link ℤ)) := by
    intro p hp
    have := tm_dependsOn d (p := p)
    rwa [(Finset.mem_filter.1 hp).2] at this
  have hck : ∀ p ∈ (idx L α).filter (fun p => key p = Y), IsCk 6 (tm d.E p) Y := by
    intro p hp
    have := tm_isCk d (p := p)
    rwa [(Finset.mem_filter.1 hp).2] at this
  have heq : torusTerm (eY d.E α Y) x = fun U : Field (Torus L) (SU N) =>
      Lib.OneStep.fac L * ∑ p ∈ (idx L α).filter (fun p => key p = Y), torusTerm (tm d.E p) x U := rfl
  unfold supDeriv
  refine iSup_le fun U => ?_
  rw [heq]
  have h := Lib.Taylor.derivX_avg_le ((idx L α).filter (fun p => key p = Y))
    (fun p => torusTerm (tm d.E p) x) (Lib.OneStep.fac L) (torusImage x Y) U j (fun p hp => by
      rw [torusTerm_eq_comp]
      have := Lib.Taylor.isCk_transport (fun l : Link ℤ => (proj L l.1 + x, l.2)) (hψ p hp) (hdep p hp) (hck p hp)
      exact Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) this U hj)
  refine h.trans ?_
  rw [Lib.OneStep.ofReal_fac_eq]
  gcongr with p hp
  rw [torusTerm_eq_comp]
  refine (Lib.Taylor.le_supDeriv _ _ U j).trans ?_
  refine (Lib.Taylor.supDeriv_transport_le (fun l : Link ℤ => (proj L l.1 + x, l.2)) (hψ p hp) (hdep p hp) j).trans ?_
  exact tm_supDeriv_le d p Y (Finset.mem_filter.1 hp).2 j

end

end YMFlow.M1.Sbar
