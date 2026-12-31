module

public import YMFlow.M1.Statements.Volume
public import Mathlib.Data.ZMod.Basic
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc11

/-!
# Marginal: the plaquettes around a finite set of links, and the projection to a torus
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

/-- The plaquette of the torus below a plaquette of `ℤ⁴`. -/
def plaqProj (L : ℕ+) (p : Plaq ℤ) : Plaq (Torus L) := (proj L p.1, p.2)

/-- Every link of `Y` lies on a plaquette of `plaqAround Y`. -/
theorem exists_plaq_of_mem {Y : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ Y) :
    ∃ p ∈ plaqAround Y, ∃ k, p.links k = e := by
  obtain ⟨x, d⟩ := e
  by_cases hd : d < 3
  · exact ⟨(x, ⟨(d, 3), hd⟩), Lib.Misc.mem_plaqAround.2 ⟨0, by simpa [Plaq.links] using he⟩, 0, by simp [Plaq.links]⟩
  · have h3 : d = 3 := by fin_cases d <;> simp_all [Fin.lt_def]
    subst h3
    exact ⟨(x, ⟨(0, 3), by decide⟩), Lib.Misc.mem_plaqAround.2 ⟨3, by simpa [Plaq.links] using he⟩, 3,
      by simp [Plaq.links]⟩

/-- A plaquette of a torus which has a boundary link above a link of `Y` lies below a plaquette of
`plaqAround Y`. -/
theorem exists_lift {L : ℕ+} {Y : Finset (Link ℤ)} {f : Link ℤ} (hf : f ∈ Y)
    {p' : Plaq (Torus L)} {k : Fin 4} (h : projLink L f = p'.links k) :
    ∃ p ∈ plaqAround Y, plaqProj L p = p' := by
  obtain ⟨x, ⟨i, j⟩, hij⟩ := p'
  obtain ⟨y, d⟩ := f
  have key : ∀ (z : Pt ℤ), (proj L z = x) → ∀ k' : Fin 4,
      (Plaq.links (z, ⟨(i, j), hij⟩) k').1 = y → (Plaq.links (z, ⟨(i, j), hij⟩) k').2 = d →
      ∃ p ∈ plaqAround Y, plaqProj L p = (x, ⟨(i, j), hij⟩) := by
    intro z hz k' h1 h2
    refine ⟨(z, ⟨(i, j), hij⟩), Lib.Misc.mem_plaqAround.2 ⟨k', ?_⟩, by simp [plaqProj, hz]⟩
    have : Plaq.links (z, ⟨(i, j), hij⟩) k' = (y, d) := Prod.ext h1 h2
    rw [this]; exact hf
  fin_cases k <;> simp [Plaq.links, projLink] at h <;> obtain ⟨hy, hd⟩ := h
  · exact key y hy 0 (by simp [Plaq.links]) (by simp [Plaq.links, hd])
  · refine key (y - unit i) ?_ 1 (by simp [Plaq.links]) (by simp [Plaq.links, hd])
    rw [Lib.Misc.proj_sub, Lib.Misc.proj_unit, hy]; abel
  · refine key (y - unit j) ?_ 2 (by simp [Plaq.links]) (by simp [Plaq.links, hd])
    rw [Lib.Misc.proj_sub, Lib.Misc.proj_unit, hy]; abel
  · exact key y hy 3 (by simp [Plaq.links]) (by simp [Plaq.links, hd])

theorem fst_mem_plaqPoints {Y : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ Y) :
    e.1 ∈ plaqPoints Y := by
  obtain ⟨p, hp, k, hk⟩ := exists_plaq_of_mem he
  exact ⟨p, hp, k, Or.inl (by rw [hk])⟩

theorem links_mem_plaqPoints {Y : Finset (Link ℤ)} {p : Plaq ℤ} (hp : p ∈ plaqAround Y) (k : Fin 4) :
    (p.links k).1 ∈ plaqPoints Y ∧ (p.links k).tgt ∈ plaqPoints Y :=
  ⟨⟨p, hp, k, Or.inl rfl⟩, ⟨p, hp, k, Or.inr rfl⟩⟩

theorem projLink_injOn {L : ℕ+} {Y : Finset (Link ℤ)} (h : Set.InjOn (proj L) (plaqPoints Y))
    {e e' : Link ℤ} (he : e.1 ∈ plaqPoints Y) (he' : e'.1 ∈ plaqPoints Y)
    (hee : projLink L e = projLink L e') : e = e' :=
  Prod.ext (h he he' (Prod.mk.inj hee).1) (Prod.mk.inj hee).2

theorem plaqProj_injOn {L : ℕ+} {Y : Finset (Link ℤ)} (h : Set.InjOn (proj L) (plaqPoints Y))
    {p p' : Plaq ℤ} (hp : p ∈ plaqAround Y) (hp' : p' ∈ plaqAround Y)
    (hpp : plaqProj L p = plaqProj L p') : p = p' :=
  Prod.ext (h (links_mem_plaqPoints hp 0).1 (links_mem_plaqPoints hp' 0).1
    (Prod.mk.inj hpp).1) (Prod.mk.inj hpp).2

end YMFlow.M1.Marginal
