module

public import YMFlow.M1.Proofs.Covariance.Pair
import YMFlow.Lib.Misc.Misc02

/-!
# Covariance: `T̄` maps finitely supported fields to finitely supported fields
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

/-- The index set of the first kind of displacement. -/
def dispFin1 (p : BlockParams) : Finset ((Fin p.r → Pt ℤ) × ℕ × Dir) :=
  Fintype.piFinset (fun _ : Fin p.r => centredCube p.b) ×ˢ (Finset.range p.b ×ˢ Finset.univ)

/-- The index set of the second kind of displacement. -/
def dispFin2 (p : BlockParams) : Finset (Link ℤ × Dir) := ballLinks (p.R₀ * p.b) ×ˢ Finset.univ

/-- The displacements at which `T̄` reads the field. -/
def dispSet (p : BlockParams) : Set (Pt ℤ) :=
  (fun t : (Fin p.r → Pt ℤ) × ℕ × Dir => ∑ k, t.1 k + ((t.2.1 : ℕ) : ℤ) • (unit t.2.2 : Pt ℤ)) ''
      (dispFin1 p : Set _) ∪
  (fun t : Link ℤ × Dir => t.1.1 + coarseZ p.b (unit t.2 : Pt ℤ)) '' (dispFin2 p : Set _) ∪
  (fun f : Link ℤ => f.1) '' ((ballLinks (p.R₀ * p.b) : Finset (Link ℤ)) : Set (Link ℤ))

theorem dispSet_finite (p : BlockParams) : (dispSet p).Finite :=
  (((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).union
    ((Finset.finite_toSet _).image _)

theorem Tb_eq_zero_of {p : BlockParams} (A : Link ℤ →₀ ℝ) (e : Link ℤ)
    (h : ∀ g ∈ A.support, ∀ d ∈ dispSet p, g.1 ≠ coarseZ p.b e.1 + d) : p.Tb ⇑A e = 0 := by
  have hz : ∀ g : Link ℤ, ∀ d ∈ dispSet p, g.1 = coarseZ p.b e.1 + d → A g = 0 := by
    intro g d hd hg
    by_contra hne
    exact h g (Finsupp.mem_support_iff.2 hne) d hd hg
  unfold BlockParams.Tb TbarM
  have h1 : ∑ c ∈ Fintype.piFinset (fun _ : Fin p.r => centredCube p.b), ∑ j ∈ Finset.range p.b,
      A (coarseZ p.b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2) = 0 := by
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun j hj => ?_
    refine hz _ (∑ k, c k + (j : ℤ) • unit e.2) ?_ (by simp [add_assoc])
    exact Set.mem_union_left _ (Set.mem_union_left _ ⟨(c, j, e.2), by
      rw [Finset.mem_coe, dispFin1, Finset.mem_product, Finset.mem_product]
      exact ⟨hc, Finset.mem_range.1 hj |> fun h => Finset.mem_range.2 h, Finset.mem_univ _⟩, rfl⟩)
  have h2 : ∑ f ∈ ballLinks (p.R₀ * p.b), p.ψ f • A (f.1 + coarseZ p.b e.tgt, f.2) = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have : A (f.1 + coarseZ p.b e.tgt, f.2) = 0 := by
      refine hz _ (f.1 + coarseZ p.b (unit e.2)) ?_ ?_
      · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, e.2), by simp [dispFin2, hf], rfl⟩)
      · simp only [Link.tgt, Lib.Misc.coarseZ_add]
        abel
    rw [this, smul_zero]
  have h3 : ∑ f ∈ ballLinks (p.R₀ * p.b), p.ψ f • A (f.1 + coarseZ p.b e.1, f.2) = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have : A (f.1 + coarseZ p.b e.1, f.2) = 0 := by
      refine hz _ f.1 ?_ (add_comm _ _)
      exact Set.mem_union_right _ ⟨f, by simp [hf], rfl⟩
    rw [this, smul_zero]
  simp only [add_assoc] at *
  rw [h1, h2, h3]
  simp

theorem Tb_support_finite {p : BlockParams} (hb : p.b ≠ 0) (A : Link ℤ →₀ ℝ) :
    {e : Link ℤ | p.Tb ⇑A e ≠ 0}.Finite := by
  have hW : {x : Pt ℤ | ∃ g ∈ A.support, ∃ d ∈ dispSet p, x = g.1 - d}.Finite := by
    have := Set.Finite.image2 (fun (g : Link ℤ) (d : Pt ℤ) => g.1 - d) (A.support.finite_toSet)
      (dispSet_finite p)
    refine this.subset fun x hx => ?_
    obtain ⟨g, hg, d, hd, rfl⟩ := hx
    exact ⟨g, hg, d, hd, rfl⟩
  have hinj : Set.InjOn (coarseZ p.b) (coarseZ p.b ⁻¹' {x : Pt ℤ | ∃ g ∈ A.support, ∃ d ∈ dispSet p, x = g.1 - d}) := by
    intro x _ y _ hxy
    funext i
    have := congrFun hxy i
    simp only [coarseZ] at this
    exact mul_left_cancel₀ (by exact_mod_cast hb) this
  have hP := hW.preimage hinj
  refine (hP.prod (Set.finite_univ (α := Dir))).subset fun e he => ?_
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hcon
  apply he
  refine Tb_eq_zero_of A e fun g hg d hd hgd => hcon ?_
  refine ⟨g, hg, d, hd, ?_⟩
  rw [hgd]
  abel

theorem memℓ2_Tb {p : BlockParams} (hb : p.b ≠ 0) (A : Link ℤ →₀ ℝ) : Memℓ2 (p.Tb ⇑A) := by
  refine summable_of_hasFiniteSupport ((Tb_support_finite hb A).subset fun e he => ?_)
  intro h
  apply he
  simp [h]

end YMFlow.M1.Covariance
