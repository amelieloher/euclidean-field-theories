module

public import YMFlow.M3.Proofs.Joint.GapH
public import YMFlow.Lib.Taylor.Taylor20

/-!
# x.joint, helper: clause (6), the axial gauge of a Lie-valued field

`ψ_A = Σ_α λ(⟨u_α, A⟩) u_α` with the axial gauge function `λ` of the Lib (`lamA`): `∇ψ_A = A` on the tree `𝒯`,
`ψ_A = 0` on `bℤ⁴`, and `ψ_A` has finite support when `A` has.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ}

/-- The axial gauge of a Lie-valued field. -/
def psiA (b : ℕ) (A : Link ℤ → Lie N) (x : Pt ℤ) : Lie N :=
  ∑ α, lamA b (fun e => inner ℝ (lieBasis N α) (A e)) x • lieBasis N α

theorem psiA_coarse (b : ℕ) (A : Link ℤ → Lie N) (x : Pt ℤ) (hx : InCoarseZ b x) : psiA b A x = 0 := by
  have h0 : YMFlow.Lib.Misc.modP b x = 0 := funext fun i => by
    simp [YMFlow.Lib.Misc.modP, Int.emod_eq_zero_of_dvd (hx i)]
  refine Finset.sum_eq_zero fun α _ => ?_
  simp [lamA, h0, pathSum]

theorem grad_psiA_tree {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ → Lie N) (e : Link ℤ) (he : inTree b e) :
    psiA b A e.tgt - psiA b A e.1 = A e := by
  unfold psiA
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [YMFlow.Lib.SUChart.lie_eq_sum (A e)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← sub_smul]
  congr 1
  exact grad_lamA_tree hb _ he

theorem psiA_support {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    ∃ Z : Finset (Pt ℤ), ∀ x ∉ Z, psiA b A x = 0 := by
  classical
  have hf : ∀ α : LieIdx N, ∀ e, inner ℝ (lieBasis N α) (A e) ≠ 0 → e ∈ s := fun α e he => by
    by_contra h
    exact he (by rw [hA e h, inner_zero_right])
  let Aα : LieIdx N → Link ℤ →₀ ℝ := fun α => Finsupp.onFinset s (fun e => inner ℝ (lieBasis N α) (A e)) (hf α)
  refine ⟨Finset.univ.biUnion fun α => nearPts b (Aα α).support, fun x hx => ?_⟩
  refine Finset.sum_eq_zero fun α _ => ?_
  have : lamA b (⇑(Aα α)) x = 0 := by
    by_contra h
    exact hx (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, lamA_support hb _ x h⟩)
  rw [show lamA b (fun e => inner ℝ (lieBasis N α) (A e)) x = lamA b (⇑(Aα α)) x from rfl, this, zero_smul]

/-- A function of finite support is bounded. -/
theorem bdd_of_support {ι : Type*} (f : ι → Lie N) (Z : Finset ι) (hZ : ∀ x ∉ Z, f x = 0) :
    ∀ x, ‖f x‖ ≤ ∑ z ∈ Z, ‖f z‖ := fun x => by
  by_cases hx : x ∈ Z
  · exact Finset.single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _) hx
  · rw [hZ x hx, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `A - ∇ψ_A` has finite support. -/
theorem gauge_support {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    ∃ s' : Finset (Link ℤ), ∀ e ∉ s', A e - (psiA b A e.tgt - psiA b A e.1) = 0 := by
  classical
  obtain ⟨Z, hZ⟩ := psiA_support hb A s hA
  refine ⟨s ∪ Z ×ˢ Finset.univ ∪ (Z ×ˢ Finset.univ).image (fun q : Pt ℤ × Dir => (q.1 - unit q.2, q.2)),
    fun e he => ?_⟩
  simp only [Finset.mem_union, not_or] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  have h2' : e.1 ∉ Z := fun h => h2 (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
  have h3' : e.tgt ∉ Z := fun h => h3 (Finset.mem_image.2 ⟨(e.tgt, e.2), Finset.mem_product.2
    ⟨h, Finset.mem_univ _⟩, by simp [Link.tgt]⟩)
  rw [hA e h1, hZ _ h2', hZ _ h3', sub_zero, sub_zero]

end YMFlow.M3.Proofs.Joint
