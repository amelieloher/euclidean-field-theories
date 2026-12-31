module

public import SigmaModel.Proofs.Step.FoldGather.Transport

/-! FoldGather: regrouping inside a ball commutes with projecting the keys
(L1048, L1804, L1885–L1893, L2108–L2114). -/

public section

namespace SigmaModel.FoldGather

open ObsLoads
open scoped Classical

variable {G : Type} [AddCommGroup G] {T : Periods G}
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {r M : ℕ} {u s δ : ℝ}
variable {F : TermFamily 𝕜 n Lattice}

private theorem plane_ball_eq (a : Lattice) :
    Periods.plane.ball M a = planeBall a M := by
  simp [Periods.ball, Periods.plane]

private theorem centre_mem_ball (a : Lattice) : a ∈ Periods.plane.ball M a := by
  rw [plane_ball_eq]
  simp [planeBall, Finset.mem_Icc, euclNorm]
  constructor
  · intro i
    change a i - (M : ℤ) ≤ a i
    omega
  · intro i
    change a i ≤ a i + (M : ℤ)
    omega

private theorem small_ball (a : Lattice) :
    IsSmallSet (4 * (M : ℝ) + 4) (Periods.plane.ball M a) := by
  refine ⟨a, ?_⟩
  intro x hx
  rw [plane_ball_eq, planeBall, Finset.mem_filter] at hx
  linarith [hx.2]

private theorem ball_image (Y : G) :
    (Periods.plane.ball M (T.lift Y)).image T.proj = T.ball M Y := by
  rw [plane_ball_eq, Periods.ball]

private theorem gather_inside (hF : F.IsRegular Periods.plane r M u s δ)
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {Y : G}
    (hB : IsSmallSet w (Periods.plane.ball M (T.lift Y)))
    {Q : Finset Lattice} {E : Finset (EdgeOf Lattice)} (V : Config G n)
    (hQ : Q.image T.proj ⊆ T.ball M Y) :
    F.gather Periods.plane M (T.lift Y) Q E (fun x => V (T.proj x)) =
      if Q = Periods.plane.ball M (T.lift Y) ∧
          E = Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y)) then
        ∑ P ∈ (Periods.plane.ball M (T.lift Y)).powerset,
          ∑ D ∈ (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))).powerset,
            F (T.lift Y) P D (fun x => V (T.proj x))
      else 0 := by
  classical
  unfold TermFamily.gather
  split
  · by_cases heq : Q = Periods.plane.ball M (T.lift Y) ∧
        E = Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))
    · simp [heq]
    · simp [heq]
  · rename_i hout
    have heq : ¬ (Q = Periods.plane.ball M (T.lift Y) ∧
          E = Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))) := by
      rintro ⟨rfl, rfl⟩
      exact hout ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    rw [ite_eq_right heq]
    by_contra hn
    have hne : F (T.lift Y) Q E ≠ 0 := by
      intro h
      exact hn (congrFun h _)
    rw [← ball_image] at hQ
    exact hout (lift_key_subset hF hw hT hB (centre_mem_ball _) hne hQ)

private theorem gather_sum (hF : F.IsRegular Periods.plane r M u s δ)
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {Y : G}
    (hB : IsSmallSet w (Periods.plane.ball M (T.lift Y))) (V : Config G n) :
    (∑ P ∈ (T.ball M Y).powerset, ∑ E ∈ (T.bondsIn (T.ball M Y)).powerset,
      T.foldTerms F Y P E V) =
      ∑ P ∈ (Periods.plane.ball M (T.lift Y)).powerset,
        ∑ E ∈ (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))).powerset,
          F (T.lift Y) P E (fun x => V (T.proj x)) := by
  classical
  let B := Periods.plane.ball M (T.lift Y)
  let D := Periods.plane.bondsIn B
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hDi : Set.InjOn T.projEdge (D : Set (EdgeOf Lattice)) := by
    intro e he f hf h
    exact edge_inj hi (mem_bonds.mp he).1 (mem_bonds.mp hf).1 h
  rw [← ball_image, ← image_bonds hw hT hB, Finset.powerset_image, Finset.powerset_image]
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hDi)]
  apply Finset.sum_congr rfl
  intro E hE
  exact fold_eq_small hF hw hT hB (centre_mem_ball _)
    (Finset.mem_powerset.mp hP) (Finset.mem_powerset.mp hE) V

private theorem fold_gather_inside (hF : F.IsRegular Periods.plane r M u s δ)
    {w : ℝ} (hw : 2 < w) (hT : T.Long w) {Y : G}
    (hB : IsSmallSet w (Periods.plane.ball M (T.lift Y)))
    {P : Finset G} {E : Finset (EdgeOf G)} (V : Config G n)
    (hP : P ⊆ T.ball M Y) :
    T.foldTerms (F.gather Periods.plane M) Y P E V =
      if P = T.ball M Y ∧ E = T.bondsIn (T.ball M Y) then
        ∑ Q ∈ (Periods.plane.ball M (T.lift Y)).powerset,
          ∑ D ∈ (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))).powerset,
            F (T.lift Y) Q D (fun x => V (T.proj x))
      else 0 := by
  classical
  let B := Periods.plane.ball M (T.lift Y)
  let D := Periods.plane.bondsIn B
  have hBi : B.image T.proj = T.ball M Y := ball_image Y
  have hDi : D.image T.projEdge = T.bondsIn (T.ball M Y) := by
    rw [image_bonds hw hT hB, hBi]
  by_cases h : P = T.ball M Y ∧ E = T.bondsIn (T.ball M Y)
  · rw [ite_eq_left h]
    let p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E} :=
      ⟨(B, D), hBi.trans h.1.symm, hDi.trans h.2.symm⟩
    unfold Periods.foldTerms
    rw [tsum_eq_single p]
    · simp [p, B, D, TermFamily.gather]
    · intro q hq
      have hqP : q.1.1.image T.proj ⊆ T.ball M Y := by rw [q.property.1]; exact hP
      rw [gather_inside hF hw hT hB V hqP]
      apply ite_eq_right
      intro hh
      exact hq (Subtype.ext (Prod.ext hh.1 hh.2))
  · rw [ite_eq_right h]
    unfold Periods.foldTerms
    rw [← tsum_zero (α := 𝕜) (β := {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E})]
    apply tsum_congr
    intro q
    have hqP : q.1.1.image T.proj ⊆ T.ball M Y := by rw [q.property.1]; exact hP
    rw [gather_inside hF hw hT hB V hqP]
    apply ite_eq_right
    intro hh
    exact h ⟨q.property.1.symm.trans (by rw [hh.1, hBi]),
      q.property.2.symm.trans (by rw [hh.2, hDi])⟩

end SigmaModel.FoldGather

namespace SigmaModel

open FoldGather
open scoped Classical

theorem FoldGather.proof : FoldGather.Stmt := by
  classical
  intro 𝕜 _ n _ G _ T r M u s δ F _ _ hF hT Y P E V _
  have hw : 2 < 4 * (M : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hB := small_ball (M := M) (T.lift Y)
  have hBi := ball_image (M := M) (T := T) Y
  have hDi := (image_bonds hw hT hB).trans (congrArg T.bondsIn hBi)
  by_cases hin : P ⊆ T.ball M Y ∧ E ⊆ T.bondsIn (T.ball M Y)
  · rw [TermFamily.gather, ite_eq_left hin, fold_gather_inside hF hw hT hB V hin.1]
    split
    · exact gather_sum hF hw hT hB V
    · rfl
  · rw [TermFamily.gather, ite_eq_right hin]
    unfold Periods.foldTerms
    apply tsum_congr
    intro q
    rw [TermFamily.gather, ite_eq_right]
    intro h
    apply hin
    constructor
    · rw [← q.property.1, ← hBi]
      exact Finset.image_subset_image h.1
    · rw [← q.property.2, ← hDi]
      exact Finset.image_subset_image h.2

end SigmaModel
