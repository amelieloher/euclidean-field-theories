module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
import Mathlib.Tactic.LinearCombination

/-!
# `HodgeResolventParts.Stmt`

The unit Hodge resolvent agrees with the outgoing resolvent on co-closed data
(L4737–L4749), has the same outgoing component for all data, and lifts the
incoming resolvent on exact data (L4741, L6272–L6276).


-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc Spectrum

namespace HilbertMiddle

variable {𝕜 E F H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem unit_solution_iff {G : Submodule 𝕜 (WithLp 2 (E × F))}
    {U : E} {p : WithLp 2 (E × F)} :
    SolvesGraphForm G 1 U p ↔ p ∈ G ∧ GraphAdjoint G p.snd (U - p.fst) := by
  have he (w : WithLp 2 (E × F)) :
      ⟪p.fst, w.fst⟫_𝕜 + ((1 : ℝ) : 𝕜) * ⟪p.snd, w.snd⟫_𝕜 = ⟪U, w.fst⟫_𝕜 ↔
        ⟪U - p.fst, w.fst⟫_𝕜 = ⟪p.snd, w.snd⟫_𝕜 := by
    rw [RCLike.ofReal_one, one_mul, inner_sub_left, sub_eq_iff_eq_add', eq_comm]
  exact and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => he w

/-- The graph projection solves the unit weak equation. -/
theorem minPair_solves (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (U : E) : SolvesGraphForm G 1 U (minPair G U) := by
  refine unit_solution_iff.mpr ⟨G.starProjection_apply_mem _, fun w hw => ?_⟩
  have h := Submodule.starProjection_inner_eq_zero (K := G) (WithLp.toLp 2 (U, 0)) w hw
  rw [WithLp.prod_inner_apply] at h
  change ⟪U - (minPair G U).fst, w.fst⟫_𝕜 + ⟪0 - (minPair G U).snd, w.snd⟫_𝕜 = 0 at h
  rwa [zero_sub, inner_neg_left, ← sub_eq_add_neg, sub_eq_zero] at h

private theorem minPair_eq_of_solves {G : Submodule 𝕜 (WithLp 2 (E × F))}
    [G.HasOrthogonalProjection] {U : E} {p : WithLp 2 (E × F)}
    (hp : SolvesGraphForm G 1 U p) : minPair G U = p := by
  obtain ⟨hmem, hadj⟩ := unit_solution_iff.mp hp
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => ?_
  rw [WithLp.prod_inner_apply]
  change ⟪U - p.fst, w.fst⟫_𝕜 + ⟪0 - p.snd, w.snd⟫_𝕜 = 0
  rw [zero_sub, inner_neg_left, hadj w hw, add_neg_cancel]

variable {G₀ : Submodule 𝕜 (WithLp 2 (E × F))} {G₁ : Submodule 𝕜 (WithLp 2 (F × H))}

/-- The joint and outgoing weak solutions agree in their outgoing component. -/
theorem outgoing_eq_of_unit_solutions [CompleteSpace F]
    (hclosed : IsClosed (G₁ : Set (WithLp 2 (F × H))))
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {U : F} {p : WithLp 2 (F × WithLp 2 (E × H))} {q : WithLp 2 (F × H)}
    (hp : SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) (jointGraph 𝕜 G₀ G₁) 1 U p)
    (hq : SolvesGraphForm G₁ 1 U q) : p.snd.snd = q.snd := by
  let K : Submodule 𝕜 F :=
    { carrier := {v | WithLp.toLp 2 (v, (0 : H)) ∈ G₁}
      zero_mem' := G₁.zero_mem
      add_mem' := fun {a b} ha hb => by
        have h := G₁.add_mem ha hb
        change WithLp.toLp 2 (a + b, (0 : H) + 0) ∈ G₁ at h
        exact (by simpa only [add_zero] using h : WithLp.toLp 2 (a + b, (0 : H)) ∈ G₁)
      smul_mem' := fun c a ha => by
        have h := G₁.smul_mem c ha
        change WithLp.toLp 2 (c • a, c • (0 : H)) ∈ G₁ at h
        exact (by simpa only [smul_zero] using h : WithLp.toLp 2 (c • a, (0 : H)) ∈ G₁) }
  have hK : IsClosed (K : Set F) := hclosed.preimage
    ((WithLp.prod_continuous_toLp 2 F H).comp (continuous_id.prodMk continuous_const))
  let : CompleteSpace K := hK.completeSpace_coe
  let d := p.fst - q.fst
  let k := K.starProjection d
  let x := d - k
  let y := p.snd.snd - q.snd
  have hk : k ∈ K := K.starProjection_apply_mem d
  have hx : x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal d
  have hp₁ : WithLp.toLp 2 (p.fst, p.snd.snd) ∈ G₁ := hp.1.2
  have hxy : WithLp.toLp 2 (x, y) ∈ G₁ := by
    have h := G₁.sub_mem (G₁.sub_mem hp₁ hq.1) (show WithLp.toLp 2 (k, (0 : H)) ∈ G₁ from hk)
    change WithLp.toLp 2 (x, y - 0) ∈ G₁ at h
    simpa only [sub_zero] using h
  let test : WithLp 2 (F × WithLp 2 (E × H)) := WithLp.toLp 2 (x, WithLp.toLp 2 (0, y))
  have htest : test ∈ jointGraph 𝕜 G₀ G₁ := by
    refine ⟨?_, hxy⟩
    intro w hw
    change ⟪(0 : E), w.fst⟫_𝕜 = ⟪x, w.snd⟫_𝕜
    have hwK : w.snd ∈ K := hcomplex _ _ hw
    rw [inner_zero_left, Submodule.inner_left_of_mem_orthogonal hwK hx]
  have he₁ := hp.2 test htest
  rw [RCLike.ofReal_one, one_mul, WithLp.prod_inner_apply] at he₁
  change ⟪p.fst, x⟫_𝕜 + (⟪p.snd.fst, (0 : E)⟫_𝕜 + ⟪p.snd.snd, y⟫_𝕜) = ⟪U, x⟫_𝕜 at he₁
  rw [inner_zero_right, zero_add] at he₁
  have he₂ := hq.2 (WithLp.toLp 2 (x, y)) hxy
  rw [RCLike.ofReal_one, one_mul] at he₂
  change ⟪q.fst, x⟫_𝕜 + ⟪q.snd, y⟫_𝕜 = ⟪U, x⟫_𝕜 at he₂
  have horth := Submodule.inner_right_of_mem_orthogonal hk hx
  have hzero : ⟪WithLp.toLp 2 (x, y), WithLp.toLp 2 (x, y)⟫_𝕜 = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪(p.fst - q.fst) - k, x⟫_𝕜 + ⟪p.snd.snd - q.snd, y⟫_𝕜 = 0
    simp only [inner_sub_left, horth, sub_zero]
    linear_combination he₁ - he₂
  have hy := congrArg (fun z : WithLp 2 (F × H) => z.snd) (inner_self_eq_zero.mp hzero)
  exact sub_eq_zero.mp hy

/-- An exact datum lifts a weak solution to the next joint graph. -/
theorem lift_unit_solution
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {u : E} {v : F} (huv : WithLp.toLp 2 (u, v) ∈ G₀)
    {q : WithLp 2 (E × F)} (hq : SolvesGraphForm G₀ 1 u q) :
    SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) (jointGraph 𝕜 G₀ G₁) 1 v
      (WithLp.toLp 2 (q.snd, WithLp.toLp 2 (u - q.fst, (0 : H)))) := by
  obtain ⟨hqmem, hqadj⟩ := unit_solution_iff.mp hq
  refine unit_solution_iff.mpr ⟨⟨hqadj, hcomplex _ _ hqmem⟩, ?_⟩
  intro w hw
  have hwAdj : GraphAdjoint G₀ w.fst w.snd.fst := hw.1
  have hdiff : WithLp.toLp 2 (u - q.fst, v - q.snd) ∈ G₀ := G₀.sub_mem huv hqmem
  have h := congrArg (starRingEnd 𝕜) (hwAdj _ hdiff)
  have hswap : ⟪u - q.fst, w.snd.fst⟫_𝕜 = ⟪v - q.snd, w.fst⟫_𝕜 := by
    simp only [inner_conj_symm] at h
    exact h
  rw [WithLp.prod_inner_apply]
  change ⟪v - q.snd, w.fst⟫_𝕜 = ⟪u - q.fst, w.snd.fst⟫_𝕜 + ⟪(0 : H), w.snd.snd⟫_𝕜
  rw [inner_zero_left, add_zero, hswap]

private theorem coClosed_unit_solution
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {U : F} {q : WithLp 2 (F × H)} (hU : GraphAdjoint G₀ U 0)
    (hq : SolvesGraphForm G₁ 1 U q) :
    SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) (jointGraph 𝕜 G₀ G₁) 1 U
      (WithLp.toLp 2 (q.fst, WithLp.toLp 2 ((0 : E), q.snd))) := by
  obtain ⟨hqmem, hqadj⟩ := unit_solution_iff.mp hq
  refine unit_solution_iff.mpr ⟨⟨?_, hqmem⟩, ?_⟩
  · intro w hw
    have h := hqadj _ (hcomplex _ _ hw)
    have hu := hU w hw
    change ⟪U - q.fst, w.snd⟫_𝕜 = ⟪q.snd, (0 : H)⟫_𝕜 at h
    change ⟪(0 : E), w.fst⟫_𝕜 = ⟪q.fst, w.snd⟫_𝕜
    rw [inner_sub_left, inner_zero_right] at h
    exact hu.trans (sub_eq_zero.mp h)
  · intro w hw
    rw [WithLp.prod_inner_apply]
    change ⟪U - q.fst, w.fst⟫_𝕜 = ⟪(0 : E), w.snd.fst⟫_𝕜 + ⟪q.snd, w.snd.snd⟫_𝕜
    rw [inner_zero_left, zero_add]
    exact hqadj _ hw.2

end HilbertMiddle

open HilbertMiddle in
/-- The co-closed, outgoing, and exact parts of the unit Hodge resolvent. -/
theorem HodgeResolventParts.proof : HodgeResolventParts.Stmt := by
  intro 𝕜 _ H₀ H₁ H₂ _ _ _ _ _ _ _ _ _ G₀ G₁ _ _ _ hcomplex _ _
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact minPair_eq_of_solves (E := H₁) (F := WithLp 2 (H₀ × H₂))
      (coClosed_unit_solution hcomplex hU (minPair_solves G₁ U))
  · intro U
    have hclosed : IsClosed (G₁ : Set (WithLp 2 (H₁ × H₂))) := by
      have heq : {w | G₁.starProjection w = w} = (G₁ : Set (WithLp 2 (H₁ × H₂))) :=
        Set.ext fun _ => G₁.starProjection_eq_self_iff
      rw [← heq]
      exact isClosed_eq G₁.starProjection.continuous continuous_id
    exact outgoing_eq_of_unit_solutions hclosed hcomplex
      (minPair_solves (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph 𝕜 G₀ G₁) U)
      (minPair_solves G₁ U)
  · intro u v huv
    have he := minPair_eq_of_solves (E := H₁) (F := WithLp 2 (H₀ × H₂))
      (lift_unit_solution hcomplex huv (minPair_solves G₀ u))
    rw [he]
    exact ⟨(minPair_solves G₀ u).1, rfl⟩

end SigmaModel.Bg
