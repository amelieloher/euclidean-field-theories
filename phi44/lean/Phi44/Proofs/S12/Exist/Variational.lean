module

public import Phi44.Proofs.S12.Exist.Sobolev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Positivity

/-! The form equation on a closed subspace of the weighted Sobolev graph. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.S12Exist

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def valueMap (μ : Measure (X → ℝ)) : GraphAmbient μ →L[ℂ] ScalarL2 μ where
  toLinearMap :=
    { toFun := fun u => u none
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := PiLp.continuous_apply 2 _ none

omit [Fintype X] [DecidableEq X] in
private theorem graphVector_recovers {μ : Measure (X → ℝ)} {c : ℂ} (hc : c ≠ 0)
    (u : GraphAmbient μ) :
    graphVector c (Lp.memLp (c⁻¹ • u none)) (fun i => Lp.memLp (u (some i))) = u := by
  ext i : 1
  cases i with
  | none => rw [graphVector_none, Lp.toLp_coeFn, smul_smul, mul_inv_cancel₀ hc, one_smul]
  | some i => rw [graphVector_some, Lp.toLp_coeFn]

private theorem inner_datum {μ : Measure (X → ℝ)} {c : ℝ} (hc : (c : ℂ) ≠ 0)
    {f z : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) (hG : ∀ i, MemLp (fun x => G x i) 2 μ) :
    ⟪graphVector (c : ℂ) hf hG, PiLp.single 2 none ((c : ℂ)⁻¹ • hz.toLp z)⟫_ℂ =
      l2Inner μ f z := by
  rw [PiLp.inner_apply, Fintype.sum_option, l2Inner_toLp hf hz]
  have hzero (i : X) : (PiLp.single 2 none ((c : ℂ)⁻¹ • hz.toLp z) : GraphAmbient μ)
      (some i) = 0 := PiLp.single_eq_of_ne 2 (Option.some_ne_none i) _
  simp only [graphVector_none, PiLp.single_eq_same, hzero, inner_zero_right,
    Finset.sum_const_zero, add_zero, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- For a closed subspace of (L²), the massive form equation on its Sobolev
domain has a solution. Every solution has the same value and gradient coordinates. -/
theorem solveForm {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    (S : Submodule ℂ (ScalarL2 (gibbsLaw H))) (hS : IsClosed (S : Set (ScalarL2 (gibbsLaw H))))
    {s : ℝ} (hs : 0 < s) {z : (X → ℝ) → ℂ} (hz : MemLp z 2 (gibbsLaw H)) :
    ∃ (f : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ)
      (hf : IsWeakGrad (gibbsLaw H) f G),
      hf.1.toLp f ∈ S ∧
      (∀ h K (hh : IsWeakGrad (gibbsLaw H) h K), hh.1.toLp h ∈ S →
        l2InnerField (gibbsLaw H) K G + (s : ℂ) * l2Inner (gibbsLaw H) h f =
          l2Inner (gibbsLaw H) h z) ∧
      ∀ f' G' (hf' : IsWeakGrad (gibbsLaw H) f' G'), hf'.1.toLp f' ∈ S →
        (∀ h K (hh : IsWeakGrad (gibbsLaw H) h K), hh.1.toLp h ∈ S →
          l2InnerField (gibbsLaw H) K G' + (s : ℂ) * l2Inner (gibbsLaw H) h f' =
            l2Inner (gibbsLaw H) h z) →
        f =ᵐ[gibbsLaw H] f' ∧ ∀ i, (fun x => G x i) =ᵐ[gibbsLaw H] fun x => G' x i := by
  let μ := gibbsLaw H
  let c : ℝ := Real.sqrt s
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have hc₂ : c ^ 2 = s := Real.sq_sqrt hs.le
  let D := sobolevGraph hH (c : ℂ) ⊓ S.comap (valueMap μ).toLinearMap
  have hD : IsClosed (D : Set (GraphAmbient μ)) :=
    (sobolevGraph_isClosed hH (c : ℂ)).inter (hS.preimage (valueMap μ).continuous)
  let : CompleteSpace D := hD.completeSpace_coe
  let d : GraphAmbient μ := PiLp.single 2 none ((c : ℂ)⁻¹ • hz.toLp z)
  let u := D.starProjection d
  have hu : u ∈ D := D.starProjection_apply_mem d
  let f : (X → ℝ) → ℂ := ⇑((c : ℂ)⁻¹ • u none)
  let G (x : X → ℝ) (i : X) : ℂ := u (some i) x
  have hf : IsWeakGrad μ f G :=
    (mem_sobolevGraph_iff hH hd (c : ℂ) u).mp hu.1
  have hfu : graphVector (c : ℂ) hf.1 hf.2.1 = u := graphVector_recovers hc u
  have hmem {v : GraphAmbient μ} (hv : v ∈ D) : (c : ℂ)⁻¹ • v none ∈ S :=
    S.smul_mem _ hv.2
  have hgmem {a : (X → ℝ) → ℂ} {B : (X → ℝ) → X → ℂ}
      (ha : IsWeakGrad μ a B) (haS : ha.1.toLp a ∈ S) :
      graphVector (c : ℂ) ha.1 ha.2.1 ∈ D :=
    ⟨graphVector_mem hH hd hc ha, by
      change graphVector (c : ℂ) ha.1 ha.2.1 none ∈ S
      rw [graphVector_none]
      exact S.smul_mem _ haS⟩
  have hpair {a : (X → ℝ) → ℂ} {B : (X → ℝ) → X → ℂ}
      (ha : IsWeakGrad μ a B) :
      ⟪graphVector (c : ℂ) ha.1 ha.2.1, d⟫_ℂ = l2Inner μ a z :=
    inner_datum hc ha.1 hz ha.2.1
  refine ⟨f, G, hf, ?_, ?_, ?_⟩
  · change (Lp.memLp ((c : ℂ)⁻¹ • u none)).toLp f ∈ S
    rw [Lp.toLp_coeFn]
    exact hmem hu
  · intro h K hh hhS
    have he := D.starProjection_inner_eq_zero d _ (hgmem hh hhS)
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at he
    change ⟪graphVector (c : ℂ) hh.1 hh.2.1, d⟫_ℂ =
      ⟪graphVector (c : ℂ) hh.1 hh.2.1, u⟫_ℂ at he
    rw [← hfu, graphVector_inner, hc₂, hpair hh] at he
    exact he.symm
  · intro f' G' hf' hf'S he
    let u' := graphVector (c : ℂ) hf'.1 hf'.2.1
    have huu' : u = u' := by
      apply D.eq_starProjection_of_mem_of_inner_eq_zero (hgmem hf' hf'S)
      intro v hv
      let h : (X → ℝ) → ℂ := ⇑((c : ℂ)⁻¹ • v none)
      let K (x : X → ℝ) (i : X) : ℂ := v (some i) x
      have hh : IsWeakGrad μ h K :=
        (mem_sobolevGraph_iff hH hd (c : ℂ) v).mp hv.1
      have hhS : hh.1.toLp h ∈ S := by
        change (Lp.memLp ((c : ℂ)⁻¹ • v none)).toLp h ∈ S
        rw [Lp.toLp_coeFn]
        exact hmem hv
      have hv' : graphVector (c : ℂ) hh.1 hh.2.1 = v := graphVector_recovers hc v
      rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, ← hv', hpair hh,
        graphVector_inner, hc₂]
      exact (he h K hh hhS).symm
    have eqL (i : Option X) := congrArg (fun v : GraphAmbient μ => v i) (hfu.trans huu')
    refine ⟨?_, fun i => ?_⟩
    · have h₀ := eqL none
      simp only [u', graphVector_none, smul_right_inj hc] at h₀
      exact hf.1.coeFn_toLp.symm.trans (h₀ ▸ hf'.1.coeFn_toLp)
    · have hi := eqL (some i)
      simp only [u', graphVector_some] at hi
      exact (hf.2.1 i).coeFn_toLp.symm.trans (hi ▸ (hf'.2.1 i).coeFn_toLp)

end Phi44.Proofs.S12Exist
