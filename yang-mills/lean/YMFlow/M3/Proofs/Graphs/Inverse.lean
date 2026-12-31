module

public import YMFlow.M3.Proofs.Graphs.KerAlg
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 3e: the inverses of `𝔨_U𝒟_U(0)` for the orthogonal and the tree gauge

`(𝒟*𝒟)⁻¹ = (h/8)(1-T)⁻¹h⁻¹` on the internal functions with the walk `T` of `Cel.walkO`, and for the tree gauge
`φ = 2^d (1-T)⁻¹ (2^{-d} Ad(U_e)⁻¹B_e at the end points)` with the walk of `Cel.walkT`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]

section General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CommRing R] [NormedSpace ℝ V] in
theorem ptX_sum {ι : Type} (s : Finset ι) (y : Pt R) (v : ι → V) :
    (ptX y (∑ i ∈ s, v i) : XF R V) = ∑ i ∈ s, ptX y (v i) :=
  map_sum (lp.singleAddMonoidHom (E := fun _ : Pt R => V) ∞ y) v s

variable [Nontrivial V] [CompleteSpace V]

theorem RA_right (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (φ : XF R V) :
    RA W ρ U 0 (φ - TA W ρ U 0 φ) = φ := by
  have h := congrArg (fun T : XF R V →L[ℝ] XF R V => T φ) (RA_eq_right W ρ U 0)
  have h' : RA W ρ U 0 φ = φ + RA W ρ U 0 (TA W ρ U 0 φ) := h
  rw [map_sub, h', add_sub_cancel_right]

end General

variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

/-! ## The orthogonal gauge -/

theorem Cel.stepO_coarse (U : Field R (SU N)) (φ : Pt R → CV N) {x : Pt R} (hx : coarse x) :
    stepF c.walkO (repC N) U φ x = 0 := by
  have h : ∀ y, c.wt x y = 0 := fun y => if_neg fun h => h.1 hx
  refine Finset.sum_eq_zero fun μ _ => ?_
  show c.wt x (x + unit μ) • _ + c.wt x (x - unit μ) • _ = _
  rw [h, h, zero_smul, zero_smul, add_zero]

variable [Nontrivial (CV N)]

theorem Cel.invO_left (U : Field R (SU N)) (φ φ' : Pt R × LieIdx N) (hφ' : ¬ coarse φ'.1) :
    HasSum (fun τ : Pt R × LieIdx N => if ¬ coarse τ.1 then c.invO U φ τ * DDk U τ φ' else 0)
      (if φ = φ' then 1 else 0) := by
  obtain ⟨x, α⟩ := φ
  obtain ⟨y, β⟩ := φ'
  set s : XF R (CV N) := ptX y ((c.h y)⁻¹ • bs β) with hs
  set G : XF R (CV N) →L[ℝ] ℝ := (c.h x / 8) • (evX (coC α) x).comp (RA c.walkO (repC N) U 0) with hG
  set w : XF R (CV N) := (8 : ℝ) • (s - TA c.walkO (repC N) U 0 s) with hw
  have hwz : ∀ z, w z = (8 : ℝ) • (s z - stepF c.walkO (repC N) U s z) := fun z => by
    rw [← TA_zero_apply]; rfl
  have hcut : c.cut s = (1 / 8 : ℝ) • (Pi.single y (bs β) : Pt R → CV N) := by
    funext z
    rw [Pi.smul_apply, Cel.cut, hs, ptX_apply]
    by_cases hz : z = y
    · subst hz
      rw [if_neg hφ', if_pos rfl, Pi.single_eq_same, smul_smul]
      congr 1
      have := c.h_pos z
      field_simp
    · rw [if_neg hz, Pi.single_eq_of_ne hz, smul_zero, smul_zero, ite_self]
  have hDD : DDf U ((1 / 8 : ℝ) • (Pi.single y (bs β) : Pt R → CV N)) =
      (1 / 8 : ℝ) • DDf U (Pi.single y (bs β) : Pt R → CV N) := by
    funext z
    simp only [DDf, Pi.smul_apply, map_smul, smul_sub, Finset.smul_sum, smul_add]
    rw [smul_comm]
  have hwk : ∀ z, w z = if coarse z then 0 else (c.h z)⁻¹ • DDf U (Pi.single y (bs β) : Pt R → CV N) z := by
    intro z
    rw [hwz]
    split_ifs with hz
    · rw [Cel.stepO_coarse c U _ hz, hs, ptX_apply, if_neg fun h : z = y => hφ' (h ▸ hz), sub_zero, smul_zero]
    · have h1 := c.stepO_conj U s hz
      rw [hcut, hDD, Pi.smul_apply] at h1
      have h2 : DDf U (Pi.single y (bs β) : Pt R → CV N) z =
          (8 : ℝ) • (c.h z • (s z - stepF c.walkO (repC N) U s z)) := by
        rw [← h1, smul_smul]; norm_num
      rw [h2, smul_comm (8 : ℝ), smul_smul, inv_mul_cancel₀ (c.h_pos z).ne', one_smul]
  have h := hasSum_functional G w
    (insert y (Finset.univ.image (fun μ => y - unit μ) ∪ Finset.univ.image fun μ => y + unit μ)) fun z hz => by
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
      push Not at hz
      rw [hwk, DDf, Pi.single_eq_of_ne hz.1, Finset.sum_eq_zero]
      · simp
      · intro μ _
        rw [Pi.single_eq_of_ne fun h => hz.2.1 μ (Finset.mem_univ _) (eq_sub_of_add_eq h).symm,
          Pi.single_eq_of_ne fun h => hz.2.2 μ (Finset.mem_univ _) (sub_eq_iff_eq_add.1 h).symm, map_zero, map_zero,
          add_zero]
  have e1 : G w = if ((x, α) : Pt R × LieIdx N) = (y, β) then 1 else 0 := by
    have e2 : G w = c.h x / 8 * coC α (RA c.walkO (repC N) U 0 w x) := rfl
    rw [e2, hw, map_smul, RA_right, lp.coeFn_smul, Pi.smul_apply, map_smul, hs, ptX_apply]
    by_cases hxy : x = y
    · subst hxy
      have := c.h_pos x
      rw [if_pos rfl, map_smul, show coC α (bs β : CV N) = (bs β : CV N) α from rfl, bs_apply, smul_eq_mul, smul_eq_mul]
      by_cases hab : α = β
      · simp [hab]; field_simp
      · simp [hab]
    · rw [if_neg hxy, if_neg fun h => hxy (Prod.ext_iff.1 h).1]; simp
  rw [e1] at h
  refine h.congr_fun fun τ => ?_
  rw [hwk]
  by_cases hc : coarse τ.1
  · rw [if_neg (not_not.2 hc), if_pos hc]; exact (mul_zero _).symm
  · rw [if_pos hc, if_neg hc, show DDk U τ (y, β) = DDf U (Pi.single y (bs β)) τ.1 τ.2 from DDk_col U _ _ _ _]
    have e3 : c.invO U (x, α) τ = (c.h τ.1)⁻¹ * G (ptX τ.1 (bs τ.2)) := by
      show c.h x / 8 * coC α (RA c.walkO (repC N) U 0 (ptX τ.1 ((c.h τ.1)⁻¹ • bs τ.2)) x) =
        (c.h τ.1)⁻¹ * (c.h x / 8 * coC α (RA c.walkO (repC N) U 0 (ptX τ.1 (bs τ.2)) x))
      rw [ptX_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      ring
    rw [e3, PiLp.smul_apply, smul_eq_mul]
    ring

end YMFlow.M3.Proofs.Graphs
