module

public import YMFlow.M1.Proofs.Cubes.Indep
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart06

/-!
# Cubes: the lower bound of `𝒵` by the cube integrals

For `V⁰ ∈ 𝒢₀` and `0 < ρ ≤ τ/8`, let `𝒞 = 𝒢₀ ∩ {V : |V_f V⁰_f⁻¹| ≤ ρ for the face links f}` and
`ref = (V⁰)^Π`. On the set of fields `U` with `U^{Θ_k} ∈ 𝒞` for every cube and `|U_e ref_e⁻¹| ≤ ρ` on
the external links, every plaquette has `|U(p)| ≤ τ`, so `H(U) - H(1) = S(U) - S(1)`; with (e.additive),
`𝒵 ≥ e^{-err} (∫_𝒞 e^{-S_{Y₀}})^{|𝒴|} Haar{|v| ≤ ρ}^{#external}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The class `𝒞`. -/
def faceCls (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (V0 : Field (Torus (F.side m)) (SU N))
    (ρ : ℝ) : Set (Field (Torus (F.side m)) (SU N)) :=
  F.G0 m hm R ∩ {V | ∀ f ∈ faceSet R, absSU (V f * (V0 f)⁻¹) ≤ ρ}

/-- `1_𝒞 e^{-S_{Y₀}}`. -/
def gfun (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (V0 : Field (Torus (F.side m)) (SU N))
    (ρ : ℝ) (V : Field (Torus (F.side m)) (SU N)) : ℝ≥0∞ :=
  (faceCls F m hm R V0 ρ).indicator (fun V => ENNReal.ofReal (Real.exp (-F.SY0 m hm R V))) V

theorem mem_faceSet_internal {L : ℕ+} {R : ℕ} {f : Link (Torus L)} (hf : f ∈ faceSet R) :
    InternalY0 R f := by
  classical
  unfold faceSet at hf
  exact (Finset.mem_filter.mp hf).2.1

theorem gfun_restrict (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ)
    (V0 : Field (Torus (F.side m)) (SU N)) (ρ : ℝ) (V : Field (Torus (F.side m)) (SU N)) :
    gfun F m hm R V0 ρ (restrictY0 R V) = gfun F m hm R V0 ρ V := by
  have hS : F.SY0 m hm R (restrictY0 R V) = F.SY0 m hm R V := by
    unfold Flow.SY0; rw [Lib.Resolvent.restrictY0_idem]
  have hmem : restrictY0 R V ∈ faceCls F m hm R V0 ρ ↔ V ∈ faceCls F m hm R V0 ρ := by
    unfold faceCls Flow.G0
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    have h1 : ∀ p : Plaq (Torus (F.side m)), (∀ k, InternalY0 R (p.links k)) →
        hol (restrictY0 R V) p = hol V p := fun p hp =>
      Lib.Misc.hol_congr _ _ _ fun l => Lib.Resolvent.restrictY0_of V (hp l)
    have h2 : ∀ f ∈ faceSet R, restrictY0 R V f = V f := fun f hf =>
      Lib.Resolvent.restrictY0_of V (mem_faceSet_internal hf)
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun p hp => (h1 p hp) ▸ ha p hp, fun f hf => (h2 f hf) ▸ hb f hf⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun p hp => (h1 p hp).symm ▸ ha p hp, fun f hf => (h2 f hf).symm ▸ hb f hf⟩
  unfold gfun
  by_cases h : V ∈ faceCls F m hm R V0 ρ
  · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h, hS]
  · rw [Set.indicator_of_notMem (fun h' => h (hmem.1 h')), Set.indicator_of_notMem h]

theorem isClosed_faceCls (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ)
    (V0 : Field (Torus (F.side m)) (SU N)) (ρ : ℝ) : IsClosed (faceCls F m hm R V0 ρ) := by
  refine (Lib.Misc.isClosed_G0 F m hm R).inter ?_
  have e : {V : Field (Torus (F.side m)) (SU N) | ∀ f ∈ faceSet R, absSU (V f * (V0 f)⁻¹) ≤ ρ} =
      ⋂ f ∈ faceSet R, {V | absSU (V f * (V0 f)⁻¹) ≤ ρ} := by
    ext V; simp
  rw [e]
  exact isClosed_biInter fun f _ => isClosed_le
    (Lib.Misc.continuous_absSU.comp ((continuous_apply f).mul continuous_const)) continuous_const

theorem measurable_gfun {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ)
    (V0 : Field (Torus (F.side m)) (SU N)) (ρ : ℝ) : Measurable (gfun F m hm R V0 ρ) := by
  unfold gfun
  refine Measurable.indicator ?_ (isClosed_faceCls F m hm R V0 ρ).measurableSet
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (Lib.Misc.continuous_SY0 hS R).neg).measurable

/-- `H(U) - H(1) = S(U) - S(1)` when every plaquette has `|U(p)| ≤ τ`. -/
theorem energy_eq_S (hN : 0 < N) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (hU : ∀ p, absSU (hol U p) ≤ F.tau m hm) :
    F.energyAt m hm U - F.energyAt m hm 1 = F.S m hm U - F.S m hm 1 := by
  obtain ⟨c0, hc0⟩ := (F.adm m hm).HS_const
  have hτ := (Lib.Gaussian.tau_lower (F.adm m hm)).1
  have h1 := hc0 U hU
  have h2 := hc0 1 fun p => by
    have : hol (1 : Field (Torus (F.side m)) (SU N)) p = 1 := by simp [hol]
    rw [this, Lib.SUChart.absSU_one' hN]; exact hτ.le
  simp only [Flow.S, Flow.Wt, Flow.Em]
  linarith

theorem dist_pull (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) {L : ℕ+} (Θ : Sym (Torus L))
    (U U' : Field (Torus L) (SU N)) (f : Link (Torus L)) :
    absSU (Θ.pull U f * (Θ.pull U' f)⁻¹) = absSU (U (Lib.Resolvent.symLink Θ f) * (U' (Lib.Resolvent.symLink Θ f))⁻¹) := by
  rw [Lib.Resolvent.pull_symLink, Lib.Resolvent.pull_symLink]
  split_ifs
  · rfl
  · exact dist_inv hconj hinv _ _

/-- On the good set every plaquette has `|U(p)| ≤ τ`. -/
theorem plaq_small (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ}
    (hR : 2 ≤ R) (hRL : R ^ 2 ≤ ((F.side m : ℕ+) : ℕ)) (V0 : Field (Torus (F.side m)) (SU N))
    (hV0 : V0 ∈ F.G0 m hm R) {ρ : ℝ} (hρ : 4 * ρ ≤ F.tau m hm / 2)
    (U : Field (Torus (F.side m)) (SU N))
    (hk : ∀ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, (cubeSym R k).pull U ∈ faceCls F m hm R V0 ρ)
    (he : ∀ e, (¬ ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, InternalK R k e) →
      absSU (U e * (pullP (foldPt R) V0 e)⁻¹) ≤ ρ) (p : Plaq (Torus (F.side m))) :
    absSU (hol U p) ≤ F.tau m hm := by
  have hτ : 0 < F.tau m hm := (Lib.Gaussian.tau_lower (F.adm m hm)).1
  have hR0 : 0 < R := by omega
  have h2R := two_mul_le_side (L := F.side m) hR hRL
  have hRL' : R ≤ ((F.side m : ℕ+) : ℕ) := by omega
  have hL3 : 3 ≤ ((F.side m : ℕ+) : ℕ) := by omega
  have hL2 : 2 ≤ ((F.side m : ℕ+) : ℕ) := by omega
  have hfold : ∀ V ∈ F.G0 m hm R, absSU (hol (pullP (foldPt R) V) p) ≤ F.tau m hm / 8 := by
    intro V hV
    rcases hol_pullP_fold hN hR0 hRL' hL3 V p with h0 | ⟨p', hp', heq⟩
    · rw [h0]; positivity
    · rw [heq]; exact hV p' hp'
  by_cases hin : ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, ∀ l, InternalK R k (p.links l)
  · obtain ⟨k, hkl⟩ := hin
    have e : hol U p = hol (pullP (foldPt R) ((cubeSym R k).pull U)) p :=
      Lib.Misc.hol_congr _ _ _ fun l => (pullP_fold_pull hR0 hRL' hL3 k U _ (hkl l)).symm
    rw [e]
    have := hfold _ (hk k).1
    linarith
  · have hl : ∀ l, absSU (U (p.links l) * (pullP (foldPt R) V0 (p.links l))⁻¹) ≤ ρ := by
      intro l
      by_cases hint : ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, InternalK R k (p.links l)
      · obtain ⟨k, hkl⟩ := hint
        have hnot : ¬ ∀ l', InternalK R k (p.links l') := fun h => hin ⟨k, h⟩
        obtain ⟨f, hf, hfl⟩ := face_link hR0 hL2 p k l hkl hnot
        have h1 := (hk k).2 f hf
        rw [← pull_pullP_fold hR0 hL3 k V0 f (mem_faceSet_internal hf), dist_pull hconj hinv,
          hfl] at h1
        exact h1
      · exact he _ hint
    have h1 := hol_perturb hprod hconj hinv U (pullP (foldPt R) V0) p hl
    have h2 := hfold V0 hV0
    linarith

end YMFlow.M1.Cubes
