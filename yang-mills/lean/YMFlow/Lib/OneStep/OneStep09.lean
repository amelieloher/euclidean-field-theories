module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep06

/-!
# YMFlow.Lib.OneStep.OneStep09

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.Cover`
- `YMFlow.M1.Proofs.Normal.Avg`
- `YMFlow.M1.Proofs.Normal.WHess5`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_norm_sm (W : LocalTerms N c Cj) (l : ℕ) (hl : 0 < l) (es : Fin l → Link ℤ) :
    Summable fun t => ‖sm W.a l es t‖ := by
  set i0 : Fin l := ⟨0, hl⟩
  let S := {t : Pt ℤ × Finset (Link ℤ) // (((es i0).1 - t.1), (es i0).2) ∈ t.2}
  let F : Pt ℤ × Finset (Link ℤ) → ℝ := fun t => ‖sm W.a l es t‖
  have hF : ∀ t, t ∉ Set.range (Subtype.val : S → _) → F t = 0 := by
    intro t ht
    have : ¬ ∀ i, es i ∈ shiftLinks t.1 t.2 := by
      intro h
      apply ht
      refine ⟨⟨t, ?_⟩, rfl⟩
      have := (YMFlow.Lib.Misc.mem_shiftLinks t.1 t.2 (((es i0).1 - t.1), (es i0).2)).1 (by
        have h0 := h i0
        convert h0 using 1
        simp [YMFlow.Lib.Misc.tl])
      exact this
    simp only [F, sm_eq_zero this]
    exact norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
  rw [← Function.Injective.summable_iff (g := (Subtype.val : S → _)) Subtype.val_injective hF]
  let ι : S → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(((es i0).1 - t.1.1), (es i0).2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => (cNorm (W.a σ.1) σ.1 l).toReal
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 1 * (cNorm (W.a X) X l).toReal := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const]
    simp only [h]
    exact YMFlow.Lib.Graphs.summable_card_pow_mul W 1 l
  exact Summable.of_nonneg_of_le (f := G ∘ ι) (g := F ∘ Subtype.val)
    (fun t => norm_nonneg (sm W.a l es t.1)) (fun t => norm_sm_le W l es t.1)
    (Summable.comp_injective (f := G) (i := ι) hG hι)

theorem coverFormSummable (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    CoverFormSummable W.a l es :=
  summable_norm_sm W l hl es

theorem sm_shift (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hdep : ∀ X, DependsOn (a X) (X : Set (Link ℤ))) (l : ℕ) (es : Fin l → Link ℤ) (v : Pt ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) :
    sm a l (fun i => YMFlow.Lib.Misc.tl v (es i)) (t.1 + v, t.2) = sm a l es t := by
  ext Z
  unfold sm
  have h1 : (fun U => a t.2 (translate (t.1 + v) U)) =
      fun V => (fun U => a t.2 (translate t.1 U)) (translate v V) := by
    funext V
    simp only [YMFlow.Lib.Misc.translate_translate]
  simp only [h1, shiftLinks_add]
  exact derivForm_translate v (dependsOn_translate t.1 (hdep t.2)) l es Z

theorem coverForm_transInv (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hdep : ∀ X, DependsOn (a X) (X : Set (Link ℤ))) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm a l hl).TransInv := by
  intro v es
  show coverForm a l hl (fun i => YMFlow.Lib.Misc.tl v (es i)) = coverForm a l hl es
  simp only [coverForm_eq]
  let e : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)
  rw [← e.tsum_eq (fun t => sm a l (fun i => YMFlow.Lib.Misc.tl v (es i)) t)]
  refine tsum_congr fun t => ?_
  exact sm_shift a hdep l es v t

theorem isCk_translate {k : WithTop ℕ∞} (v : Pt ℤ) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : DependsOn G (X : Set (Link ℤ))) (hk : IsCk k G X) :
    IsCk k (fun V => G (translate v V)) (shiftLinks v X) := by
  intro U
  rw [chart_translate v hG U]
  have h := hk (translate v U)
  have h0 : (shiftL v X (N := N)) (0 : shiftLinks v X → Lie N) = 0 := map_zero _
  refine ContDiffAt.comp (0 : shiftLinks v X → Lie N) (g := chart G X (translate v U)) ?_ ?_
  · rw [h0]; exact h
  · exact (shiftL v X (N := N)).toContinuousLinearEquiv.contDiff.contDiffAt

theorem summable_sm (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    Summable fun t => sm W.a l es t := by
  have h := summable_norm_sm W l hl es
  exact Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (f := fun t => sm W.a l es t) h

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The coefficient of the cover form of the canonical family at the term `t`. -/
theorem sm_canon (e e' : Link ℤ) (X' Y' : Lie N) (t : Pt ℤ × Finset (Link ℤ)) :
    sm canonicalWilsonTerm 2 ![e, e'] t ![X', Y'] =
      ∑ ij : PI, if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then
        curl (unitField e) (t.1, ij) * curl (unitField e') (t.1, ij) * inner ℝ X' Y' else 0 := by
  have hes : (![e, e'] : Fin 2 → Link ℤ) =
      fun i => YMFlow.Lib.Misc.tl t.1 ((fun i => (((![e, e'] : Fin 2 → Link ℤ) i).1 - t.1,
        ((![e, e'] : Fin 2 → Link ℤ) i).2)) i) := by
    funext i; simp [YMFlow.Lib.Misc.tl]
  rw [hes, sm_eq _ (fun X => dep_canon X), derivForm_canon]
  refine Finset.sum_congr rfl fun ij _ => ?_
  split_ifs
  · have key : ∀ l : Link ℤ, curl (unitField (l.1 - t.1, l.2)) (((0 : Pt ℤ), ij) : Plaq ℤ) =
        curl (unitField l) (t.1, ij) := fun l => by
      have := curl_unitField_translate t.1 (l.1 - t.1, l.2) (((0 : Pt ℤ), ij) : Plaq ℤ)
      simpa using this.symm
    simp only [key, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rfl

end YMFlow.Lib.OneStep
