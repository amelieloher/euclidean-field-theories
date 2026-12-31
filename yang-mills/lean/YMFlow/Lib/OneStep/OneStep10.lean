module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor32
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.OneStep.OneStep10

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.WHess6`
- `YMFlow.M1.Proofs.Normal.WKernel`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M1.Proofs.Normal.Avg`
- `YMFlow.M1.Proofs.Normal.CoverSym`
- `YMFlow.M1.Proofs.Normal.Assemble`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem hessian_canon {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (hW : W.a = canonicalWilsonTerm)
    (e e' : Link ℤ) (X' Y' : Lie N) :
    W.hessian e e' X' Y' = curlKern e e' * inner ℝ X' Y' := by
  rw [YMFlow.Lib.Taylor.hessian_eq_coverForm, coverForm_eq, YMFlow.Lib.LatticeSym.tsum_cml_apply (summable_sm W 2 one_le_two _), hW,
    curlKern_eq_tsum, ← tsum_mul_right]
  have h1 : ∀ t : Pt ℤ × Finset (Link ℤ), sm (canonicalWilsonTerm (N := N)) 2 ![e, e'] t ![X', Y'] =
      ∑ ij : PI, if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = t.2 then
        Qf e e' (inner ℝ X' Y') (t.1, ij) else 0 := fun t => sm_canon e e' X' Y' t
  rw [tsum_congr h1, Summable.tsum_finsetSum fun ij _ => summable_ite_Qf e e' _ ij]
  have := tsum_Qf e e' (inner ℝ X' Y')
  simp only [Qf] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun ij _ => tsum_ite_Qf e e' _ ij

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem kernel_canon {c : ℝ} {Cj : ℕ → ℝ} (hN : 2 ≤ N) (W : LocalTerms N c Cj)
    (hW : W.a = canonicalWilsonTerm) : W.kernel = curlKern := by
  unfold LocalTerms.kernel
  have : W.hessian = fun e e' X Y => curlKern e e' * inner ℝ X Y := by
    funext e e' X Y; exact hessian_canon W hW e e' X Y
  rw [this]
  exact YMFlow.Lib.Resolvent.scalarPart_inner hN curlKern

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The cover form of degree two is the Hessian of the local terms. -/
theorem coverForm_eq_hessian (W : LocalTerms N c Cj) (e e' : Link ℤ)
    (hs : CoverFormSummable W.a 2 ![e, e']) (X Y : Lie N) :
    coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y := by
  classical
  rw [coverForm_apply one_le_two hs]
  unfold LocalTerms.hessian
  let g : Pt ℤ × Finset (Link ℤ) → ℝ := fun t =>
    if h : (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2 then W.hessTerm e e' X Y ⟨t, h⟩ else 0
  have hpt : ∀ t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e'] ![X, Y] = g t := by
    intro t
    rw [YMFlow.Lib.Torus.derivForm_shift (W.a t.2) t.2 (W.dep t.2) (W.smooth t.2) t.1, YMFlow.Lib.Taylor.derivForm_apply]
    simp only [g]
    by_cases h : (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2
    · have h' : ∀ i : Fin 2, (((![e, e'] : Fin 2 → Link ℤ) i).1 - t.1,
          ((![e, e'] : Fin 2 → Link ℤ) i).2) ∈ t.2 := by
        intro i; fin_cases i
        · exact h.1
        · exact h.2
      rw [dif_pos h', dif_pos h]
      unfold LocalTerms.hessTerm
      congr 1
      funext i; fin_cases i <;> rfl
    · have h' : ¬ ∀ i : Fin 2, (((![e, e'] : Fin 2 → Link ℤ) i).1 - t.1,
          ((![e, e'] : Fin 2 → Link ℤ) i).2) ∈ t.2 := fun hh => h ⟨hh 0, hh 1⟩
      rw [dif_neg h', dif_neg h]
  rw [tsum_congr hpt]
  have hinj : Function.Injective (Subtype.val : LocalTerms.HessIdx e e' → Pt ℤ × Finset (Link ℤ)) :=
    Subtype.val_injective
  rw [← hinj.tsum_eq (f := g)]
  · refine tsum_congr fun t => ?_
    simp only [g, dif_pos t.2]
  · intro t ht
    by_cases h : (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2
    · exact ⟨⟨t, h⟩, rfl⟩
    · exact absurd (by simp only [g, dif_neg h]) ht

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem pull_translate_inv (σ : PointSym) (x : Pt ℤ) (U : Field ℤ (SU N)) :
    (σ.toSym : Sym ℤ).pull (translate x U) =
      translate (YMFlow.Lib.LatticeSym.ap (inversePointSym σ) x) ((σ.toSym : Sym ℤ).pull U) := by
  have := YMFlow.Lib.Torus.translate_pull σ (YMFlow.Lib.LatticeSym.ap (inversePointSym σ) x) U
  rwa [YMFlow.Lib.LatticeSym.ap_inv_ap] at this

theorem term_isCk (W : LocalTerms N c Cj) (σ : PointSym) (x : Pt ℤ) (Y : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun U => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate x U))) (shiftLinks x Y) := by
  set z := YMFlow.Lib.LatticeSym.ap (inversePointSym σ) x
  have h1 : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun V => W.a (Xs σ Y) (translate z V))
      (shiftLinks z (Xs σ Y)) := isCk_translate z (W.dep _) (W.smooth _)
  have h2 := isCk_pull σ (dependsOn_translate z (W.dep (Xs σ Y))) h1
  have hset : σ.imageSet (shiftLinks z (Xs σ Y)) = shiftLinks x Y := by
    rw [imageSet_shift, imageSet_Xs]
    simp only [z, YMFlow.Lib.LatticeSym.ap_inv_ap]
  rw [hset] at h2
  convert h2 using 1
  funext U
  simp only [pull_translate_inv]
  rfl

theorem term_contDiff (W : LocalTerms N c Cj) (σ : PointSym) (x : Pt ℤ) (Y : Finset (Link ℤ))
    (l : ℕ) :
    ContDiffAt ℝ l (chart (fun U => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate x U)) -
      W.a (Xs σ Y) 1) (shiftLinks x Y) 1) 0 := by
  have h := contDiffAt_nat_of_isCk (term_isCk W σ x Y) 1 l
  have hc : chart (fun U => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate x U)) -
      W.a (Xs σ Y) 1) (shiftLinks x Y) 1 =
      chart (fun U => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate x U))) (shiftLinks x Y) 1 -
        fun _ => W.a (Xs σ Y) 1 := by
    funext a
    rfl
  rw [hc]
  exact h.sub contDiffAt_const

theorem derivForm_term (W : LocalTerms N c Cj) (σ : PointSym) (t : Pt ℤ × Finset (Link ℤ))
    (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    derivForm (fun U => W.a (Xs σ t.2) ((σ.toSym : Sym ℤ).pull (translate t.1 U)) -
        W.a (Xs σ t.2) 1) (shiftLinks t.1 t.2) l es =
      (∏ i, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))) •
        sm W.a l (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) (Phi σ t) := by
  rw [derivForm_sub_const _ _ _ l hl es (by
    have h := contDiffAt_nat_of_isCk (term_isCk W σ t.1 t.2) 1 l
    exact h)]
  ext Z
  set fs : Fin l → Link ℤ := fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)
  set z := YMFlow.Lib.LatticeSym.ap (inversePointSym σ) t.1
  have hes : (fun i => YMFlow.Lib.LatticeSym.linkMap σ (fs i)) = es := by
    funext i
    simp only [fs]
    exact YMFlow.Lib.LatticeSym.lk_lk_inv σ (es i)
  have hset : σ.imageSet (shiftLinks z (Xs σ t.2)) = shiftLinks t.1 t.2 := by
    rw [imageSet_shift, imageSet_Xs]
    simp only [z, YMFlow.Lib.LatticeSym.ap_inv_ap]
  have key := derivForm_pull σ (dependsOn_translate z (W.dep (Xs σ t.2))) l fs Z
  rw [hset, hes] at key
  have hf : (fun U => W.a (Xs σ t.2) ((σ.toSym : Sym ℤ).pull (translate t.1 U))) =
      fun V => (fun U => W.a (Xs σ t.2) (translate z U)) ((σ.toSym : Sym ℤ).pull V) := by
    funext U
    simp only [pull_translate_inv]
    rfl
  rw [hf, key]
  rfl

theorem sm_normalize (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) :
    sm (normalizeFamily W.a) l es t =
      (Fintype.card PointSym : ℝ)⁻¹ • ∑ σ : PointSym,
        (∏ i, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))) •
          sm W.a l (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) (Phi σ t) := by
  unfold sm
  have hfun : (fun U => normalizeFamily W.a t.2 (translate t.1 U)) =
      fun U => (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ ∈ (Finset.univ : Finset PointSym),
        (fun σ U => W.a (Xs σ t.2) ((σ.toSym : Sym ℤ).pull (translate t.1 U)) -
          W.a (Xs σ t.2) 1) σ U := by
    funext U
    rfl
  rw [hfun, derivForm_comb _ _ _ _ l es (fun σ _ => term_contDiff W σ t.1 t.2 l)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact derivForm_term W σ t l hl es

theorem coverForm_normalize (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    coverForm (normalizeFamily W.a) l hl es =
      (Fintype.card PointSym : ℝ)⁻¹ • ∑ σ : PointSym,
        (∏ i, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))) •
          coverForm W.a l hl (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) := by
  simp only [coverForm_eq]
  have hs : ∀ σ : PointSym, Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      (∏ i, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))) •
        sm W.a l (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) (Phi σ t) := fun σ =>
    ((summable_sm W l hl (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))).comp_injective
      (Phi σ).injective).const_smul _
  rw [tsum_congr (fun t => sm_normalize W l hl es t), tsum_const_smul'',
    Summable.tsum_finsetSum (fun σ _ => hs σ)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [tsum_const_smul'']
  congr 1
  exact (Phi σ).tsum_eq (fun t => sm W.a l (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) t)

theorem coverForm_normalize_avg (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    coverForm (normalizeFamily W.a) l hl = avgForm (coverForm W.a l hl) := by
  funext es
  rw [coverForm_normalize, avgForm_apply]
  have h : ∀ σ : PointSym, (∏ i, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i))) •
      coverForm W.a l hl (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (es i)) =
      Form.pull (inversePointSym σ) (coverForm W.a l hl) es := fun σ => by
    rw [pull_form_eq]
    simp only [YMFlow.Lib.LatticeSym.sg_lk_inv]
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  rw [Fintype.sum_equiv invEquiv (fun σ => Form.pull (inversePointSym σ) (coverForm W.a l hl) es)
    (fun σ => Form.pull σ (coverForm W.a l hl) es) (fun σ => rfl)]

theorem coverForm_normalize_symInv (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm (normalizeFamily W.a) l hl).SymInv := by
  rw [coverForm_normalize_avg]
  exact avgForm_symInv _

/-- The properties (a) and (b) of the normalized family of any family of local terms. -/
theorem normal_props (W : LocalTerms N c Cj) :
    (∀ Y, normalizeFamily W.a Y 1 = 0) ∧
      ∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (normalizeFamily W.a) j es) ∧
        (coverForm (normalizeFamily W.a) j hj).TransInv ∧
        (coverForm (normalizeFamily W.a) j hj).SymInv :=
  ⟨normalize_flat W, fun j hj => ⟨coverFormSummable (normLT W) j hj,
    coverForm_transInv _ (normLT W).dep j hj, coverForm_normalize_symInv W j hj⟩⟩

end YMFlow.Lib.OneStep
