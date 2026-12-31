module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Pred.ReferenceForm.Laplacian
import SigmaModel.Proofs.Pred.ReferenceForm.Reference
import SigmaModel.Proofs.Stiff.JetStep.Kernel

/-!
# DelRefinementEstimates: homogeneous quadratic estimates
The reference kernel retains both exponential decay and Laplace control, P2:L4446–4458.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact SigmaModel.Pred
open scoped Matrix

private theorem reference_shrink {F : FormClass} {h h' C b : ℝ} {κ κ₀ : Lattice → ℝ}
    (hle : h' ≤ h) (H : ReferenceBound F h C b κ κ₀) :
    ReferenceBound F h' C b κ κ₀ := by
  have transfer {f : Lattice → ℝ}
      (hf : Summable (fun x => |f x| * Real.exp (h * stepNorm x))) :
      Summable (fun x => |f x| * Real.exp (h' * stepNorm x)) :=
    hf.of_nonneg_of_le (fun _ => by positivity) (fun _ => by gcongr)
  exact ⟨H.1, transfer H.2.1, transfer H.2.2.1, H.2.2.2.1, H.2.2.2.2.1,
    (ReferenceJetStep.driftStripNorm_mono hle _).trans H.2.2.2.2.2⟩

/-- Simultaneous row bounds and squared Laplace control on all homogeneous references. -/
theorem reference_estimates (F : FormClass) {h C : ℝ} (hh : 0 < h) (hC : 0 < C) :
    ∃ rate A c H₀ : ℝ, 0 < rate ∧ 0 < A ∧ 0 < c ∧ 1 ≤ H₀ ∧
    ∀ {κ κ₀ : Lattice → ℝ} {b : ℝ}, H₀ ≤ b → ReferenceBound F h C b κ κ₀ →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      let K := planeFold R (convKer κ)
      K.transpose = K ∧ (∀ x, ∑ y, K x y = 0) ∧
      (∀ x y, |K x y| ≤ A*Real.exp (-rate*siteDist x y)) ∧
      (∀ f, c * dirichlet f ≤ quadratic K f) ∧
      ∀ u : Site R R → ℝ,
        c^2 * ∑ x, ((planeFold R (convKer laplaceForm) *ᵥ u) x)^2 ≤
          ∑ x, ((K *ᵥ u) x)^2 := by
  let h' := min h (F.rate/8)
  have h'pos : 0 < h' := lt_min hh (by positivity [F.rate_pos])
  have h'lt : h' < F.rate/4 := (min_le_right _ _).trans_lt (by linarith [F.rate_pos])
  obtain ⟨c, B, hc, hB, H⟩ := CutReferenceForm.proof F h' h'pos h'lt
  obtain ⟨H₀, hH₀, hform⟩ := H C hC
  obtain ⟨A, hA, hfold⟩ := CutReferenceFold.proof (h'/2) (by positivity)
  refine ⟨h'/2, A*B, c, H₀, by positivity, by positivity, hc, hH₀, ?_⟩
  intro κ κ₀ b hb href R _ hR
  have hk := (hform b κ κ₀ hb (reference_shrink (min_le_left _ _) href)).1
  obtain ⟨hs, hr, he, hquad⟩ := hfold c B hc hB κ hk R hR
  exact ⟨hs, hr, he, fun f => (hquad f).1,
    CutReferenceLaplacian.proof c B (h'/2) hc hB (by positivity) κ hk R hR⟩

private theorem strip_add_exp_bound {R L : ℕ} {α A E t rate B : ℝ}
    (hL : 1 ≤ (L : ℝ)) (hα : 0 < α) (hA : 0 ≤ A) (hE : 0 ≤ E) (hrt : rate ≤ t)
    (K Kbar : Matrix (Site R R) (Site R R) ℝ) (hStrip : StripBound L α A E t K Kbar)
    (hB : ∀ x y, |Kbar x y| ≤ B*Real.exp (-rate*siteDist x y)) (x y : Site R R) :
    |K x y| ≤ (B+A*(1+E))*Real.exp (-rate*siteDist x y) := by
  have hW : stripWeight L α E x ≤ 1+E := by
    unfold stripWeight
    have h₁ : Real.exp (-α*cutDistance x/L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity))
    have h₂ : Real.exp (-α*cutDistance x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    linarith [mul_le_of_le_one_right hE h₂]
  have hdec : Real.exp (-t*siteDist x y) ≤ Real.exp (-rate*siteDist x y) :=
    Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist x y)])
  have hdiff := (hStrip x y).trans (mul_le_mul
    (mul_le_mul (div_le_self hA hL) hW (by unfold stripWeight; positivity) hA)
    hdec (by positivity) (by positivity : 0 ≤ A*(1+E)))
  have htri : |K x y| ≤ |K x y-Kbar x y|+|Kbar x y| := by
    convert abs_add_le (K x y-Kbar x y) (Kbar x y) using 2
    ring
  exact htri.trans ((add_le_add hdiff (hB x y)).trans_eq (by ring))

/-- On every level, the strip correction and the homogeneous row have a common
exponential bound. -/
theorem chain_reference_estimates {L : ℕ} (r : Del.Rules 3 L) (hr : r.Valid) :
    ∃ rate A c H₀ : ℝ, 0 < rate ∧ rate ≤ r.ac ∧ 0 < A ∧ 0 < c ∧ 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ) {hs : (r.schedule H β R).Valid}, H₀ ≤ H →
    ∀ D : Stiff.Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      let Kbar := planeFold ((r.schedule H β R).sideAt false i) (convKer (D.κ i))
      (∀ x y, |D.K false i x y| ≤ A*Real.exp (-rate*siteDist x y)) ∧
      (∀ x y, |Kbar x y| ≤ A*Real.exp (-rate*siteDist x y)) ∧
      (∀ x, ∑ y, Kbar x y = 0) ∧ Kbar.transpose = Kbar ∧
      (∀ f, c * dirichlet f ≤ quadratic Kbar f) ∧
      ∀ f, c^2 * ∑ x, ((planeFold ((r.schedule H β R).sideAt false i)
        (convKer laplaceForm) *ᵥ f) x)^2 ≤ ∑ x, ((Kbar *ᵥ f) x)^2 := by
  obtain ⟨hL₀, hh, hCL, hA, hE, hα, hK, hac⟩ :
      10 ≤ L ∧ 0 < r.h ∧ 0 < r.CL ∧ 0 < r.A ∧ 0 < r.E ∧
      0 < r.α ∧ 0 < r.cK ∧ 0 < r.ac := by unfold Del.Rules.Valid at hr; tauto
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨t, B, c, H₀, ht, hB, hc, hH₀, hest⟩ := reference_estimates r.F hh hCL
  let rate := min t (min r.ac r.cK)
  let A := B+r.A*(1+r.E)
  have hr₀ : 0 < rate := lt_min ht (lt_min hac hK)
  have hrt : rate ≤ t := min_le_left _ _
  have hrk : rate ≤ r.cK := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rate, A, c, H₀, hr₀, (min_le_right _ _).trans (min_le_left _ _),
    by positivity, hc, hH₀, ?_⟩
  intro H β R hs hH D hD i
  let s := r.schedule H β R
  let := s.levelNeZero hs false i
  let N := s.sideAt false i
  let Kbar := planeFold N (convKer (D.κ i))
  have hN : 3 ≤ N := hs.2.2.2.2.2.2.2.2.1 false i (by have := i.isLt; omega)
  have hstrength : H ≤ D.b (i.val : ℤ) :=
    hD.2.2.2.1.2.2.1 i (by have := i.isLt; omega)
  obtain ⟨_, _, hRef, _, hStrip, _⟩ := hD.2.1 i
  obtain ⟨hSym, hMass, hEntry, hQuad, hLap⟩ := hest (hH.trans hstrength) hRef N hN
  have hB' (x y : Site N N) : |Kbar x y| ≤ B*Real.exp (-rate*siteDist x y) := by
    refine (hEntry x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    have hdist := Nat.cast_nonneg (α := ℝ) (siteDist x y)
    nlinarith
  refine ⟨?_, fun x y => (hB' x y).trans ?_, hMass, hSym, hQuad, hLap⟩
  · exact strip_add_exp_bound hL hα hA.le hE.le hrk _ _ hStrip hB'
  · have hBA : B ≤ A := by dsimp [A]; exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right hBA (by positivity)

end SigmaModel.DelRefinementEstimates

