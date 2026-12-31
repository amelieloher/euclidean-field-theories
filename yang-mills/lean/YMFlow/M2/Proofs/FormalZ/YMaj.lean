module

public import YMFlow.M2.Proofs.FormalZ.Lim2
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series02

/-!
# x.formalz, helper: a pointwise majorant of the vertices, uniform in the level

From `kernANorm_r(Y_d) ≤ C`: `|Y_d(s)| ≤ C e^{-r diam s}` for `d ≥ 1`; this majorant satisfies `YBound` at the rate
`r/2`. `posDiam_le`, `posDiam_comp_le`, `posDiam_comp_perm` are copied from the M2 proof of x.heatops
(`HeatOps/Basic.lean`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem posDiam_le' {X : Type} (pos : X → Pt ℤ) {d : ℕ} (es : Fin d → X) {D : ℕ}
    (h : ∀ a b, pdist (pos (es a)) (pos (es b)) ≤ D) : posDiam pos es ≤ D :=
  Finset.sup_le fun st _ => h st.1 st.2

theorem posDiam_comp_le' {X : Type} (pos : X → Pt ℤ) {d d' : ℕ} (es : Fin d → X) (f : Fin d' → Fin d) :
    posDiam pos (es ∘ f) ≤ posDiam pos es :=
  posDiam_le' pos _ fun a b => Lib.Majorant.pdist_le_posDiam pos es (f a) (f b)

theorem posDiam_comp_perm' {X : Type} (pos : X → Pt ℤ) {d : ℕ} (es : Fin d → X) (σ : Equiv.Perm (Fin d)) :
    posDiam pos (es ∘ σ) = posDiam pos es := by
  refine le_antisymm (posDiam_comp_le' pos es σ) ?_
  have h := posDiam_comp_le' pos (es ∘ σ) σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h

/-- The majorant `C e^{-r diam s}` in the degrees `1, …, k`, `⊤` in degree `0`. -/
def Yr (b : ℕ) (C r : ℝ) (k : ℕ) : Lib.Majorant.EF (FineZ b) (Link ℤ) N := fun d s =>
  if d = 0 then ⊤ else if d ≤ k then
    ENNReal.ofReal (C * Real.exp (-(r * posDiam (posZ b) (fun i => (s i).1)))) else 0

theorem Yr_deg (b : ℕ) (C r : ℝ) (k : ℕ) : (Yr (N := N) b C r k).DegLE k := by
  intro d hd
  funext s
  simp [Yr, show d ≠ 0 by omega, show ¬ d ≤ k by omega]

theorem coef_le_kernANorm {X : Type} (pos : X → Pt ℤ) (r : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (F : (Fin d → X × LieIdx N) → ℝ) (s : Fin d → X × LieIdx N) :
    ENNReal.ofReal (Real.exp (r * posDiam pos (fun i => (s i).1))) * ‖F s‖ₑ ≤ kernANorm pos r F := by
  set i : Fin d := ⟨0, hd⟩
  refine le_trans ?_ (le_iSup₂ (f := fun (x : X) (i : Fin d) => ∑' es : {es : Fin d → X // es i = x},
    ENNReal.ofReal (Real.exp (r * posDiam pos es.1)) *
      ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) (s i).1 i)
  refine le_trans ?_ (ENNReal.le_tsum (⟨fun k => (s k).1, rfl⟩ : {es : Fin d → X // es i = (s i).1}))
  refine mul_le_mul' le_rfl ?_
  exact Finset.single_le_sum (f := fun α : Fin d → LieIdx N => (‖F (fun k => ((s k).1, α k))‖₊ : ℝ≥0∞))
    (fun _ _ => zero_le) (Finset.mem_univ fun k => (s k).2)

theorem coef_le_of_kernANorm {X : Type} (pos : X → Pt ℤ) (r : ℝ) {C : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (F : (Fin d → X × LieIdx N) → ℝ) (hK : kernANorm pos r F ≤ ENNReal.ofReal C) (s : Fin d → X × LieIdx N) :
    ‖F s‖ₑ ≤ ENNReal.ofReal (C * Real.exp (-(r * posDiam pos (fun i => (s i).1)))) := by
  set D := (posDiam pos (fun i => (s i).1) : ℝ)
  calc ‖F s‖ₑ = ENNReal.ofReal (Real.exp (-(r * D))) * (ENNReal.ofReal (Real.exp (r * D)) * ‖F s‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(r * D))) * ENNReal.ofReal C :=
        mul_le_mul' le_rfl ((coef_le_kernANorm pos r hd F s).trans hK)
    _ = ENNReal.ofReal (C * Real.exp (-(r * D))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

theorem le_Yr (b : ℕ) {C r : ℝ} {k : ℕ} (F : MFam (FineZ b) (Link ℤ) N) (hF : ∀ d, k < d → F d = 0)
    (hK : ∀ d, kernANorm (posZ b) r (F d) ≤ ENNReal.ofReal C) (d : ℕ) (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    ‖F d s‖ₑ ≤ Yr b C r k d s := by
  unfold Yr
  by_cases h0 : d = 0
  · simp [h0]
  by_cases hk : d ≤ k
  · rw [if_neg h0, if_pos hk]
    exact coef_le_of_kernANorm (posZ b) r (by omega) (F d) (hK d) s
  · simp [hF d (by omega)]

theorem esym_eq_of_symm {X : Type} {d : ℕ} (Φ : Lib.Majorant.EK X N d) (h : ∀ (σ : Equiv.Perm (Fin d)) s, Φ (s ∘ σ) = Φ s) :
    Lib.Majorant.esym Φ = Φ := by
  funext s
  simp only [Lib.Majorant.esym, h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

theorem Yr_symm (b : ℕ) (C r : ℝ) (k d : ℕ) (σ : Equiv.Perm (Fin d)) (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    Yr b C r k d (s ∘ σ) = Yr b C r k d s := by
  have h := posDiam_comp_perm' (posZ b) (fun i => (s i).1) σ
  simp only [Yr]
  split_ifs
  · rfl
  · exact congrArg _ (congrArg _ (by rw [← h]; rfl))
  · rfl

/-- The sum over the slots of the decay `e^{-δ|p - pos u|}`. -/
theorem slot_sum_le {b : ℕ} (hb : b ≠ 0) {δ : ℝ} (hδ : 0 < δ) (p : Pt ℤ) :
    ∑' u : MSlot (FineZ b) (Link ℤ) N, ENNReal.ofReal (Real.exp (-(δ * pdist p (posZ b u.1)))) ≤
      (Fintype.card (LieIdx N) : ℝ≥0∞) * (8 * ENNReal.ofReal (Lib.Misc.Sp δ)) := by
  have hinj : Injective fun f : Link ℤ => ((coarseZ b f.1, f.2) : Link ℤ) := by
    intro f f' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Lib.Misc.coarseZ_injective hb h.1) h.2
  have h1 : ∑' x : FineZ b, ENNReal.ofReal (Real.exp (-(δ * pdist p x.1.1))) ≤ 4 * ENNReal.ofReal (Lib.Misc.Sp δ) := by
    rw [← Lib.Series.tsum_ofReal_exp_link hδ p]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun e : Link ℤ => ENNReal.ofReal (Real.exp (-(δ * pdist p e.1))))
  have h2 : ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(δ * pdist p (coarseZ b f.1)))) ≤
      4 * ENNReal.ofReal (Lib.Misc.Sp δ) := by
    rw [← Lib.Series.tsum_ofReal_exp_link hδ p]
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun e : Link ℤ => ENNReal.ofReal (Real.exp (-(δ * pdist p e.1))))
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  calc _ ≤ 4 * ENNReal.ofReal (Lib.Misc.Sp δ) + 4 * ENNReal.ofReal (Lib.Misc.Sp δ) := add_le_add h1 h2
    _ = 8 * ENNReal.ofReal (Lib.Misc.Sp δ) := by ring

end YMFlow.M2.Proofs.FormalZ
