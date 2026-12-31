module

public import YMFlow.M2.Proofs.HeatOps.Basic
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Series.Series02

/-!
# x.heatops: the trace estimate and the permutation average
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The absolute sum of the trace at a tuple. -/
def trAbs {Fi Co : Type} (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) (s : Fin d → MSlot Fi Co N) :
    ℝ≥0∞ :=
  ∑' t : Fi × Fi × LieIdx N, ‖Γ t.1 t.2.1 * F (traceArg t s)‖ₑ

/-- **The weighted trace estimate** in absolute form. -/
theorem anch_trAbs_le {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r r' : ℝ)
    (Γ : Fi → Fi → ℝ) {d : ℕ} (F : MKern Fi Co N (d + 2)) (G : ℝ≥0∞)
    (hw : ∀ (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N),
      ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (s k).1))) * ‖Γ t.1 t.2.1‖ₑ ≤
        G * ENNReal.ofReal (Real.exp (r' * posDiam pos (fun k => (traceArg t s k).1))))
    (x : Fi ⊕ Co) (i : Fin d) :
    Lib.Series.anch pos r (trAbs Γ F) x i ≤ G * kernANorm pos r' F := by
  have key : Lib.Series.anch pos r (trAbs Γ F) x i ≤ G * ∑' p : ({es : Fin d → Fi ⊕ Co // es i = x} ×
      (Fin d → LieIdx N)) × (Fi × Fi × LieIdx N),
      ENNReal.ofReal (Real.exp (r' * posDiam pos (fun k => (traceArg p.2 (fun k => (p.1.1.1 k, p.1.2 k)) k).1))) *
        ‖F (traceArg p.2 (fun k => (p.1.1.1 k, p.1.2 k)))‖ₑ := by
    rw [← ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun es => ?_
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    simp only [trAbs]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun t => ?_
    have h := hw t (fun k => (es.1 k, α k))
    rw [enorm_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left h _
  refine key.trans (mul_le_mul_right ?_ _)
  refine (Lib.Series.tsum_le_anch' pos r' (fun u => ‖F u‖ₑ) x i.succ.succ
    (fun p : ({es : Fin d → Fi ⊕ Co // es i = x} × (Fin d → LieIdx N)) × (Fi × Fi × LieIdx N) =>
      traceArg p.2 (fun k => (p.1.1.1 k, p.1.2 k))) ?_ ?_).trans (Lib.Series.anch_le_kernANorm pos r' F x _)
  · rintro ⟨⟨es, α⟩, t⟩ ⟨⟨es', α'⟩, t'⟩ h
    have h' := Lib.Misc.traceArg_injective (N := N) (Fi := Fi) (Co := Co) (a₁ := (t, fun k => (es.1 k, α k)))
      (a₂ := (t', fun k => (es'.1 k, α' k))) h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    have he : es = es' := Subtype.ext (funext fun k => congrArg Prod.fst (congrFun h2 k))
    have ha : α = α' := funext fun k => congrArg Prod.snd (congrFun h2 k)
    rw [he, ha]
  · rintro ⟨⟨es, α⟩, t⟩
    simp [traceArg, Fin.cons_succ, es.2]

theorem posDiam_le_traceArg {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) {d : ℕ}
    (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) :
    posDiam pos (fun k => (s k).1) ≤ posDiam pos (fun k => (traceArg t s k).1) :=
  posDiam_comp_le pos (fun k => (traceArg t s k).1) (Fin.succ ∘ Fin.succ)

theorem trace_clause (N : ℕ) : HeatOps.Trace N := by
  intro Fi Co R _ _ pos r g Γ d F hr hg
  have hw : ∀ (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N),
      ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (s k).1))) * ‖Γ t.1 t.2.1‖ₑ ≤
        ENNReal.ofReal g * ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (traceArg t s k).1))) := by
    intro t s
    rw [mul_comm]
    refine mul_le_mul' ?_ (Lib.Series.ofReal_exp_mono hr le_rfl (posDiam_le_traceArg pos t s))
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hg _ _)
  have hb : ∀ x i, Lib.Series.anch pos r (trAbs Γ F) x i ≤ ENNReal.ofReal g * kernANorm pos r F :=
    anch_trAbs_le pos r r Γ F _ hw
  refine ⟨?_, fun hd hF s => ?_⟩
  · rw [Lib.Series.kernANorm_eq]
    refine iSup₂_le fun x i => (Lib.Series.anch_mono pos r (fun s => ?_) x i).trans (hb x i)
    exact enorm_tsum_le_tsum_enorm
  · have h1 : ∑' t : Fi × Fi × LieIdx N, ‖Γ t.1 t.2.1 * F (traceArg t s)‖ₑ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ ((Lib.Series.le_anch pos hr (trAbs Γ F) s ⟨0, hd⟩).trans (hb _ _))
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
    exact (Lib.Series.summable_of_enorm h1).abs

/-! ## The permutation average -/

/-- The tuples with the link `x` at `i`, composed with a permutation. -/
def permSubEquiv {X : Type} {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : X) (i : Fin d) :
    {es : Fin d → X // es i = x} ≃ {es : Fin d → X // es (σ.symm i) = x} where
  toFun es := ⟨es.1 ∘ σ, by simp [es.2]⟩
  invFun es := ⟨es.1 ∘ σ.symm, by simpa using es.2⟩
  left_inv es := Subtype.ext (by funext k; simp)
  right_inv es := Subtype.ext (by funext k; simp)

theorem anch_comp_perm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (σ : Equiv.Perm (Fin d)) (x : X) (i : Fin d) :
    Lib.Series.anch pos r (fun u => Φ (u ∘ σ)) x i = Lib.Series.anch pos r Φ x (σ.symm i) := by
  unfold Lib.Series.anch
  rw [← (permSubEquiv σ x i).symm.tsum_eq]
  refine tsum_congr fun es => ?_
  simp only [permSubEquiv, Equiv.coe_fn_symm_mk]
  rw [posDiam_comp_perm pos es.1 σ.symm]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun α => ?_
  congr 1
  funext k
  simp [Equiv.arrowCongr]

theorem anch_smul_sum {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} {ι : Type}
    (S : Finset ι) (c : ℝ≥0∞) (Φ : ι → (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (i : Fin d) :
    Lib.Series.anch pos r (fun u => c * ∑ σ ∈ S, Φ σ u) x i = c * ∑ σ ∈ S, Lib.Series.anch pos r (Φ σ) x i := by
  unfold Lib.Series.anch
  dsimp only
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun es => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem symBound_clause (N : ℕ) : HeatOps.SymBound N := by
  intro Fi Co R _ _ pos r d F
  rw [Lib.Series.kernANorm_eq]
  refine iSup₂_le fun x i => ?_
  have h1 : ∀ u : Fin d → MSlot Fi Co N, ‖MKern.sym F u‖ₑ ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), ‖F (u ∘ σ)‖ₑ := by
    intro u
    simp only [MKern.sym]
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_right (enorm_sum_le _ _) _
  refine (Lib.Series.anch_mono pos r h1 x i).trans ?_
  rw [anch_smul_sum (ι := Equiv.Perm (Fin d)) pos r Finset.univ _ (fun σ u => ‖F (u ∘ ⇑σ)‖ₑ) x i]
  calc ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin d), Lib.Series.anch pos r (fun u => ‖F (u ∘ σ)‖ₑ) x i
      ≤ ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∑ _σ : Equiv.Perm (Fin d), kernANorm pos r F := by
        refine mul_le_mul_right (Finset.sum_le_sum fun σ _ => ?_) _
        rw [anch_comp_perm pos r (fun u => ‖F u‖ₑ) σ x i]
        exact Lib.Series.anch_le_kernANorm pos r F x _
    _ = kernANorm pos r F := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by exact_mod_cast d.factorial_ne_zero), ENNReal.ofReal_one, one_mul]
    _ = ⨆ x, ⨆ i, Lib.Series.anch pos r (fun s => ‖F s‖ₑ) x i := Lib.Series.kernANorm_eq pos r F

end YMFlow.M2.Proofs.HeatOps
