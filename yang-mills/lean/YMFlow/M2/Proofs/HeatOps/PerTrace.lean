module

public import YMFlow.M2.Proofs.HeatOps.PerBase
public import YMFlow.M2.Proofs.HeatOps.Trace
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Torus.Torus04

/-!
# x.heatops: periodisation of the trace, `tr_{P_LΓ} P_L F = P_L tr_Γ F + P_L E_L F`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem traceArg_lift {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : Fin d → Pt ℤ) (x y : FreeT b Lf) (α : LieIdx N)
    (a a' : Pt ℤ) :
    traceArg (fz hL x a, fz hL y a', α) (liftT hL s V) =
      liftT hL (traceArg (x, y, α) s) (Fin.cons a (Fin.cons a' V)) := by
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k <;> simp [traceArg, liftT, slZ]

theorem trace_lift_bound {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (hd : 1 ≤ d) (K : FineZ b → FineZ b → ℝ) (B : ℝ≥0∞) (hK : ∀ x y, ‖K x y‖ₑ ≤ B)
    (F : MKern (FineZ b) (Link ℤ) N (d + 2)) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    ∑' q : AnchV d × (FineZ b × FineZ b × LieIdx N),
      ‖K q.2.1 q.2.2.1 * F (traceArg q.2 (liftT hL s q.1.1))‖ₑ ≤ B * kernANorm (posZ b) r F := by
  let j0 : Fin d := ⟨0, hd⟩
  calc _ ≤ ∑' q : AnchV d × (FineZ b × FineZ b × LieIdx N), B * ‖F (traceArg q.2 (liftT hL s q.1.1))‖ₑ :=
        ENNReal.tsum_le_tsum fun q => by rw [enorm_mul]; exact mul_le_mul_left (hK _ _) _
    _ = B * ∑' q : AnchV d × (FineZ b × FineZ b × LieIdx N), ‖F (traceArg q.2 (liftT hL s q.1.1))‖ₑ :=
        ENNReal.tsum_mul_left
    _ ≤ B * kernANorm (posZ b) r F := by
        refine mul_le_mul_right (le_trans ?_ (Lib.Series.anch_le_kernANorm (posZ b) r F (slZ hL (s j0) 0).1
          j0.succ.succ)) _
        refine Lib.Series.tsum_le_anch (posZ b) hr (fun u => ‖F u‖ₑ) _ _
          (fun q : AnchV d × (FineZ b × FineZ b × LieIdx N) => traceArg q.2 (liftT hL s q.1.1)) ?_ ?_
        · intro q q' h
          have h1 := Lib.Misc.traceArg_injective (N := N) (Fi := FineZ b) (Co := Link ℤ)
            (a₁ := (q.2, liftT hL s q.1.1)) (a₂ := (q'.2, liftT hL s q'.1.1)) h
          simp only [Prod.mk.injEq] at h1
          exact Prod.ext (Subtype.ext (liftT_inj hL h1.2).2) h1.1
        · intro q
          simp only [traceArg, Fin.cons_succ, liftT]
          rw [q.1.2 j0 rfl]

/-- The index of the summed lifted traces. -/
def trIdx {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (d : ℕ) :
    (FreeT b Lf × FreeT b Lf × LieIdx N) × (AnchV d × Pt ℤ × Pt ℤ) ≃ AnchV d × (FineZ b × FineZ b × LieIdx N) :=
  Equiv.ofBijective (fun p => (p.2.1, (fz hL p.1.1 p.2.2.1, fz hL p.1.2.1 p.2.2.2, p.1.2.2))) (by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e2' := (fzEquiv hL).injective (a₁ := (p.1.1, p.2.2.1)) (a₂ := (q.1.1, q.2.2.1)) h2
      have e3 := (fzEquiv hL).injective (a₁ := (p.1.2.1, p.2.2.2)) (a₂ := (q.1.2.1, q.2.2.2)) h3
      simp only [Prod.mk.injEq] at e2' e3
      exact Prod.ext (Prod.ext e2'.1 (Prod.ext e3.1 h4)) (Prod.ext h1 (Prod.ext e2'.2 e3.2))
    · obtain ⟨⟨x, a⟩, hx⟩ := (fzEquiv hL).surjective q.2.1
      obtain ⟨⟨y, a'⟩, hy⟩ := (fzEquiv hL).surjective q.2.2.1
      exact ⟨((x, y, q.2.2.2), (q.1, a, a')), Prod.ext rfl (Prod.ext hx (Prod.ext hy rfl))⟩)

/-- `(V, a, a') ↦ (a, a', V)` with the anchor at the slot `2`. -/
def consEquiv2 {d : ℕ} (hd : 1 ≤ d) :
    AnchV d × Pt ℤ × Pt ℤ ≃ {W : Fin (d + 2) → Pt ℤ // W (Fin.succ (Fin.succ ⟨0, hd⟩)) = 0} where
  toFun p := ⟨Fin.cons p.2.1 (Fin.cons p.2.2 p.1.1), by simp only [Fin.cons_succ]; exact p.1.2 ⟨0, hd⟩ rfl⟩
  invFun W := (⟨Fin.tail (Fin.tail W.1), fun k hk => by
      rw [show k = ⟨0, hd⟩ from Fin.ext hk]; exact W.2⟩, W.1 0, W.1 1)
  left_inv p := by simp
  right_inv W := Subtype.ext (by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k <;> simp [Fin.tail])

theorem perMK_trace {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {c₀ C₀ : ℝ}
    (hc : 0 < c₀) {Γ : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e')))
    (hΓT : ∀ e e', ΓT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, Γ e (e'.1 + (Lf : ℤ) • v, e'.2))
    {d : ℕ} (hd : 1 ≤ d) {F : MKern (FineZ b) (Link ℤ) N (d + 2)} (hF : PerInv b Lc Lf F)
    (hn : kernANorm (posZ b) r F ≠ ⊤) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    MKern.trace (fun x y => ΓT x.1 y.1) (perMK b Lc Lf F) s =
      perMK b Lc Lf (MKern.trace (fun x y => Γ x.1 y.1) F) s + perMK b Lc Lf (MKern.trace (perErr b Lf Γ) F) s := by
  have hC : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΓ (0, 0) (0, 0))) (Real.exp_pos _)
  set B : ℝ≥0∞ := ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) + ENNReal.ofReal C₀
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  let K1 : FineZ b → FineZ b → ℝ := fun x y => Γ x.1 y.1
  let K2 : FineZ b → FineZ b → ℝ := perErr b Lf Γ
  let K3 : FineZ b → FineZ b → ℝ := fun x y => ΓT (projLink Lf x.1) (projLink Lf y.1)
  have hK1 : ∀ x y, ‖K1 x y‖ₑ ≤ B := fun x y => by
    refine le_trans ?_ le_add_self
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((hΓ _ _).trans ?_)
    refine mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)
    have : (0 : ℝ) ≤ c₀ * ldist x.1 y.1 := by positivity
    linarith
  have hK2 : ∀ x y, ‖K2 x y‖ₑ ≤ B := fun x y => by
    refine le_trans ?_ le_self_add
    refine enorm_tsum_le_tsum_enorm.trans (le_trans ?_ (Lib.Torus.per_tsum_le hc hΓ Lf x.1 y.1))
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun v : Pt ℤ => ‖Γ x.1 (y.1.1 + (Lf : ℤ) • v, y.1.2)‖ₑ)
  have hK3 : ∀ x y, ‖K3 x y‖ₑ ≤ B := fun x y => by
    refine le_trans ?_ le_self_add
    simp only [K3, hΓT]
    exact enorm_per_le hc hΓ Lf x.1 y.1
  have hsum : ∀ K : FineZ b → FineZ b → ℝ, (∀ x y, ‖K x y‖ₑ ≤ B) →
      Summable fun q : AnchV d × (FineZ b × FineZ b × LieIdx N) =>
        K q.2.1 q.2.2.1 * F (traceArg q.2 (liftT hL s q.1.1)) := fun K hK =>
    Lib.Series.summable_of_enorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hn) (trace_lift_bound hL hr hd K B hK F s))
  have h123 : ∀ x y, K1 x y + K2 x y = K3 x y := fun x y => by
    simp only [K1, K2, K3, perErr, hΓT]
    rw [(per_summable hc hΓ Lf x.1 y.1).tsum_eq_add_tsum_ite 0]
    simp only [smul_zero, add_zero]
    congr 1
    refine (tsum_subtype ({v : Pt ℤ | v ≠ 0}) (fun v => Γ x.1 (y.1.1 + (Lf : ℤ) • v, y.1.2))).trans ?_
    refine tsum_congr fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · simp [hv]
  -- the right side as one sum
  have hR : perMK b Lc Lf (MKern.trace (fun x y => Γ x.1 y.1) F) s +
      perMK b Lc Lf (MKern.trace (perErr b Lf Γ) F) s =
      ∑' q : AnchV d × (FineZ b × FineZ b × LieIdx N), K3 q.2.1 q.2.2.1 * F (traceArg q.2 (liftT hL s q.1.1)) := by
    rw [perMK_eq hL, perMK_eq hL]
    simp only [MKern.trace]
    rw [← (hsum K1 hK1).tsum_prod, ← (hsum K2 hK2).tsum_prod, ← (hsum K1 hK1).tsum_add (hsum K2 hK2)]
    refine tsum_congr fun q => ?_
    rw [← add_mul, h123]
  rw [hR, ← (trIdx (N := N) hL d).tsum_eq]
  have hS : Summable fun p : (FreeT b Lf × FreeT b Lf × LieIdx N) × (AnchV d × Pt ℤ × Pt ℤ) =>
      K3 ((trIdx hL d) p).2.1 ((trIdx hL d) p).2.2.1 *
        F (traceArg ((trIdx hL d) p).2 (liftT hL s ((trIdx hL d) p).1.1)) :=
    ((trIdx (N := N) hL d).summable_iff.2 (hsum K3 hK3))
  rw [hS.tsum_prod]
  simp only [MKern.trace]
  refine tsum_congr fun t => ?_
  rw [perMK_eq hL, tsum_anchV (fun W => F (liftT hL (traceArg t s) W)) (perInv_shift hL hF (traceArg t s))
    (Fin.succ (Fin.succ ⟨0, hd⟩)), ← (consEquiv2 hd).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [trIdx, Equiv.ofBijective_apply, K3, projLink_fz, consEquiv2, Equiv.coe_fn_mk]
  rw [traceArg_lift]

end YMFlow.M2.Proofs.HeatOps
