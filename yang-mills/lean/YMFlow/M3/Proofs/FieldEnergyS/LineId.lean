module

public import YMFlow.M3.Proofs.FieldEnergyS.TreeId
public import YMFlow.M3.Proofs.FieldEnergyS.PiId
public import YMFlow.M3.Proofs.FieldEnergyS.LineT
public import YMFlow.M3.Proofs.FieldEnergyS.Clause2
public import YMFlow.Lib.Critical.RAC2

/-!
# l.fieldenergy, Part B: the limits of the lines at `A^{(1)}` are those of the paper (B:55, B:69, B:81)

Along coarse lines in the direction of (a periodic lift of) `A^{(1)}`: the limit of the critical fields is `sÃ^{(1)}`
(`ulim_A1`, l.criticalfield (iii)), the limit of the coefficients of `𝒢^𝒯` is `treeInvExt` (`CSeq.tZJ_A1`), and the
limit of the lines is `lineCoef` (`CSeq.lZJ_A1`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## The periodic lift of a field of linear growth -/

/-! ## The critical field at `A^{(1)}` -/

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-! ## `𝒢^𝒯` at `A^{(1)}` -/

theorem tZJ_off (u : FLab N → ℝ) (n : ℕ) (i j : FLab N) (hh : ¬ (¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1)) :
    YMFlow.Lib.Critical.tZJ K CZ u n i j = 0 := by
  have hZ : YMFlow.Lib.Critical.tZ K CZ i j = fun _ => 0 := by funext B; unfold YMFlow.Lib.Critical.tZ; rw [dif_neg hh]
  unfold YMFlow.Lib.Critical.tZJ
  rw [hZ]
  rcases n with _ | _ | _ | n
  · exact YMFlow.Lib.Critical.cfT_zero _ _
  · simp [YMFlow.Lib.Critical.insJ, YMFlow.Lib.Critical.cfT_zero]
  · simp [YMFlow.Lib.Critical.insJ, YMFlow.Lib.Critical.cfT_zero]
  · rfl

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) {θ a : ℝ}
include h

/-- **The limit of the coefficients of `𝒢^𝒯` at `A^{(1)}`.** -/
theorem CSeq.tZJ_A1 (H : HaarChart N) {cg : ℝ} (hr : YMFlow.Lib.Critical.Rates K cg c₁ a θ) (hcW : 1000 * θ ≤ c) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (h3 : M2.CriticalField.PartIII K W0 r r') {X : Lie N}
    (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) :
    ∀ n ≤ 2, ∀ i j, YMFlow.Lib.Critical.tZJ K CZ (fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) n i j = treeInvExt K W0 X G0 n i j := by
  have hA := YMFlow.Lib.Critical.pLift_line h.hL (YMFlow.Lib.Critical.LG_A1 hX) hr.θ0
  have hT := h.CJ_both hA hr.θ0 (hr.le (by norm_num)) hr.ac₁
  have h1 := fun {n} (hn : n ≤ 2) => (YMFlow.Lib.Critical.CSeq.hess_inv (h := h)) H hA hr hcW hcH hpos hn
  rw [YMFlow.Lib.Critical.ulim_A1 h.r'0 h.famZ h.c10 hb h3 hX] at h1
  refine tree_ident hX hG0 (H := YMFlow.Lib.Critical.hZJ K W0 (YMFlow.Lib.Critical.uA (magA1 X)) (YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT K.b X))) (tZJ_off _)
    (fun n hn p p' => hZJ_A1 H hX hn p p') (fun j => col_bdd hT.1 hT.2 hr.θ0.le (by norm_num)
      ((hr.le (x := 2 * 4) (by norm_num))) j) fun n hn i k => h1 hn i k

end YMFlow.M3.Proofs.FieldEnergyS
