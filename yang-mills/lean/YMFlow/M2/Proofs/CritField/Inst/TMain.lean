module

public import YMFlow.M2.Proofs.CritField.Inst.ZMain
public import YMFlow.M2.Proofs.CritField.Inst.T
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14

/-!
# The conclusions on the tori
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology Matrix
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {Lc Lf : ℕ+}
  {η CG cM r ρB : ℝ}

/-- The bundle of assumptions on a torus. -/
abbrev PT (K : Construction N ε) (W0 : LocalAction N c Cj) (D : Lib.Critical.JetC K h) (η CG cM r ρB : ℝ) (Lc Lf : ℕ+)
    (hL : (Lf : ℕ) = K.b * Lc) (M Γ : (Lib.Critical.LT K Lc Lf hL).Fr → (Lib.Critical.LT K Lc Lf hL).Fr → ℝ) : Prop :=
  Pack K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL) Lib.Misc.S η CG cM r ρB M Γ (Lib.Critical.PsiT K W0 Lc Lf)

variable {hL : (Lf : ℕ) = K.b * Lc} {M Γ : (Lib.Critical.LT K Lc Lf hL).Fr → (Lib.Critical.LT K Lc Lf hL).Fr → ℝ}

/-- The first group of clauses. -/
theorem body_T (P : PT K W0 D η CG cM r ρB Lc Lf hL M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (V : Field (Torus Lc) (SU N)) (hV : ∀ f, absSU (V f) ≤ r') :
    (∃! U : Field (Torus Lf) (SU N), IsCriticalT K W0 r V U) ∧
    (∀ U : Field (Torus Lf) (SU N), IsCriticalT K W0 r V U → ∀ e, absSU (U e) ≤ r / 2) ∧
    (∀ U : Field (Torus Lf) (SU N), InLaplaceRegionT K r U → HessGeT (critHessT K W0 V U) (cM / 2)) ∧
    ∀ A₀ : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * r) →
      HessGeT (hessExpT K W0 V A₀) (cM / 2) := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have hc : ∀ U, IsCriticalT K W0 r V U ↔ U = (Lib.Critical.LT K Lc Lf hL).UZ (P.zs (Lib.Critical.logC V)) := fun U =>
    (Lib.Critical.isCriticalT_iff hL V U).trans (P.crit_iff' hr0 hr hV U)
  refine ⟨⟨_, (hc _).2 rfl, fun U hU => (hc U).1 hU⟩, fun U hU e => ?_, fun U hU x => ?_, fun A₀ h0 hA x => ?_⟩
  · rw [(hc U).1 hU]
    exact P.absSU_crit h1 e
  · simp only [Lib.Critical.lcH_T hL]
    exact P.region_form hr0 hr hV hU (Finset.univ : Finset (FreeLinkT K.b Lf N)) x
  · simp only [Lib.Critical.leH_T hL]
    exact P.exp_form hr0 hr hV h0 hA (Finset.univ : Finset (FreeLinkT K.b Lf N)) x

theorem slices_T (P : PT K W0 D η CG cM r ρB Lc Lf hL M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N)) (hU : IsCritFamT K W0 r r' Ustar)
    (V₀ : Field (Torus Lc) (SU N)) (hV : ∀ f, absSU (V₀ f) < r') (e : Link (Torus Lf)) (α : LieIdx N) (j : ℕ) :
    SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0 :=
  P.slices hr0 hr (fun V hV => (Lib.Critical.isCriticalT_iff hL V _).1 (hU V hV)) hV e α j

/-- The decay of `𝒞(V)`. -/
theorem decay_T (P : PT K W0 D η CG cM r ρB Lc Lf hL M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (V : Field (Torus Lc) (SU N)) (hV : ∀ f, absSU (V f) ≤ r') (U : Field (Torus Lf) (SU N))
    (hU : IsCriticalT K W0 r V U) (p p' : FreeLinkT K.b Lf N) :
    |CfieldT K W0 V U p p'| ≤ (4 * (CG * Lib.Misc.S η) + 1) * Real.exp (-(Lib.Critical.lRate K W0.toLocalTerms D (CG * Lib.Misc.S η) *
      pdist (cellT K.b Lc p.1.1.1) (cellT K.b Lc p'.1.1.1))) := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have hG : 0 ≤ CG * Lib.Misc.S η := mul_nonneg P.hCG (P.hS η P.hη).1
  have h3 := (P.crit_iff' hr0 hr hV U).1 ((Lib.Critical.isCriticalT_iff hL V U).1 hU)
  have h4 : critHessT K W0 V U = Matrix.of fun p p' : FreeLinkT K.b Lf N => P.Hker (P.zs (Lib.Critical.logC V)) p p' := by
    funext p p'
    have h5 := P.hess_at h1 p p'
    rw [h2] at h5
    rw [Lib.Critical.lcH_T hL, h3]
    exact h5
  have h6 : CfieldT K W0 V U = Matrix.of fun p p' : FreeLinkT K.b Lf N => P.Cker (P.zs (Lib.Critical.logC V)) p p' := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h4]
    ext p p''
    have h7 := (P.inv_ker (P.norm_zs h1) p p'').1.2
    have h8 := (tsum_fintype (L := .unconditional _) fun p' : FreeLinkT K.b Lf N =>
      P.Hker (P.zs (Lib.Critical.logC V)) p p' * P.Cker (P.zs (Lib.Critical.logC V)) p' p'').symm.trans h7
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h8.trans (Lib.Misc.ite_inst _ _)
  rw [h6]
  refine (P.Cker_le (P.norm_zs h1) p p').trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left ?_ (Lib.Critical.lRate_spec K W0.toLocalTerms D hG).1.le))) (Real.exp_pos _).le (by linarith))
  show _ ≤ ((ldist p.1.1 p'.1.1 : ℕ) : ℝ)
  exact_mod_cast Lib.LatticeSym.pdist_cellT_le hL p.1.1.1 p'.1.1.1

end YMFlow.M2.Proofs.CritField
