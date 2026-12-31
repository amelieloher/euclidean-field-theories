module

public import YMFlow.M2.Proofs.CritField.Lat.Asm
public import YMFlow.M2.Proofs.CritField.Inst.Z
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Series.Series06
import YMFlow.Lib.Taylor.Taylor28

/-!
# The conclusions on `ℤ⁴`
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h}
  {η CG cM r ρB : ℝ} {M Γ : (Lib.Critical.LZ K).Fr → (Lib.Critical.LZ K).Fr → ℝ}

/-- The bundle of assumptions on `ℤ⁴`. -/
abbrev PZ (K : Construction N ε) (W0 : LocalAction N c Cj) (D : Lib.Critical.JetC K h) (η CG cM r ρB : ℝ)
    (M Γ : (Lib.Critical.LZ K).Fr → (Lib.Critical.LZ K).Fr → ℝ) : Prop :=
  Pack K W0.toLocalTerms D (Lib.Critical.LZ K) Lib.Misc.S η CG cM r ρB M Γ (PhiDiffZ K W0)

/-- The inverse of the second derivative at the critical point, for `V = exp(B)`: the kernel `Cker`. -/
theorem isInv_Cker (P : PZ K W0 D η CG cM r ρB M Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) :
    IsInvExpZ (b := K.b) (fun p p' => (P.Hker (P.zs B) p p' : ℂ)) (fun p p' => (P.Cker (P.zs B) p p' : ℂ)) := by
  have hz := P.norm_zs hB
  have hG : 0 ≤ CG * Lib.Misc.S η := mul_nonneg P.hCG (P.hS η P.hη).1
  refine ⟨⟨Lib.Critical.lRate K W0.toLocalTerms D (CG * Lib.Misc.S η), 4 * (CG * Lib.Misc.S η), (Lib.Critical.lRate_spec K W0.toLocalTerms D hG).1, fun p p' => ?_⟩, fun p p'' => ?_, fun p p'' => ?_,
    fun p p'' => ?_, fun p p'' => ?_⟩
  · rw [Complex.norm_real]
    exact P.Cker_le hz p p'
  · exact Lib.Series.cast_summable (P.inv_ker hz p p'').1.1
  · exact Lib.Series.cast_summable (P.inv_ker hz p p'').2.1
  · exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p p'').1.2
  · exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p p'').2.2

/-- Every inverse with a decaying kernel is `Cker`. -/
theorem inv_eq_Cker (P : PZ K W0 D η CG cM r ρB M Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB)
    {C' : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hC : IsInvExpZ (b := K.b) (fun p p' => (P.Hker (P.zs B) p p' : ℂ)) (fun p p' => (C' p p' : ℂ)))
    (p p' : FreeLinkZ K.b N) : C' p p' = P.Cker (P.zs B) p p' := by
  obtain ⟨⟨c₀, C₀, hc, hd⟩, -, -, -, hi⟩ := hC
  refine P.inv_unique (P.norm_zs hB) (fun p => ?_) (fun p p'' => ?_) p p'
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p' => ?_)
      ((Lib.Critical.FL_rows (N := N) (Lib.Critical.LZ K) (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K)) hc p).1.mul_left C₀)
    have := hd p p'
    rw [Complex.norm_real] at this
    exact this
  · exact (Lib.Series.cast_tsum _ _).2 (hi p p'')

theorem critHessZ_zs (P : PZ K W0 D η CG cM r ρB M Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) :
    critHessZ K W0 (fun f => expSU (B f)) ((Lib.Critical.LZ K).UZ (P.zs B)) = P.Hker (P.zs B) :=
  funext fun p => funext fun p' => P.hess_at hB p p'

/-- The first group of clauses. -/
theorem body_Z (P : PZ K W0 D η CG cM r ρB M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (V : Field ℤ (SU N)) (hV : ∀ f, absSU (V f) ≤ r') :
    (∃! U, IsCriticalZ K W0 r V U) ∧ (∀ U, IsCriticalZ K W0 r V U → ∀ e, absSU (U e) ≤ r / 2) ∧
    (∀ U, InLaplaceRegionZ K r U → HessGe (critHessZ K W0 V U) (cM / 2)) ∧
    (∀ A₀ : Field ℤ (Lie N), (∀ e, inTree K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * r) →
      HessGe (hessExpZ K W0 V A₀) (cM / 2)) ∧
    ∀ U, IsCriticalZ K W0 r V U → ∃ C, IsCfieldZ K W0 r V U C := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have hc : ∀ U, IsCriticalZ K W0 r V U ↔ U = (Lib.Critical.LZ K).UZ (P.zs (Lib.Critical.logC V)) := fun U =>
    (Lib.Critical.isCriticalZ_iff V U).trans (P.crit_iff' hr0 hr hV U)
  have hH : ∀ U, InLaplaceRegionZ K r U → HessGe (critHessZ K W0 V U) (cM / 2) := fun U hU =>
    Lib.Taylor.hessGe_of fun s x => P.region_form hr0 hr hV hU s x
  refine ⟨⟨_, (hc _).2 rfl, fun U hU => (hc U).1 hU⟩, fun U hU e => ?_, hH, fun A₀ h0 hA =>
    Lib.Taylor.hessGe_of fun s x => P.exp_form hr0 hr hV h0 hA s x, fun U hU => ?_⟩
  · rw [(hc U).1 hU]
    exact P.absSU_crit h1 e
  · refine ⟨P.Cker (P.zs (Lib.Critical.logC V)), hU, ⟨cM / 2, half_pos P.hcM, hH U hU.1⟩, ?_⟩
    have h3 := critHessZ_zs P h1
    rw [h2] at h3
    rw [(hc U).1 hU, h3]
    exact isInv_Cker P h1

theorem slices_Z (P : PZ K W0 D η CG cM r ρB M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (hU : ∀ V, (∀ f, absSU (V f) ≤ r') → IsCriticalZ K W0 r V (Ustar V)) (V₀ : Field ℤ (SU N))
    (hV : ∀ f, absSU (V₀ f) < r') (e : Link ℤ) (α : LieIdx N) (j : ℕ) :
    SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0 :=
  P.slices hr0 hr (fun V hV => (Lib.Critical.isCriticalZ_iff V _).1 (hU V hV)) hV e α j

/-- The smooth dependence on bounded coarse fields. -/
theorem smooth_Z (P : PZ K W0 D η CG cM r ρB M Γ) {r' : ℝ} (hr : 4 * r' ≤ ρB) :
    CritField.SmoothZ K W0 r r' := by
  intro Ustar Cst hU
  have hB : ∀ B ∈ Metric.ball (0 : lp (fun _ : Link ℤ => Lie N) ∞) r', ‖B‖ < ρB ∧
      Ustar (expField fun f => B f) = (Lib.Critical.LZ K).UZ (P.zs B) ∧
      critHessZ K W0 (expField fun f => B f) (Ustar (expField fun f => B f)) = P.Hker (P.zs B) ∧
      Cst (expField fun f => B f) = P.Cker (P.zs B) := fun B hB => by
    rw [mem_ball_zero_iff] at hB
    have h1 : ‖B‖ < ρB := by linarith [P.hr.ρB_pos]
    obtain ⟨c1, -, c3⟩ := hU (expField fun f => B f) fun f => ((h.exp _).trans (Lib.Critical.norm_coord_le B f)).trans hB.le
    have h2 : Ustar (expField fun f => B f) = (Lib.Critical.LZ K).UZ (P.zs B) :=
      (P.crit_iff h1 _).1 ((Lib.Critical.isCriticalZ_iff _ _).1 c1)
    have h3 : critHessZ K W0 (expField fun f => B f) (Ustar (expField fun f => B f)) = P.Hker (P.zs B) := by
      rw [h2]; exact critHessZ_zs P h1
    refine ⟨h1, h2, h3, ?_⟩
    rw [h3] at c3
    exact funext fun p => funext fun p' => inv_eq_Cker P h1 c3 p p'
  have hsub : Metric.ball (0 : lp (fun _ : Link ℤ => Lie N) ∞) r' ⊆ Metric.ball 0 ρB :=
    Metric.ball_subset_ball (by linarith [P.hr.ρB_pos])
  refine ⟨⟨fun B => Lib.Critical.extL (Lib.Critical.LZ K) (P.sol B), (Lib.Critical.extL (Lib.Critical.LZ K)).contDiff.comp_contDiffOn (P.sol_smooth.mono hsub),
    fun B hb e => ?_⟩, fun p p' => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hB B hb
    rw [h2, Lib.Critical.extL_apply]
    exact (P.log_crit h1 e).symm
  · exact ((P.ker_smooth p p').1.mono hsub).congr fun B hb => by rw [(hB B hb).2.2.1]
  · exact ((P.ker_smooth p p').2.mono hsub).congr fun B hb => by rw [(hB B hb).2.2.2]

/-- The decay of every inverse. -/
theorem decay_Z (P : PZ K W0 D η CG cM r ρB M Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (V : Field ℤ (SU N)) (hV : ∀ f, absSU (V f) ≤ r') (U : Field ℤ (SU N))
    (C' : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (hC : IsCfieldZ K W0 r V U C') (p p' : FreeLinkZ K.b N) :
    |C' p p'| ≤ (4 * (CG * Lib.Misc.S η) + 1) * Real.exp (-(Lib.Critical.lRate K W0.toLocalTerms D (CG * Lib.Misc.S η) *
      pdist (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1))) := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have hG : 0 ≤ CG * Lib.Misc.S η := mul_nonneg P.hCG (P.hS η P.hη).1
  obtain ⟨c1, -, c3⟩ := hC
  have h3 := (P.crit_iff' hr0 hr hV U).1 ((Lib.Critical.isCriticalZ_iff _ _).1 c1)
  have h4 := critHessZ_zs P h1
  rw [h2] at h4
  rw [h3, h4] at c3
  rw [inv_eq_Cker P h1 c3 p p']
  refine (P.Cker_le (P.norm_zs h1) p p').trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left ?_ (Lib.Critical.lRate_spec K W0.toLocalTerms D hG).1.le))) (Real.exp_pos _).le (by linarith))
  show _ ≤ ((ldist p.1.1 p'.1.1 : ℕ) : ℝ)
  exact_mod_cast Lib.LatticeSym.pdist_cellZ_le (Lib.Misc.K_b_pos K) p.1.1.1 p'.1.1.1

end YMFlow.M2.Proofs.CritField
