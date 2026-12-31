module

public import YMFlow.M2.Proofs.CritCoeff.Inst.ZMain
public import YMFlow.M2.Proofs.CritCoeff.Lat.Ob
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series06

/-!
# The four functions on `ℤ⁴`

For a family as in `IsCritFamZ`, the functions of the statement are `sol`, `Hker`, `Cv`, `Lv` of the logarithm of the
coarse field (`fam_Z`), and the logarithm exists (`log_exists_Z`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}

section General

variable {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {W : LocalTerms N c Cj} {D : Lib.Critical.JetC K h} {L : Lib.Critical.Lat R Rc}
  {A : CP} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)} {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

omit [CommRing R] [CommRing Rc] [DecidableEq R] in
theorem ite_instC {p : Prop} (d d' : Decidable p) (a b : ℂ) : @ite ℂ p d a b = @ite ℂ p d' a b := by
  by_cases hp : p <;> simp [hp]

omit [CommRing R] [CommRing Rc] [DecidableEq R] in
theorem zH_ite {ι : Type} (H : ι → ι → ℝ) (z : ℂ) (d : DecidableEq ι) (p a : ι) :
    Lib.Resolvent.zH H z p a = (@ite ℂ (p = a) (d p a) z 0) - (H p a : ℂ) := by
  unfold Lib.Resolvent.zH; exact congrArg (· - (H p a : ℂ)) (ite_instC _ _ _ _)

/-- The kernel of the inverse is the resolvent at `0`. -/
theorem Pack.Cv_eq (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < A.ρB)
    (p q : L.FL N) : P.Cv B p q = P.Cker (P.zs B) p q := by
  have hz := P.norm_zs hB
  have hG : 0 ≤ A.G := P.F.G_nonneg
  have hl := (Lib.Critical.lRate_spec K W D hG).1
  have hk : Lib.Resolvent.KDec ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N) (fun p q => ((P.Cker (P.zs B) p q : ℝ) : ℂ)) (4 * A.G) (Lib.Critical.lRate K W D A.G) := fun p q => by
    rw [Complex.norm_real]; exact P.Cker_le hz p q
  have hRS := hk.rs (erows_FL L P.hS) (by positivity) hl
  have h0 : ∀ p q, Lib.Resolvent.zH (P.Hker (P.zs B)) 0 p q = -((P.Hker (P.zs B) p q : ℝ) : ℂ) := fun p q => by
    unfold Lib.Resolvent.zH; rw [ite_self, zero_sub]
  have hR : Lib.Resolvent.IsRes (P.Hker (P.zs B)) 0 fun p q => -((P.Cker (P.zs B) p q : ℝ) : ℂ) := by
    refine ⟨⟨_, hRS.nonneg, fun p => ?_, fun p => ?_⟩, fun p q => ?_, fun p q => ?_⟩
    · simp only [norm_neg]; exact hRS.summ p
    · simp only [norm_neg]; exact hRS.rows p
    · simp only [h0, neg_mul_neg]
      exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p q).1.2
    · simp only [h0, neg_mul_neg]
      exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p q).2.2
  unfold Pack.Cv
  rw [hR.entC_eq (P.hdata hB).rs, Complex.neg_re, Complex.ofReal_re, neg_neg]

/-- The component of the logarithm of the critical field at any link. -/
def solA (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (α : LieIdx N) (e : Link R)
    (B : lp (fun _ : Link Rc => Lie N) ∞) : ℝ := inner ℝ (lieBasis N α) (L.extF (⇑(P.sol B)) e)

theorem ob_solA (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (α : LieIdx N) (e : Link R) :
    Ob L A.ρB (fun k => max (MO K W D A k) 0) (CO K W D A) (lO K W D A) e e (solA P α e) := by
  by_cases ht : L.tree e
  · have h0 : solA P α e = fun _ => 0 := funext fun B => by
      unfold solA; rw [L.extF_tree _ ht, inner_zero_right]
    rw [h0]
    refine ⟨(Lib.Resolvent.bd_const (0 : ℝ) _).weaken fun k => by rw [norm_zero]; exact le_max_right _ _, fun B _ => ?_,
      fun m hm B B' _ _ _ => ?_⟩
    · rw [abs_zero]; exact mul_nonneg P.CO_nonneg (Real.exp_pos _).le
    · rw [sub_zero, abs_zero]; exact mul_nonneg P.CO_nonneg hm
  · have h1 := (P.ob_all F).1 ⟨e, ht⟩ (lieBasis N α) ((Lib.Critical.bas (Lie N)).norm_eq_one α).le
    have h0 : solA P α e = fun B => inner ℝ (lieBasis N α) (P.sol B ⟨e, ht⟩) := funext fun B => by
      unfold solA; rw [L.extF_free _ ⟨e, ht⟩]
    rw [h0]
    exact h1.weaken (fun k => le_max_left _ _) P.CO_nonneg le_rfl le_rfl

/-- The other functions with the same constants. -/
theorem ob_HCL (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (p q : L.FL N) :
    Ob L A.ρB (fun k => max (MO K W D A k) 0) (CO K W D A) (lO K W D A) p.1.1 q.1.1 (fun B => P.Hker (P.zs B) p q) ∧
    Ob L A.ρB (fun k => max (MO K W D A k) 0) (CO K W D A) (lO K W D A) p.1.1 q.1.1 (fun B => P.Cv B p q) ∧
    Ob L A.ρB (fun k => max (MO K W D A k) 0) (CO K W D A) (lO K W D A) p.1.1 q.1.1 fun B => P.Lv B p q := by
  obtain ⟨h1, h2, h3⟩ := (P.ob_all F).2 p q
  exact ⟨h1.weaken (fun k => le_max_left _ _) P.CO_nonneg le_rfl le_rfl,
    h2.weaken (fun k => le_max_left _ _) P.CO_nonneg le_rfl le_rfl,
    h3.weaken (fun k => le_max_left _ _) P.CO_nonneg le_rfl le_rfl⟩

end General

variable {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {G cM r ρB l₀ : ℝ} {Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)}

/-- The constants of a family on `ℤ⁴` or on a torus. -/
abbrev AZ (G cM r ρB l₀ : ℝ) : CP := { G := G, cM := cM, r := r, ρB := ρB, Sd := Lib.Misc.S, l₀ := l₀ }

/-- The inverses of the statement are the inverses of the resolvent calculus. -/
theorem isRes_of_inv (P : PZ K W0 D G cM r ρB Γ) (B : lp (fun _ : Link ℤ => Lie N) ∞) {z : ℂ}
    {Rz : FreeLinkZ K.b N → FreeLinkZ K.b N → ℂ}
    (hR : IsInvExpZ (b := K.b) (fun p p' => (if p = p' then z else 0) - (P.Hker (P.zs B) p p' : ℂ)) Rz) :
    Lib.Resolvent.IsRes (P.Hker (P.zs B)) z Rz := by
  obtain ⟨⟨c₀, C₀, hc, hd⟩, -, -, h1, h2⟩ := hR
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hk : Lib.Resolvent.KDec ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL (Lib.Critical.LZ K)) N) Rz (max C₀ 0) c₀ := fun p q =>
    (hd p q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨⟨_, hk.rs (erows_FL (N := N) (Lib.Critical.LZ K) (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K))) hC hc⟩, fun p q => ?_, fun p q => ?_⟩
  · exact (tsum_congr fun a => congrArg (· * Rz a q) (zH_ite _ z _ p a)).trans ((h1 p q).trans (ite_instC _ _ _ _))
  · exact (tsum_congr fun a => congrArg (Rz p a * ·) (zH_ite _ z _ a q)).trans ((h2 p q).trans (ite_instC _ _ _ _))

/-- The resolvents of the calculus are inverses in the sense of the statement. -/
theorem inv_of_res (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) {z : ℂ}
    (hz : cUp K W0.toLocalTerms D Lib.Misc.S cM - cM / 2 / 2 ≤ ‖z - (cUp K W0.toLocalTerms D Lib.Misc.S cM : ℝ)‖) :
    IsInvExpZ (b := K.b) (fun p p' => (if p = p' then z else 0) - (P.Hker (P.zs B) p p' : ℂ))
      (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) z)) := by
  have hd := P.hdata hB
  obtain ⟨-, h2, -, -, h5, h6⟩ := hd.res hz
  have hz1 := Lib.Resolvent.rs_zH hd.rs z
  have hb : ∀ p q, ‖Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) z) p q‖ ≤
      ‖resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) z‖ := fun p q => Lib.Resolvent.norm_entC_le _ p q
  have hzb : ∀ p q, ‖Lib.Resolvent.zH (P.Hker (P.zs B)) z p q‖ ≤ ‖z‖ + Lib.Critical.decM K W0.toLocalTerms D.KJ D.CQ 2 * SdF N Lib.Misc.S (2 * (c / 4)) :=
    fun p q => ((hz1.summ p).le_tsum q fun _ _ => norm_nonneg _).trans (hz1.rows p)
  refine Eq.mpr (congrArg (fun M => IsInvExpZ (b := K.b) M (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) z)))
    (funext fun p => funext fun p' => (zH_ite _ z _ p p').symm)) ?_
  refine ⟨⟨_, _, hd.rrate_pos, h2⟩, fun p q => ?_, fun p q => ?_, fun p q => (h6.right p q).trans (ite_instC _ _ _ _),
    fun p q => (h6.left p q).trans (ite_instC _ _ _ _)⟩
  · refine Summable.of_norm_bounded ((hz1.summ p).mul_right ‖resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) z‖) fun a => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb a q) (norm_nonneg _)
  · refine Summable.of_norm_bounded ((h5.summ p).mul_right
      (‖z‖ + Lib.Critical.decM K W0.toLocalTerms D.KJ D.CQ 2 * SdF N Lib.Misc.S (2 * (c / 4)))) fun a => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hzb a q) (norm_nonneg _)

/-- The critical field and the second derivative at it. -/
theorem crit_Z (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) {U : Field ℤ (SU N)}
    (hU : IsCriticalZ K W0 r (expField fun f => B f) U) :
    U = (Lib.Critical.LZ K).UZ (P.zs B) ∧ critHessZ K W0 (expField fun f => B f) U = P.Hker (P.zs B) := by
  have h3 := (P.crit_iff hB U).1 ((Lib.Critical.isCriticalZ_iff _ _).1 hU)
  exact ⟨h3, by rw [h3]; exact critHessZ_zs P hB⟩

/-- **`log 𝒞(V)` exists.** -/
theorem log_exists_Z (P : PZ K W0 D G cM r ρB Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB) {V U : Field ℤ (SU N)}
    (hV : ∀ f, absSU (V f) ≤ r') (hU : IsCriticalZ K W0 r V U) : ∃ L, IsLogCfieldZ K W0 r V U L := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have h3 : critHessZ K W0 V U = P.Hker (P.zs (Lib.Critical.logC V)) := by
    have hU' := hU
    rw [← h2] at hU'
    have h4 := (crit_Z P h1 hU').2
    exact (congrArg (fun V => critHessZ K W0 V U) h2).symm.trans h4
  have hd := P.hdata h1
  refine ⟨_, hU, ⟨_, half_pos P.hcM, (body_Z P hr0 hr V hV).2.2.1 U hU.1⟩, cUp K W0.toLocalTerms D Lib.Misc.S cM,
    cUp K W0.toLocalTerms D Lib.Misc.S cM - cM / 2 / 2, fun z => Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (P.Hker (P.zs (Lib.Critical.logC V)))) z),
    hd.radius.1, hd.radius.2, fun z hz => ?_, fun p q => hd.circle_int p q, fun p q => rfl⟩
  rw [h3]
  exact inv_of_res P h1 hz

/-- **The four functions on `ℤ⁴`**, at `exp B`. -/
theorem fam_exp_Z (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB)
    {U : Field ℤ (SU N)} {Cs Ls : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hC : IsCfieldZ K W0 r (expField fun f => B f) U Cs) (hL : IsLogCfieldZ K W0 r (expField fun f => B f) U Ls) :
    (∀ e α, inner ℝ (lieBasis N α) (logSU (U e)) = solA (A := AZ G cM r ρB l₀) P α e B) ∧
    ∀ p q, critHessZ K W0 (expField fun f => B f) U p q = P.Hker (P.zs B) p q ∧
      Cs p q = Pack.Cv (A := AZ G cM r ρB l₀) P B p q ∧ Ls p q = Pack.Lv (A := AZ G cM r ρB l₀) P B p q := by
  obtain ⟨c1, -, c3⟩ := hC
  obtain ⟨-, -, cc, rr, Res, g1, g2, g3, -, g5⟩ := hL
  obtain ⟨h2, h3⟩ := crit_Z P hB c1
  rw [h3] at c3 g3
  refine ⟨fun e α => ?_, fun p q => ⟨by rw [h3], ?_, ?_⟩⟩
  · unfold solA
    rw [h2, ← P.log_crit hB e]
    rfl
  · rw [inv_eq_Cker P hB c3 p q]
    exact (Pack.Cv_eq (A := AZ G cM r ρB l₀) P hB p q).symm
  · rw [g5 p q]
    have h4 := (P.hdata hB).log_circle g1 g2 (Res := Res) (fun z hz => isRes_of_inv P _ (g3 z hz)) p q
    unfold Pack.Lv
    rw [← h4]

/-- **The four functions on `ℤ⁴`.** -/
theorem fam_Z (P : PZ K W0 D G cM r ρB Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hF : IsCritFamZ K W0 r r' Ustar Cst Lst) {V : Field ℤ (SU N)} (hV : ∀ f, absSU (V f) ≤ r') :
    (∀ e α, inner ℝ (lieBasis N α) (logSU (Ustar V e)) = solA (A := AZ G cM r ρB l₀) P α e (Lib.Critical.logC V)) ∧
    ∀ p q, critHessZ K W0 V (Ustar V) p q = P.Hker (P.zs (Lib.Critical.logC V)) p q ∧
      Cst V p q = Pack.Cv (A := AZ G cM r ρB l₀) P (Lib.Critical.logC V) p q ∧
      Lst V p q = Pack.Lv (A := AZ G cM r ρB l₀) P (Lib.Critical.logC V) p q := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  obtain ⟨c1, c2⟩ := hF V hV
  have h3 : V = expField fun f => Lib.Critical.logC V f := h2.symm
  have e : ∀ V', V = V' → IsCfieldZ K W0 r V' (Ustar V) (Cst V) ∧ IsLogCfieldZ K W0 r V' (Ustar V) (Lst V) ∧
      critHessZ K W0 V (Ustar V) = critHessZ K W0 V' (Ustar V) := by
    rintro _ rfl; exact ⟨c1, c2, rfl⟩
  obtain ⟨e1, e2, e3⟩ := e _ h3
  rw [e3]
  exact fam_exp_Z P h1 e1 e2

/-- **The smooth dependence of `log 𝒞`.** -/
theorem smoothLog_Z (P : PZ K W0 D G cM r ρB Γ) (F : FlatW (Lib.Critical.LZ K) G l₀ Γ) {r' : ℝ}
    (hr : 4 * r' ≤ ρB) : CritCoeff.SmoothLogZ K W0 r r' := by
  intro Ustar Cst Lst hF p q
  have hρ := P.hr.ρB_pos
  have hsub : Metric.ball (0 : lp (fun _ : Link ℤ => Lie N) ∞) r' ⊆ Metric.ball 0 ρB :=
    Metric.ball_subset_ball (by linarith)
  refine ((Pack.ob_all (A := AZ G cM r ρB l₀) P F).2 p q).2.2.bd.smooth.mono hsub |>.congr fun B hB => ?_
  have h1 := mem_ball_zero_iff.1 hB
  obtain ⟨c1, c2⟩ := hF (expField fun f => B f) fun f => ((h.exp _).trans (Lib.Critical.norm_coord_le B f)).trans h1.le
  exact ((fam_exp_Z (l₀ := l₀) P (mem_ball_zero_iff.1 (hsub hB)) c1 c2).2 p q).2.2

end YMFlow.M2.Proofs.CritCoeff
