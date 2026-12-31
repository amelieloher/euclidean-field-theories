module

public import YMFlow.M2.Proofs.CritField.Lat.Fix
public import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.SUChart.SUChart07

/-!
# The critical point on a lattice

Under the assumptions collected in `Pack` (with constants which are the same for all lattices): for a coarse field
`V = exp(B)`, `‖B‖ < ρB`, the critical point in the region of radius `r` is `exp(a_*(B))`, `a_*` the zero of the
gradient, smooth in `B`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-- The assumptions. -/
structure Pack (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (L : Lib.Critical.Lat R Rc) (Sd : ℝ → ℝ)
    (η CG cM r ρB : ℝ) (M Γ : L.Fr → L.Fr → ℝ)
    (Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ) : Prop where
  F : FlatData K W D L η CG cM M Γ
  hS : Lib.Critical.ExpRows L Sd
  hη : 0 < η
  hCG : 0 ≤ CG
  hcM : 0 < cM
  hr : Rad K W D (CG * Sd η) cM r ρB
  hΨ : L.PhiOf K W D.KJ D.CQ D.ρ Ψ

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {η CG cM r ρB : ℝ} {M Γ : L.Fr → L.Fr → ℝ}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem rad (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) : Lib.Critical.FixData.Radii (P.F.fix1 P.hS P.hη P.hCG) r ρB :=
  P.hr.radii P.F P.hS P.hη P.hCG

/-- The logarithm of the critical point, `a_*(B)`. -/
def sol (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) : lp (fun _ : Link Rc => Lie N) ∞ → Lib.Critical.FE L.Fr (Lie N) := P.rad.sol

theorem lt_c₁ (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) : 2 * r + ρB < c₁ / 8 := P.hr.lt.trans_le D.ρ_le

theorem norm_pair (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) : ‖(a, B)‖ ≤ 2 * r + ρB := by
  have h1 := P.hr.r_pos
  have h2 := P.hr.ρB_pos
  rw [Prod.norm_mk]
  exact max_le (by linarith) (by linarith)

theorem mem (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) :
    (a, B) ∈ Metric.ball (0 : Lib.Critical.FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) D.ρ := by
  rw [mem_ball_zero_iff]
  exact (P.norm_pair ha hB).trans_lt P.hr.lt

theorem small (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)} (ha : ‖a‖ ≤ 2 * r) :
    ‖a‖ < c₁ / 4 := by
  have h1 := P.lt_c₁
  have h2 := P.hr.ρB_pos
  have h3 := h.c₁_pos
  linarith

theorem memU (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) :
    ((0, (a, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ := Lib.Critical.embU_mem (P.mem ha hB)

theorem memE (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) :
    ((a, (0, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ := by
  have h1 := Lib.Critical.emb_mem (P.mem ha hB)
  rw [Lib.Critical.emb_apply] at h1
  exact h1

theorem UZ_logF (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {U : Field R (SU N)}
    (hU : (∀ e, L.tree e → U e = 1) ∧ ∀ e, ¬ L.tree e → absSU (U e) ≤ r) (B : lp (fun _ : Link Rc => Lie N) ∞) :
    ‖Lib.Critical.logF L U‖ ≤ 2 * r ∧ L.UZ (0, (Lib.Critical.logF L U, B)) = U := by
  have hr := P.hr.r_pos
  have hr1 : r < c₁ := by linarith [P.lt_c₁, P.hr.ρB_pos, h.c₁_pos]
  obtain ⟨h1, h2⟩ := Lib.Critical.log_family h (V := fun e : L.Fr => U e.1) hr.le hr1 fun e => hU.2 e.1 e.2
  refine ⟨h1, ?_⟩
  funext g
  by_cases hg : L.tree g
  · rw [L.UZ_tree _ hg, hU.1 g hg]
  · rw [Lib.Critical.UZ_zero_free L (Lib.Critical.logF L U) B ⟨g, hg⟩]
    unfold Lib.Critical.logF
    rw [(h2 ⟨g, hg⟩).1, (h2 ⟨g, hg⟩).2]

theorem gradU_zero_iff (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) :
    (∀ e, (Lib.Critical.latFam K W D.KJ D.CQ L).gradAt e (0, (a, B)) = 0) ↔ Lib.Critical.gAB K W D L (a, B) = 0 := by
  have hac : ‖a‖ < c₁ / 4 := P.small ha
  rw [Lib.Critical.gAB_apply, ← Lib.Critical.grad_eq_zero_iff L (P.memE ha hB)]
  exact Lib.Critical.grad_zero_iff hac (P.memU ha hB) (P.memE ha hB)

/-- The critical equation is the vanishing of the gradient in the variables `(0,(a,B))`. -/
theorem deriv_iff (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (hz : ((0, (a, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ) :
    (∀ e, ¬ L.tree e → ∀ X : Lie N, HasDerivAt (fun s : ℝ => Ψ (fun f => expSU (B f)) (L.UZ (0, (a, B)))
      (expMul (s • atLink e X) (L.UZ (0, (a, B))))) 0 0) ↔
      ∀ e, (Lib.Critical.latFam K W D.KJ D.CQ L).gradAt e (0, (a, B)) = 0 := by
  constructor
  · intro H e
    refine ext_inner_right ℝ fun X => ?_
    rw [inner_zero_left]
    exact (P.hΨ.hasDeriv hz e X).unique (H e.1 e.2 X)
  · intro H e he X
    have h1 := P.hΨ.hasDeriv hz ⟨e, he⟩ X
    rw [H, inner_zero_left] at h1
    exact h1

/-- The critical equation is the vanishing of the gradient in the variables `(A,B)`. -/
theorem crit_iff_zero (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) :
    (∀ e, ¬ L.tree e → ∀ X : Lie N, HasDerivAt (fun s : ℝ => Ψ (fun f => expSU (B f)) (L.UZ (0, (a, B)))
      (expMul (s • atLink e X) (L.UZ (0, (a, B))))) 0 0) ↔ Lib.Critical.gAB K W D L (a, B) = 0 :=
  (P.deriv_iff (P.memU ha hB)).trans (P.gradU_zero_iff ha hB)

theorem sol_spec (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    ‖P.sol B‖ ≤ r / 2 ∧ Lib.Critical.gAB K W D L (P.sol B, B) = 0 := P.rad.sol_spec hB

/-- **The critical point**: exactly `exp(a_*(B))`. -/
theorem crit_iff (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (U : Field R (SU N)) : Lib.Critical.LCrit L Ψ r (fun f => expSU (B f)) U ↔ U = L.UZ (0, (P.sol B, B)) := by
  have hr := P.hr.r_pos
  obtain ⟨s1, s2⟩ := P.sol_spec hB
  constructor
  · rintro ⟨hU, hd⟩
    obtain ⟨h1, h2⟩ := P.UZ_logF hU B
    rw [← h2] at hd
    have h3 := (P.crit_iff_zero h1 hB).1 hd
    have h4 : Lib.Critical.logF L U = P.sol B := P.rad.eq_sol hB h1 h3
    rw [← h4, h2]
  · rintro rfl
    refine ⟨⟨fun e he => L.UZ_tree _ he, fun e he => ?_⟩, (P.crit_iff_zero (by linarith) hB).2 s2⟩
    rw [Lib.Critical.UZ_zero_free L (P.sol B) B ⟨e, he⟩]
    exact ((h.exp _).trans (Lib.Critical.norm_coord_le _ _)).trans (by linarith)

/-- The size of the critical point. -/
theorem absSU_crit (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (e : Link R) : absSU (L.UZ (0, (P.sol B, B)) e) ≤ r / 2 := by
  by_cases he : L.tree e
  · rw [L.UZ_tree _ he]
    have := h.exp (0 : Lie N)
    rw [Lib.SUChart.expSU_zero', norm_zero] at this
    exact this.trans (by linarith [P.hr.r_pos])
  · rw [Lib.Critical.UZ_zero_free L (P.sol B) B ⟨e, he⟩]
    exact ((h.exp _).trans (Lib.Critical.norm_coord_le _ _)).trans (P.sol_spec hB).1

/-- The logarithm of the critical point. -/
theorem log_crit (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (e : Link R) : logSU (L.UZ (0, (P.sol B, B)) e) = L.extF (⇑(P.sol B)) e := by
  have hr := P.hr.r_pos
  have hc : r / 2 < c₁ := by linarith [P.lt_c₁, P.hr.ρB_pos, h.c₁_pos]
  by_cases he : L.tree e
  · rw [L.UZ_tree _ he, L.extF_tree _ he, ← Lib.SUChart.expSU_zero', h.log_exp (by rw [norm_zero]; exact h.c₁_pos)]
  · rw [Lib.Critical.UZ_zero_free L (P.sol B) B ⟨e, he⟩, L.extF_free _ ⟨e, he⟩]
    exact h.log_exp (((Lib.Critical.norm_coord_le _ _).trans (P.sol_spec hB).1).trans_lt hc)

theorem sol_smooth (P : Pack K W D L Sd η CG cM r ρB M Γ Ψ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P.sol (Metric.ball 0 ρB) := P.rad.smooth

end Pack

end YMFlow.M2.Proofs.CritField
