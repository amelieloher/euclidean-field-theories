module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Uniq
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.CritCoeff.Lat.Main
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Critical.XS1

/-!
# The conclusions on a lattice, for a coarse field `V` with `|V_f| ≤ r'`, `4r' ≤ ρB`
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {G cM r ρB : ℝ} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem coarse (P : Pack K W D L Sd G cM r ρB Γ Ψ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {V : Field Rc (SU N)} (hV : ∀ f, absSU (V f) ≤ r') :
    ‖Lib.Critical.logC V‖ < ρB ∧ (fun f => expSU (Lib.Critical.logC V f)) = V := by
  have h1 := P.hr.ρB_pos
  have h2 := P.lt_c₁
  have h3 := P.hr.r_pos
  have h4 := h.c₁_pos
  obtain ⟨a1, a2, -⟩ := Lib.Critical.logC_spec h hr0 (by linarith) hV
  exact ⟨a1.trans_lt (by linarith), a2⟩

theorem crit_iff' (P : Pack K W D L Sd G cM r ρB Γ Ψ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {V : Field Rc (SU N)} (hV : ∀ f, absSU (V f) ≤ r') (U : Field R (SU N)) :
    Lib.Critical.LCrit L Ψ r V U ↔ U = L.UZ (P.zs (Lib.Critical.logC V)) := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have h3 := P.crit_iff h1 U
  rw [h2] at h3
  exact h3

/-- The second derivative in the region is at least `c_M/2`. -/
theorem region_form (P : Pack K W D L Sd G cM r ρB Γ Ψ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {V : Field Rc (SU N)} (hV : ∀ f, absSU (V f) ≤ r') {U : Field R (SU N)}
    (hU : (∀ e, L.tree e → U e = 1) ∧ ∀ e, ¬ L.tree e → absSU (U e) ≤ r) (s : Finset (L.FL N)) (x : L.FL N → ℝ) :
    cM / 2 * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ p' ∈ s, x p * Lib.Critical.lcH L Ψ V U p p' * x p' := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  obtain ⟨h3, h4⟩ := P.UZ_logF hU (Lib.Critical.logC V)
  have h5 : ∀ p p', Lib.Critical.lcH L Ψ V U p p' = P.Hker (0, (Lib.Critical.logF L U, Lib.Critical.logC V)) p p' := fun p p' => by
    rw [← P.critHess h3 h1 p p', h4, h2]
    rfl
  simp only [h5]
  refine P.form_lower ?_ s x
  have e1 : ‖((0, (Lib.Critical.logF L U, Lib.Critical.logC V)) : L.ZP N)‖ = ‖(Lib.Critical.logF L U, Lib.Critical.logC V)‖ := Lib.Critical.norm_embU _
  rw [e1]
  exact P.norm_pair h3 h1

/-- The same in the coordinates `exp(A)`. -/
theorem exp_form (P : Pack K W D L Sd G cM r ρB Γ Ψ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {V : Field Rc (SU N)} (hV : ∀ f, absSU (V f) ≤ r') {A₀ : Field R (Lie N)}
    (h0 : ∀ e, L.tree e → A₀ e = 0) (hA : ∀ e, ‖A₀ e‖ ≤ 2 * r) (s : Finset (L.FL N)) (x : L.FL N → ℝ) :
    cM / 2 * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ p' ∈ s, x p * Lib.Critical.leH L Ψ V A₀ p p' * x p' := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  set a : Lib.Critical.FE L.Fr (Lie N) := Lib.Resolvent.lpOf fun e => A₀ e.1
  have hb : ∀ e : L.Fr, ‖A₀ e.1‖ ≤ 2 * r := fun e => hA e.1
  have h3 : ‖a‖ ≤ 2 * r := Lib.Resolvent.norm_lpOf_le (by linarith [P.hr.r_pos]) hb
  have h4 : L.extF (⇑a) = A₀ := Lib.Critical.extF_lpOf_of_tree h0 hb
  have h5 : ∀ p p', Lib.Critical.leH L Ψ V A₀ p p' = P.Hker (a, (0, Lib.Critical.logC V)) p p' := fun p p' => by
    rw [← P.expHess h3 h1 p p', h4, h2]
    rfl
  simp only [h5]
  refine P.form_lower ?_ s x
  have e1 : ‖((a, (0, Lib.Critical.logC V)) : L.ZP N)‖ = ‖(a, Lib.Critical.logC V)‖ := by
    simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg (Lib.Critical.logC V))]
  rw [e1]
  exact P.norm_pair h3 h1

/-- At the critical point for `V = exp(B)` the second derivative is `Hker`. -/
theorem hess_at (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (p p' : L.FL N) : Lib.Critical.lcH L Ψ (fun f => expSU (B f)) (L.UZ (P.zs B)) p p' = P.Hker (P.zs B) p p' :=
  P.critHess ((P.sol_spec hB).1.trans (by linarith [P.hr.r_pos])) hB p p'

end Pack

end YMFlow.M2.Proofs.CritCoeff
