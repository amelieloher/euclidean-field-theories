module

public import YMFlow.M2.Proofs.PertStep.Tools
public import YMFlow.M2.Proofs.PertStep.Wilson
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Laplace.Laplace07
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertstep, helper: the forms `F_h` of Step 2 and their local actions

For forms `G'_{h,l}` with the properties of l.output and l.graphs (symmetric, invariant, finite norm,
gauge invariant up to every order, `G'_{h,1} = 0`), the forms `F_h = G'_h - Σ_{i<h} a^{(h-i-1)}_{i+1} F_{h-i-1}`
(`recF`) have the same properties in the weights `≤ 2q+1` (`goodF_recF`), Maxwell coefficients
`π(F_0) = π(G'_{0,2})`, `π(F_h) = a_h - a^{(0)}_h = 0` (`maxwell_recF`), and are the derivatives of local
actions (`exists_recF_actions`): by induction on `h`, `F_h` is the family of derivatives of local terms
`Φ(G'_h) - Σ a^{(h-i-1)}_{i+1} W'_{h-i-1}` (l.actions for `G'_h`), so gauge invariant up to order `2q+3-2h`
(x.gaugeobs), and l.actions applies to it.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ}

theorem goodF_recF {q : ℕ} {ν : ℝ} {Gp : ℕ → (l : ℕ) → Form N l} (r : ℕ → ℕ → ℝ)
    (hGood : ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → GoodF ν (Gp h l)) :
    ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → GoodF ν (recF Gp r h l) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hq l hl hw
    rw [recF_eq]
    exact goodF_comb (Finset.range h) (fun i => r (h - (i + 1)) (i + 1))
      (G := fun i => recF Gp r (h - (i + 1)) l) (hGood h hq l hl hw) fun i hi => by
        rw [Finset.mem_range] at hi
        exact ih _ (by omega) (by omega) l hl (by omega)

theorem maxwell_recF (hC : JetForm.PartCoup) {q : ℕ} {a : ℕ → ℝ} {Gp : ℕ → (l : ℕ) → Form N l}
    (h0 : (M2.QuadForm.formKern (Gp 0 2)).HasMaxwell 1)
    (hπ : ∀ h, 1 ≤ h → h ≤ q → (M2.QuadForm.formKern (Gp h 2)).HasMaxwell (a h)) :
    ∀ h ≤ q, (M2.QuadForm.formKern (recF Gp (coupCoeff q a) h 2)).HasMaxwell
      (if h = 0 then 1 else 0) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hq
    rw [recF_eq, Lib.Resolvent.formKern_sub, Lib.Resolvent.formKern_sum (Finset.range h) (fun i => coupCoeff q a (h - (i + 1)) (i + 1))
      (fun i => recF Gp (coupCoeff q a) (h - (i + 1)) 2)]
    have hs := Lib.Laplace.hasMaxwell_sum (Finset.range h) (fun i => coupCoeff q a (h - (i + 1)) (i + 1))
      (fun i => M2.QuadForm.formKern (recF Gp (coupCoeff q a) (h - (i + 1)) 2))
      (fun i => if h - (i + 1) = 0 then 1 else 0) (fun i hi => by
        rw [Finset.mem_range] at hi
        exact ih _ (by omega) (by omega))
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [Finset.sum_range_zero, sub_zero, if_pos rfl]
      exact h0
    · refine Lib.Laplace.hasMaxwell_congr (Lib.Laplace.hasMaxwell_sub (hπ h hpos hq) hs) ?_
      rw [if_neg (by omega), Finset.sum_eq_single (h - 1)]
      · rw [if_pos (by omega), mul_one, show h - (h - 1 + 1) = 0 by omega,
          show h - 1 + 1 = h by omega, hC.2.1 q a h hpos hq, sub_self]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega), mul_zero]
      · intro hn
        exact absurd (Finset.mem_range.2 (by omega)) hn

/-- Local actions with any constants. -/
abbrev LA (N : ℕ) : Type := Σ c : ℝ, Σ Cj : ℕ → ℝ, LocalAction N c Cj

/-- `D^lW(1) = F_{h,l}` in the weights `≤ 2q+1`. -/
def CoverGood (q : ℕ) (F : ℕ → (l : ℕ) → Form N l) (h : ℕ) (w : LA N) : Prop :=
  ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → coverForm w.2.2.a l hl = F h l

/-- The derivatives of the combination `Φ(G'_h) - Σ r W'_{h-i-1}` are `F_h`. -/
theorem cover_comb {q h : ℕ} {Gp : ℕ → (l : ℕ) → Form N l} {r : ℕ → ℕ → ℝ} {c₀ : ℝ} {C₀ : ℕ → ℝ}
    (LT : LocalTerms N c₀ C₀) (hcovG : ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l + 2 * h ≤ 2 * q + 3 →
      coverForm LT.a l hl = Gp h l)
    (ws : ℕ → LA N) (hws : ∀ i < h, CoverGood q (recF Gp r) (h - (i + 1)) (ws i)) :
    ∃ (cL : ℝ) (CL : ℕ → ℝ) (L : LocalTerms N cL CL), ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l →
      l + 2 * h ≤ 2 * q + 3 → coverForm L.a l hl = recF Gp r h l := by
  obtain ⟨cL, CL, L, hLa⟩ := exists_LT_comb (Finset.range h) (fun i => r (h - (i + 1)) (i + 1))
    (fun i => (ws i).2.2.a) (fun i _ => ⟨_, _, (ws i).2.2.toLocalTerms, rfl⟩) LT
  refine ⟨cL, CL, L, fun l hl h2 hw => ?_⟩
  rw [hLa, coverForm_comb hl _ _ (Lib.OneStep.mem_coverSub LT hl)
    (fun i _ => Lib.OneStep.mem_coverSub (ws i).2.2.toLocalTerms hl), recF_eq]
  congr 1
  · exact hcovG l hl h2 hw
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hws i hi l hl h2 (by omega)]

/-- One step of the induction: the local action `W'_h`. -/
theorem exists_step_one (hD : DerivNorm.Stmt N) (hA : Actions.Stmt N) (hPL : GaugeDiff.PartLocal N)
    {q : ℕ} {ν : ℝ} (hν : 0 < ν) {Gp : ℕ → (l : ℕ) → Form N l} (r : ℕ → ℕ → ℝ)
    (hGood : ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → GoodF ν (Gp h l))
    (hGauge : ∀ h n, 1 ≤ n → GaugeInvUpTo n (fun l => Gp h l)) (hG1 : ∀ h, Gp h 1 = 0)
    (h : ℕ) (hq : h ≤ q) (ws : ℕ → LA N) (hws : ∀ i < h, CoverGood q (recF Gp r) (h - (i + 1)) (ws i)) :
    ∃ w : LA N, CoverGood q (recF Gp r) h w := by
  obtain ⟨Φ, -, hΦ⟩ := hA (2 * q + 3 - 2 * h) (by omega)
  obtain ⟨ν', -, C, hact⟩ := hΦ ν hν
  have hgaugeGp : GaugeInvUpTo (2 * q + 3 - 2 * h) (fun l => if l = 1 then 0 else Gp h l) :=
    Lib.Misc.gaugeInvUpTo_congr (hGauge h _ (by omega)) fun l _ _ => by
      split_ifs with h1
      · subst h1
        exact hG1 h
      · rfl
  obtain ⟨⟨LT, hLT⟩, hcovG⟩ := hact (fun l => Gp h l)
    (fun l hl hn => hGood h hq l hl (by omega)) hgaugeGp
  obtain ⟨cL, CL, L, hcovL⟩ := cover_comb LT.toLocalTerms (fun l hl h2 hw => by
    show coverForm LT.a l hl = Gp h l
    rw [hLT]
    exact hcovG l hl h2 (by omega)) ws hws
  have hgaugeF : GaugeInvUpTo (2 * q + 3 - 2 * h) (fun l => if l = 1 then 0 else recF Gp r h l) := by
    refine Lib.Misc.gaugeInvUpTo_congr (hPL cL CL L _ (by omega)) fun l h1 hn => ?_
    rw [dif_pos h1]
    split_ifs with hl1
    · subst hl1
      exact Lib.OneStep.coverForm_one hD L h1
    · exact hcovL l h1 (by omega) (by omega)
  obtain ⟨⟨W', hW'⟩, hcovF⟩ := hact (fun l => recF Gp r h l)
    (fun l hl hn => goodF_recF r hGood h hq l hl (by omega)) hgaugeF
  refine ⟨⟨_, _, W'⟩, fun l hl h2 hw => ?_⟩
  show coverForm W'.a l hl = _
  rw [hW']
  exact hcovF l hl h2 (by omega)

/-- **The local actions `W'_h`**, `h ≤ q`. -/
theorem exists_recF_actions (hD : DerivNorm.Stmt N) (hA : Actions.Stmt N)
    (hPL : GaugeDiff.PartLocal N) {q : ℕ} {ν : ℝ} (hν : 0 < ν) {Gp : ℕ → (l : ℕ) → Form N l}
    (r : ℕ → ℕ → ℝ) (hGood : ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → GoodF ν (Gp h l))
    (hGauge : ∀ h n, 1 ≤ n → GaugeInvUpTo n (fun l => Gp h l)) (hG1 : ∀ h, Gp h 1 = 0) :
    ∀ h ≤ q, ∃ w : LA N, CoverGood q (recF Gp r) h w := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hq
    have hex : ∀ i, ∃ w : LA N, i < h → CoverGood q (recF Gp r) (h - (i + 1)) w := fun i => by
      by_cases hi : i < h
      · obtain ⟨w, hw⟩ := ih (h - (i + 1)) (by omega) (by omega)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨⟨1, 0, zeroLA 0 one_pos⟩, fun hi' => absurd hi' hi⟩
    choose ws hws using hex
    exact exists_step_one hD hA hPL hν r hGood hGauge hG1 h hq ws fun i hi => hws i hi

end YMFlow.M2.Proofs.PertStep
