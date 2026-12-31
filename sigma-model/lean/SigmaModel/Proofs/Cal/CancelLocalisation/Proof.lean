module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Statements.Stiff.Inverse
import SigmaModel.Proofs.Cal.CancelLocalisation.Large
import SigmaModel.Proofs.Cal.CancelLocalisation.Sources
import SigmaModel.Proofs.Stiff.Inverse.Proof

/-!
# The localised tests are close to the true ones on good patches, P2:L4908–4928

`CalCancelLocalisation.Stmt`, from the conditional inverse estimate. Over one level the error
grows by at most `C₁ b^(-M)`: the retraction costs the locality of the true test, the history
undo and the large residuals are exponentially rare on a patch, and at the first level the
pinned law agrees with the residual law on the patch.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

namespace CalCancelLocalisation

/-- Along the lag the stiffness changes by a bounded amount at each level. -/
theorem stiffness_drift {s : Schedule} {hs : s.Valid} {D : Chain s hs} {C C₁ c ρ : ℝ}
    (hclock : D.ClockBounds C C₁ c ρ) (hH : 1 ≤ s.H) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (i₀ : ℕ) : ∀ k, i₀ ≤ k → k ≤ s.J →
      |D.b k - D.b i₀| ≤ (2*|stiffGamma s.n s.L| + 3*|C|)*((k : ℝ) - i₀) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hkJ
    have h1 := ih (by omega)
    have h2 := hclock.2.2.2.1 ⟨k, by omega⟩
    change |D.b (k+1) - D.b k + stiffGamma s.n s.L + stiffGamma s.n s.L / (2*Real.pi*D.b k)| ≤
      C * (ρ^k + (D.b k)^(-(3/2 : ℝ)) + Real.exp (-c*s.sideAt true (k+1))) at h2
    have hb : 1 ≤ D.b k := hH.trans (hclock.2.2.1 k (by omega))
    set γ := stiffGamma s.n s.L
    set x := ρ^k + (D.b k)^(-(3/2 : ℝ)) + Real.exp (-c*s.sideAt true (k+1)) with hx
    have hx0 : 0 ≤ x := by
      have : 0 ≤ D.b k := by linarith
      positivity
    have hx3 : x ≤ 3 := by
      have a1 : ρ^k ≤ 1 := pow_le_one₀ hρ hρ1
      have a2 : (D.b k)^(-(3/2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
      have a3 : Real.exp (-c*s.sideAt true (k+1)) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        have := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (s.sideAt true (k+1)))
        linarith
      rw [hx]
      linarith
    have h3 : C*x ≤ 3*|C| := by
      have := mul_le_mul (le_abs_self C) hx3 hx0 (abs_nonneg C)
      linarith
    have h4 : |γ / (2*Real.pi*D.b k)| ≤ |γ| := by
      have h5 : 1 ≤ 2*Real.pi*D.b k := by
        have := Real.pi_gt_three
        nlinarith
      rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos h5)]
      exact div_le_self (abs_nonneg _) h5
    have h6 : |D.b (k+1) - D.b k| ≤ 2*|γ| + 3*|C| := by
      rw [abs_le]
      obtain ⟨a1, a2⟩ := abs_le.1 (h2.trans h3)
      obtain ⟨c1, c2⟩ := abs_le.1 h4
      have d1 := le_abs_self γ
      have d2 := neg_abs_le γ
      constructor <;> linarith
    have h7 := abs_sub_le (D.b (k+1)) (D.b k) (D.b i₀)
    push_cast
    linarith

/-- The stiffness stays within a factor two of its value at the start of the lag. -/
theorem stiffness_window {r : Rules} (hr : r.Valid) {s : Schedule} {hs : s.Valid}
    {D : Chain s hs} (hD : r.ChainInput D) (hH : 1 ≤ s.H) {i₀ : ℕ} {N : ℕ}
    (hN : (2*|stiffGamma r.n r.L| + 3*|r.CL|) * ((N : ℝ) + 1) ≤ D.b i₀/2) {k : ℕ}
    (hk : i₀ ≤ k) (hkN : k ≤ i₀ + N) (hkJ : k ≤ s.J) :
    D.b i₀/2 ≤ D.b k ∧ D.b k ≤ 2*D.b i₀ := by
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hD.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hcρ, hρ0, hρ1, -⟩ := hr
  have h1 := stiffness_drift hclock hH hρ0.le hρ1.le hcρ.le i₀ k hk hkJ
  rw [show s.n = r.n from hD.1, show s.L = r.L from hD.2.1] at h1
  have h2 : (k : ℝ) - i₀ ≤ (N : ℝ) + 1 := by
    have h3 : (k : ℝ) ≤ i₀ + (N : ℝ) := by exact_mod_cast hkN
    linarith
  obtain ⟨a1, a2⟩ := abs_le.1 (h1.trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hN))
  constructor <;> linarith

/-- An error which grows by at most `E` at each level is at most the number of levels times
`E`. -/
theorem grow_along {J i₀ i₁ : ℕ} {E first : ℝ} (hE : 0 ≤ E) (hfirst : 0 ≤ first)
    (Q : Fin (J+1) → ℝ → Prop) (mono : ∀ i a b, a ≤ b → Q i a → Q i b)
    (step : ∀ j : Fin J, i₀ ≤ j.val → j.val+1 ≤ i₁ → ∀ a : ℝ, 0 ≤ a →
      (i₀ < j.val → Q j.castSucc a) → (j.val = i₀ → first ≤ a) → Q j.succ (a + E - first)) :
    ∀ i : Fin (J+1), i₀ < i.val → i.val ≤ i₁ → Q i (((i.val - i₀ : ℕ) : ℝ)*E) := by
  have claim : ∀ n : ℕ, ∀ i : Fin (J+1), i.val = i₀+n+1 → i.val ≤ i₁ → Q i (((n : ℝ)+1)*E) := by
    intro n
    induction n with
    | zero =>
      intro i hin hi1
      obtain ⟨j, rfl⟩ : ∃ j : Fin J, i = j.succ :=
        ⟨⟨i.val-1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [Fin.val_succ] at hin hi1
      have h := step j (by omega) hi1 first hfirst (fun h => by omega) fun _ => le_rfl
      refine mono _ _ _ ?_ h
      rw [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ n ih =>
      intro i hin hi1
      obtain ⟨j, rfl⟩ : ∃ j : Fin J, i = j.succ :=
        ⟨⟨i.val-1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [Fin.val_succ] at hin hi1
      have h := step j (by omega) hi1 (((n : ℝ)+1)*E) (by positivity)
        (fun _ => ih j.castSucc (by rw [Fin.val_castSucc]; omega)
          (by rw [Fin.val_castSucc]; omega)) (fun h => by omega)
      refine mono _ _ _ ?_ h
      push_cast
      linarith
  intro i hi0 hi1
  have h := claim (i.val - i₀ - 1) i (by omega) hi1
  have hcast : ((i.val - i₀ - 1 : ℕ) : ℝ) + 1 = ((i.val - i₀ : ℕ) : ℝ) := by
    exact_mod_cast (show i.val - i₀ - 1 + 1 = i.val - i₀ by omega)
  rwa [hcast] at h

end CalCancelLocalisation

open CalCancelLocalisation

/-- **The localised tests are close to the true ones on good patches** (P2:L4908–4928), from
the conditional inverse estimate. -/
theorem CalCancelLocalisation.proof_of (inv : ConditionalInverse.Stmt) :
    CalCancelLocalisation.Stmt := by
  unfold CalCancelLocalisation.Stmt
  refine Cal.forLargeRules_mono ?_ (sources inv)
  intro r hr ⟨CT, cT, δ₀, Ce, ce, Bh, ch, bh, H₀, hCT, hcT, hδ₀, hCe, hce, hBh, hch, hH₀, src⟩
  refine ⟨H₀, hH₀, ?_⟩
  intro l B C c P hB hC hc χ M Dlag hM hDl
  have htv : r.t.Valid := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := htv.2.2.2.2.1
  have hεt : 0 < r.t.ε := htv.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨max ((M+P)/c) (5*(M+2)/ce), lt_max_of_lt_left (by positivity), fun Dpatch hDp => ?_⟩
  have hD0 : 0 < Dpatch :=
    lt_of_lt_of_le (lt_max_of_lt_left (by positivity : 0 < (M+P)/c)) hDp
  have hD1 : M + P ≤ c*Dpatch := by
    have := (div_le_iff₀ hc).1 ((le_max_left _ _).trans hDp)
    linarith
  have hD2 : M + 2 ≤ ce*Dpatch/5 := by
    have := (div_le_iff₀ hce).1 ((le_max_right _ _).trans hDp)
    linarith
  obtain ⟨b₀, hb₀, hlarge⟩ := large_bounds (min r.t.ε (r.t.τ/2)) δ₀ CT cT bh c ch ce
    (2*|stiffGamma r.n r.L| + 3*|r.CL|) M Dpatch Dlag P (lt_min hεt (by positivity)) hδ₀ hcT
    hc hch hce (by positivity) hD0 hDl hD1 hD2
  set rest := 4*B*Ce*Real.exp ce + 2*B*(Bh+CT) with hrest
  have hrest0 : 0 ≤ rest := by positivity
  refine ⟨2*C + rest, b₀, by positivity, hb₀, ?_⟩
  intro s hs D hH E hE i₀ i₁ _ b m ε hb hlag mode child F hF hT S hgeo hrec hreg
  obtain ⟨hm40, hκ, hδ, hCTε, hbh2, hb1, hlagK, hloc, hundo, htail, hpinb⟩ := hlarge b hb
  change 40 ≤ m at hm40
  change 3*ε ≤ min r.t.ε (r.t.τ/2) at hκ
  change ε ≤ δ₀ at hδ
  change CT*ε^2 ≤ 1/16 at hCTε
  change b^P * Real.exp (-c*m) ≤ b^(-M) at hloc
  have hb0 : 0 < b := by linarith
  have hε : 0 < ε := Real.rpow_pos_of_pos hb0 _
  have hD : r.ChainInput D := hE.1
  have hbM : 0 ≤ b^(-M) := Real.rpow_nonneg hb0.le _
  have hloc' : C*(D.b i₀.val)^P*Real.exp (-c*m) ≤ C*b^(-M) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hloc hC.le
  let Q : Fin (s.J+1) → ℝ → Prop := fun i a => ∀ y V, V ∈ levelSupport D r.t true i →
    cancelGood i y m ε V → ‖S.f i y V - F i y V‖ ≤ a
  have main := grow_along (J := s.J) (i₀ := i₀.val) (i₁ := i₁.val)
    (E := (2*C + rest)*b^(-M)) (first := C*b^(-M)) (mul_nonneg (by positivity) hbM)
    (mul_nonneg hC.le hbM) Q (fun i a a' haa h y V hV hg => (h y V hV hg).trans haa)
    (fun j hj0 hj1 a ha hprev hfirst y V hV hgood => ?_)
  · intro i hi0 hi1 x V hV hgood
    refine (main i hi0 hi1 x V hV hgood).trans_eq ?_
    ring
  have hwin := stiffness_window hr hD (hH₀.trans hH) (i₀ := i₀.val)
    (N := ⌈Dlag*logScale b+logScale b^2⌉₊) hlagK (k := j.val) hj0 (by omega) (by omega)
  change b/2 ≤ D.b j.val ∧ D.b j.val ≤ 2*b at hwin
  obtain ⟨hg, hL, hsrc⟩ := src s hs D hH hD E hE j (hbh2.trans hwin.1)
  obtain ⟨facts, hpin⟩ := hsrc m ε hm40 hε hδ
  have hbj : 0 ≤ D.b j.val := by linarith [hwin.1]
  have hstep := step hr hD hF hT hgeo hrec hreg hε hκ hB j hj0 hj1 hg hL (CT := CT) (a := a)
    (e := Ce*D.b j.val*(2*(m : ℝ)+1)^2*Real.exp (-ce*((m/5 : ℕ) : ℝ)))
    (by positivity) (by positivity) hCTε ha (by positivity) facts
    (fun hj => by
      have hlt : i₀ < j.castSucc := lt_of_le_of_ne hj0 (Ne.symm hj)
      exact ⟨hlt, fun x u hu hg => hprev hlt x u hu hg⟩)
    (fun hj => ⟨hloc'.trans (hfirst (by rw [← hj, Fin.val_castSucc])),
      fun V hV y x hx G N hG hN hGb hGl => hpin V hV y x hx l G N hG hN hGb hGl⟩)
    y V hV hgood
  have herr := error_sum (bj := D.b j.val) (B := B) hb0 hCT.le hcT.le hBh.le hch.le hCe.le
    hB.le hwin.1 hwin.2 hundo htail hpinb
  change _ ≤ rest*b^(-M) at herr
  change _ ≤ a + _ - _
  linear_combination hstep + hloc' + herr

/-- **The localised tests are close to the true ones on good patches**, P2:L4908–4928. -/
theorem CalCancelLocalisation.proof : CalCancelLocalisation.Stmt :=
  CalCancelLocalisation.proof_of ConditionalInverse.proof

end SigmaModel
