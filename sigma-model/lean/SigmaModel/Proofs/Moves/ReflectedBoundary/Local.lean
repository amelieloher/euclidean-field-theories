module

public import SigmaModel.Proofs.Moves.ReflectedBoundary.Read

/-!
# Localization of the signed clamping increment (P2:L1226–1239)
-/

@[expose] public section

namespace SigmaModel.CompactBoundary

open Compact CompactLocalCentres Bg.PathGeometry

noncomputable section

variable {R n m k W : ℕ} [NeZero R]

structure EnergyBounds (G : Config (Site R R) n → ℝ) (τ C c agr : ℝ) (s₀ : ℕ) : Prop where
  reg : IsRegularEnergy τ C c G
  matched : IncrementMatch true τ C agr s₀ G G
  τpos : 0 < τ
  τlt : τ < 1
  Cpos : 0 < C
  apos : 0 < agr

structure BoundaryRead (τ : ℝ) (R n m k W : ℕ) [NeZero R] where
  A : Fin 2 → AxisClamp R m k W
  still : (A 0).e = (A 0).d ∨ (A 1).e = (A 1).d
  τpos : 0 < τ
  q : Config (Site R R) n
  q' : Config (Site R R) n
  chart : q ∈ Compact.chart (τ / 8)
  chart' : q' ∈ Compact.chart (τ / 8)
  agree : ∀ z ∉ ball ((A 0).x, (A 1).x) k, q z = q' z

def BoundaryRead.step {τ : ℝ} (P : BoundaryRead τ R n m k W)
    (F : Fin 2 → Bool) (prime : Bool) : ShortStep τ R n :=
  if prime then pullStep P.A P.still F P.τpos P.q' P.chart'
  else pullStep P.A P.still F P.τpos P.q P.chart

def changeDensity {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : BoundaryRead τ R n m k W) (F : Fin 2 → Bool) (z : Site R R) : ℝ :=
  density G (P.step F true) z - density G (P.step F false) z

def both : Fin 2 → Bool := fun _ => true
def neither : Fin 2 → Bool := fun _ => false
def only (j : Fin 2) : Fin 2 → Bool := fun i => decide (i = j)
def other (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

def outside {τ : ℝ} (P : BoundaryRead τ R n m k W) (j : Fin 2) (z : Site R R) : ℝ :=
  if axis z j ∈ (P.A j).interval then 0 else 1

def localPart {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : BoundaryRead τ R n m k W) (z : Site R R) : ℝ :=
  changeDensity G P both z - outside P 0 z * changeDensity G P (only 1) z -
    outside P 1 z * changeDensity G P (only 0) z

def errorBudget (C agr : ℝ) (s₀ s : ℕ) : ℝ :=
  2 * C * Real.exp (agr * s₀) * Real.exp (-agr * s)

variable {G : Config (Site R R) n → ℝ} {τ C c agr : ℝ} {s₀ : ℕ}
    (H : EnergyBounds G τ C c agr s₀) (P : BoundaryRead τ R n m k W)

include H

theorem density_change_bound (F : Fin 2 → Bool) (z : Site R R) :
    |changeDensity G P F z| ≤ 2 * C := by
  have h₁ := abs_le.mp (density_bound G H.reg H.τpos H.τlt H.Cpos.le (P.step F true) z)
  have h₂ := abs_le.mp (density_bound G H.reg H.τpos H.τlt H.Cpos.le (P.step F false) z)
  exact abs_le.mpr ⟨by unfold changeDensity; linarith, by unfold changeDensity; linarith⟩

theorem density_change_neither (z : Site R R) : changeDensity G P neither z = 0 := by
  have h (prime : Bool) : density G (P.step neither prime) z = 0 := by
    apply density_constant H.reg H.τpos (P.step neither prime)
      ((P.step neither prime).old z) ((P.step neither prime).new z)
    · intro y; cases prime <;> rfl
    · intro y; cases prime <;> rfl
  simp [changeDensity, h]

theorem local_change_compare (F F' : Fin 2 → Bool) (z : Site R R) (s : ℕ)
    (h : ∀ y, siteDist y z ≤ s → ∀ t, readSite P.A F t y = readSite P.A F' t y) :
    |changeDensity G P F z - changeDensity G P F' z| ≤ 2 * errorBudget C agr s₀ s := by
  have hb (prime : Bool) :
      |density G (P.step F prime) z - density G (P.step F' prime) z| ≤
        errorBudget C agr s₀ s := by
    apply density_local H.reg H.matched H.τpos H.τlt H.Cpos.le H.apos.le
    intro y hy
    cases prime <;> simp only [BoundaryRead.step, Bool.false_eq_true, ite_false,
      ite_true, pullStep, Function.comp_apply] <;> rw [h y hy false, h y hy true] <;> simp
  have h₁ := abs_le.mp (hb true)
  have h₂ := abs_le.mp (hb false)
  exact abs_le.mpr ⟨by unfold changeDensity; linarith, by unfold changeDensity; linarith⟩

theorem local_change_agree (F : Fin 2 → Bool) (z : Site R R) (s : ℕ)
    (h : ∀ y, siteDist y z ≤ s → ∀ t,
      readSite P.A F t y ∉ ball ((P.A 0).x, (P.A 1).x) k) :
    |changeDensity G P F z| ≤ errorBudget C agr s₀ s := by
  apply density_local H.reg H.matched H.τpos H.τlt H.Cpos.le H.apos.le
  intro y hy
  simp only [BoundaryRead.step, Bool.false_eq_true, ite_false, ite_true, pullStep,
    Function.comp_apply]
  exact ⟨(P.agree _ (h y hy false)).symm, (P.agree _ (h y hy true)).symm⟩

omit H [NeZero R] in
private theorem axis_dist_le (y z : Site R R) (j : Fin 2) (s : ℕ) (h : siteDist y z ≤ s) :
    (axis y j - axis z j).valMinAbs.natAbs ≤ s := by
  fin_cases j <;> simp [siteDist] at h ⊢ <;> omega

theorem outside_compare (F F' : Fin 2 → Bool) (z : Site R R) (s : ℕ) (j : Fin 2)
    (hj : ∀ i, i ≠ j → F i = F' i)
    (hz : axis z j ∉ (P.A j).interval)
    (hfar : ∀ i ∈ (P.A j).marks, s < (i - axis z j).valMinAbs.natAbs) :
    |changeDensity G P F z - changeDensity G P F' z| ≤ 2 * errorBudget C agr s₀ s := by
  apply local_change_compare H P F F' z s
  intro y hy t
  have hside := (P.A j).near_side (axis z j) (axis y j) s hfar (axis_dist_le y z j s hy)
  have hout := hside.not.mpr hz
  have he (i : Fin 2) : axis (readSite P.A F t y) i = axis (readSite P.A F' t y) i := by
    rw [axis_readSite, axis_readSite]
    by_cases hi : i = j
    · subst i
      cases hF : F j <;> cases hF' : F' j
      · rfl
      · exact ((P.A j).read_outside t _ hout).symm
      · exact (P.A j).read_outside t _ hout
      · rfl
    · rw [hj i hi]
  exact Prod.ext (he 0) (he 1)

theorem inside_agree (F : Fin 2 → Bool) (z : Site R R) (s : ℕ) (j : Fin 2)
    (hF : F j = true)
    (hz : axis z j ∈ (P.A j).interval)
    (hfar : ∀ i ∈ (P.A j).marks, s < (i - axis z j).valMinAbs.natAbs) :
    |changeDensity G P F z| ≤ errorBudget C agr s₀ s := by
  apply local_change_agree H P F z s
  intro y hy t hball
  have hd := axis_dist_le y z j s hy
  have hi := ((P.A j).near_side (axis z j) (axis y j) s hfar hd).mpr hz
  have hnot : axis y j ∉ (P.A j).marks := fun h => (not_lt_of_ge hd) (hfar _ h)
  have hav := (P.A j).read_avoids t (axis y j) hi hnot
  have h := ball_coord_dist _ _ k hball
  have h' : (axis (readSite P.A F t y) j - (P.A j).x).valMinAbs.natAbs ≤ k := by
    fin_cases j
    · exact h.1
    · exact h.2
  rw [axis_readSite, hF] at h'
  omega

theorem only_small (j : Fin 2) (z : Site R R) (s : ℕ)
    (hfar : ∀ i ∈ (P.A j).marks, s < (i - axis z j).valMinAbs.natAbs) :
    |changeDensity G P (only j) z| ≤ 2 * errorBudget C agr s₀ s := by
  by_cases h : axis z j ∈ (P.A j).interval
  · have hb := inside_agree H P (only j) z s j (by simp [only]) h hfar
    have hC := H.Cpos
    have hb' : 0 ≤ errorBudget C agr s₀ s := by unfold errorBudget; positivity
    linarith
  · have hb := outside_compare H P (only j) neither z s j
      (fun i hi => by simp [only, neither, hi]) h hfar
    simpa [density_change_neither H P] using hb

theorem localPart_bound (z : Site R R) : |localPart G P z| ≤ 6 * C := by
  have h₀ := abs_le.mp (density_change_bound H P both z)
  have h₁ := abs_le.mp (density_change_bound H P (only 0) z)
  have h₂ := abs_le.mp (density_change_bound H P (only 1) z)
  unfold localPart outside
  split <;> split <;> simp only [zero_mul, one_mul, sub_zero] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem localPart_small (j : Fin 2) (z : Site R R) (s : ℕ)
    (hfar : ∀ i ∈ (P.A j).marks, s < (i - axis z j).valMinAbs.natAbs) :
    |localPart G P z| ≤ 4 * errorBudget C agr s₀ s := by
  by_cases h : axis z j ∈ (P.A j).interval
  · have h₀ := abs_le.mp (inside_agree H P both z s j rfl h hfar)
    have h₁ := abs_le.mp (inside_agree H P (only j) z s j (by simp [only]) h hfar)
    have hC := H.Cpos
    have hb : 0 ≤ errorBudget C agr s₀ s := by unfold errorBudget; positivity
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [localPart, outside, h, ite_true, zero_mul, sub_zero]
      split <;> simp only [zero_mul, one_mul, sub_zero] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [localPart, outside, h, ite_true, zero_mul, sub_zero]
      split <;> simp only [zero_mul, one_mul, sub_zero] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h₀ := abs_le.mp (outside_compare H P both (only (other j)) z s j
      (fun i hi => by fin_cases i <;> fin_cases j <;> simp_all [both, only, other]) h hfar)
    have h₁ := outside_compare H P (only j) neither z s j
      (fun i hi => by simp [only, neither, hi]) h hfar
    rw [density_change_neither H P, sub_zero] at h₁
    have h₁' := abs_le.mp h₁
    have hC := H.Cpos
    have hb : 0 ≤ errorBudget C agr s₀ s := by unfold errorBudget; positivity
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp [other] at h₀
      simp only [localPart, outside, h, ite_false, one_mul]
      split <;> simp only [zero_mul, one_mul, sub_zero] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [other] at h₀
      simp only [localPart, outside, h, ite_false, one_mul]
      split <;> simp only [zero_mul, one_mul, sub_zero] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end SigmaModel.CompactBoundary
