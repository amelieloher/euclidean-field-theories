module

public import SigmaModel.Proofs.Moves.ReflectedBoundary.Local

/-!
# Centring the one-coordinate contributions (P2:L1235–1239)
-/

@[expose] public section

namespace SigmaModel.CompactBoundary

open Compact CompactLocalCentres

noncomputable section

variable {R n m k W : ℕ} [NeZero R]

def midSite (z : Site R R) (j : Fin 2) : Site R R :=
  if j = 0 then ((R / 2 : ℕ), z.2) else (z.1, (R / 2 : ℕ))

omit [NeZero R] in
theorem midSite_same (z : Site R R) (j i : Fin 2) (h : i ≠ j) :
    axis (midSite z j) i = axis z i := by
  fin_cases j <;> fin_cases i <;> simp_all [midSite]

omit [NeZero R] in
theorem midSite_val (z : Site R R) (j : Fin 2) (hR : 0 < R) :
    (axis (midSite z j) j).val = R / 2 := by
  have h := ZMod.val_natCast_of_lt (n := R) (by omega : R / 2 < R)
  fin_cases j <;> simpa [midSite] using h

def centeredChange {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : BoundaryRead τ R n m k W) (j : Fin 2) (z : Site R R) : ℝ :=
  changeDensity G P (only (other j)) z -
    changeDensity G P (only (other j)) (midSite z j)

variable {G : Config (Site R R) n → ℝ} {τ C c agr : ℝ} {s₀ : ℕ}
    (H : EnergyBounds G τ C c agr s₀) (P : BoundaryRead τ R n m k W)

include H

theorem centeredChange_bound (j : Fin 2) (z : Site R R) :
    |centeredChange G P j z| ≤ 4 * C := by
  have h₀ := abs_le.mp (density_change_bound H P (only (other j)) z)
  have h₁ := abs_le.mp (density_change_bound H P (only (other j)) (midSite z j))
  exact abs_le.mpr ⟨by unfold centeredChange; linarith, by unfold centeredChange; linarith⟩

theorem centeredChange_other_small (j : Fin 2) (z : Site R R) (s : ℕ)
    (hfar : ∀ i ∈ (P.A (other j)).marks,
      s < (i - axis z (other j)).valMinAbs.natAbs) :
    |centeredChange G P j z| ≤ 4 * errorBudget C agr s₀ s := by
  have hother : other j ≠ j := by fin_cases j <;> decide
  have hfar' : ∀ i ∈ (P.A (other j)).marks,
      s < (i - axis (midSite z j) (other j)).valMinAbs.natAbs := by
    rw [midSite_same z j (other j) hother]
    exact hfar
  have h₀ := abs_le.mp (only_small H P (other j) z s hfar)
  have h₁ := abs_le.mp (only_small H P (other j) (midSite z j) s hfar')
  exact abs_le.mpr ⟨by unfold centeredChange; linarith, by unfold centeredChange; linarith⟩

theorem centeredChange_cut_small (j : Fin 2) (z : Site R R) (s : ℕ)
    (hR : 4 * s < R)
    (hlo : s + 1 ≤ (axis z j).val) (hhi : (axis z j).val + s + 2 ≤ R)
    (hmidlo : s + 1 ≤ R / 2) (hmidhi : R / 2 + s + 2 ≤ R) :
    |centeredChange G P j z| ≤ 2 * errorBudget C agr s₀ s := by
  let y := midSite z j
  have hm (i : Fin 2) : (1 : ℤ) ≠ 1 ∨ axis z i ≠ axis y i →
      s + 1 ≤ (axis z i).val ∧ (axis z i).val + s + 2 ≤ R ∧
      s + 1 ≤ (axis y i).val ∧ (axis y i).val + s + 2 ≤ R := by
    intro hi
    have he : i = j := by
      by_contra h
      exact hi.elim (fun hn => hn rfl) (fun hn => hn (midSite_same z j i h).symm)
    subst i
    rw [midSite_val z j (by omega)]
    exact ⟨hlo, hhi, hmidlo, hmidhi⟩
  let M := samePatchMatch z y (fun _ => 1) (fun _ => Or.inl rfl) s hR hm
  have hcoord (w : neighbourhood ({z} : Finset (Site R R)) s) (i : Fin 2) (hi : i ≠ j) :
      axis (M.equiv w : Site R R) i = axis w i := by
    change axis (patchTransport z y (fun _ => 1) w) i = axis w i
    rw [patchTransport_axis, one_mul, midSite_same z j i hi, centered_axis,
      ZMod.coe_valMinAbs, axis_sub]
    abel
  have hmap (w : neighbourhood ({z} : Finset (Site R R)) s) (t : Bool) :
      readSite P.A (only (other j)) t w =
        readSite P.A (only (other j)) t (M.equiv w) := by
    have he (i : Fin 2) : axis (readSite P.A (only (other j)) t w) i =
        axis (readSite P.A (only (other j)) t (M.equiv w)) i := by
      rw [axis_readSite, axis_readSite]
      by_cases hi : i = j
      · subst i
        have hf : only (other j) j = false := by fin_cases j <;> decide
        rw [hf]
        rfl
      · rw [hcoord w i hi]
    exact Prod.ext (he 0) (he 1)
  have hb (prime : Bool) :
      |density G (P.step (only (other j)) prime) z -
        density G (P.step (only (other j)) prime) y| ≤ errorBudget C agr s₀ s := by
    apply density_match H.reg H.matched H.τpos H.τlt H.Cpos.le H.apos.le
      _ _ z y M rfl (fun _ => rfl)
    · intro w
      cases prime <;> simp only [BoundaryRead.step, Bool.false_eq_true, ite_false,
        ite_true, pullStep, Function.comp_apply] <;> rw [hmap w false]
    · intro w
      cases prime <;> simp only [BoundaryRead.step, Bool.false_eq_true, ite_false,
        ite_true, pullStep, Function.comp_apply] <;> rw [hmap w true]
  have h₀ := abs_le.mp (hb true)
  have h₁ := abs_le.mp (hb false)
  exact abs_le.mpr ⟨by unfold centeredChange changeDensity; linarith,
    by unfold centeredChange changeDensity; linarith⟩

end

end SigmaModel.CompactBoundary
