module

public import SigmaModel.Proofs.Obs.Valid.PositiveFold
public import SigmaModel.Proofs.Obs.Valid.TorusRoot

/-! The positive plane root stays positive on square tori (L935, L1011). -/

public section

namespace SigmaModel.ObsValid

open ObsTorus ObsTorus.PeriodQuotient

private def periodMap (w : ℕ) : (ℤ × ℤ) →+ Lattice where
  toFun z := ![(w : ℤ) * z.1, (w : ℤ) * z.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]

private theorem periodMap_range (w : ℕ) (x : Lattice) :
    (Periods.square w w).proj x = 0 ↔ x ∈ Set.range (periodMap w) := by
  constructor
  · intro h
    have h₀ : ((x 0 : ℤ) : ZMod w) = 0 := congrArg Prod.fst h
    have h₁ : ((x 1 : ℤ) : ZMod w) = 0 := congrArg Prod.snd h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    exact ⟨(a,b), by ext i; fin_cases i <;> simp [periodMap, ha, hb]⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    change ((((w : ℤ) * a : ℤ) : ZMod w), (((w : ℤ) * b : ℤ) : ZMod w)) = 0
    push_cast
    simp

private theorem periodMap_injective (w : ℕ) [NeZero w] : Function.Injective (periodMap w) := by
  intro a b h
  have hw : (w : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w
  exact Prod.ext (mul_left_cancel₀ hw (congrFun h 0)) (mul_left_cancel₀ hw (congrFun h 1))

/-- The folded scalar edge root is positive on a square period. -/
theorem torus_root_nonneg {w : ℕ} [NeZero w] {ε : ℕ → EdgeCoef} {κ : Lattice → ℝ}
    {c₀ c B d R : ℝ} {i : ℕ} (hr : (ε i).IsRoot κ c₀ c B) (hc : 0 ≤ c)
    (f : Bond w → ℝ) :
    0 ≤ ∑ e : Bond w, f e * (StepGeometry.ofRoots c₀ d R ε).apply i
      (fun e' : Bond 0 => f (toTorus w e'.1, e'.2)) (liftSite e.1, e.2) := by
  let T := Periods.square w w
  let P := PeriodQuotient.sites T (periodMap w) (periodMap_range w) (periodMap_injective w)
  have hi : P.edges.Invariant P.edges (edgeKer (ε i)) := by
    intro a e f
    change ε i ((periodMap w a + f.1) - (periodMap w a + e.1)) e.2 f.2 =
      ε i (f.1 - e.1) e.2 f.2
    rw [add_sub_add_left_eq_sub]
  have ha := SpinRough.root_abs hr hc
  have h := fold_quad_nonneg P.edges (edgeKer (ε i)) hi ha.row hr.nonneg f
  simp_rw [mul_assoc, ← Finset.mul_sum] at h
  change 0 ≤ ∑ e, f e *
    (∑ j, (coarseSites T).edges.fold (coarseSites T).edges (edgeKer (ε i)) e j * f j) at h
  dsimp [T] at h
  simpa only [torus_root_action (d := d) (R := R) hr hc] using h

end SigmaModel.ObsValid
