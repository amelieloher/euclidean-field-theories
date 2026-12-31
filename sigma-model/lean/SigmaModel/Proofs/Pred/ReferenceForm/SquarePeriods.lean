module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Proofs.Obs.Valid.PositiveFold
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Lift.Chart.Fourier
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-!
# Square period fibres for the reference form (P2:L2384–2404)

The period map is adapted from this repository's
`SigmaModel/Proofs/Obs/Valid/RootPositivity.lean`.
-/

public section

open SigmaModel.Pred
open SigmaModel.ObsTorus

namespace SigmaModel.PredReference

/-- The rank-two square period group. -/
@[expose] def squarePeriodMap (w : ℕ) : (ℤ × ℤ) →+ Lattice where
  toFun z := ![(w : ℤ) * z.1, (w : ℤ) * z.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]

theorem squarePeriodMap_range (w : ℕ) (x : Lattice) :
    (Periods.square w w).proj x = 0 ↔ x ∈ Set.range (squarePeriodMap w) := by
  constructor
  · intro h
    have h₀ : ((x 0 : ℤ) : ZMod w) = 0 := congrArg Prod.fst h
    have h₁ : ((x 1 : ℤ) : ZMod w) = 0 := congrArg Prod.snd h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    exact ⟨(a,b), by ext i; fin_cases i <;> simp [squarePeriodMap, ha, hb]⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    change ((((w : ℤ) * a : ℤ) : ZMod w), (((w : ℤ) * b : ℤ) : ZMod w)) = 0
    push_cast
    simp

theorem squarePeriodMap_injective (w : ℕ) [NeZero w] :
    Function.Injective (squarePeriodMap w) := by
  intro a b h
  have hw : (w : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w
  exact Prod.ext (mul_left_cancel₀ hw (congrFun h 0)) (mul_left_cancel₀ hw (congrFun h 1))

/-- The square quotient with centred representatives and integer period shifts. -/
@[expose] def squareQuotient (w : ℕ) [NeZero w] : PeriodQuotient (ℤ × ℤ) Lattice (Site w w) :=
  PeriodQuotient.sites (Periods.square w w) (squarePeriodMap w)
    (squarePeriodMap_range w) (squarePeriodMap_injective w)

/-- The projection fibre is indexed by its centred lift and a pair of integers. -/
@[expose] noncomputable def squareFiber (w : ℕ) [NeZero w] (d : Site w w) :
    (ℤ × ℤ) ≃ {z : Lattice // (Periods.square w w).proj z = d} :=
  Equiv.ofBijective
    (fun a => ⟨squarePeriodMap w a + (Periods.square w w).lift d, by
      rw [map_add, (squarePeriodMap_range w _).mpr ⟨a, rfl⟩,
        zero_add, (Periods.square w w).proj_lift]⟩)
    ⟨fun a b h => squarePeriodMap_injective w (add_right_cancel (congrArg Subtype.val h)),
      fun z => by
        have hz : (Periods.square w w).proj (z.val - (Periods.square w w).lift d) = 0 := by
          rw [map_sub, z.property, (Periods.square w w).proj_lift, sub_self]
        obtain ⟨a, ha⟩ := (squarePeriodMap_range w _).mp hz
        refine ⟨a, Subtype.ext ?_⟩
        change squarePeriodMap w a + (Periods.square w w).lift d = z.val
        rw [ha, sub_add_cancel]⟩

theorem squareFiber_val (w : ℕ) [NeZero w] (d : Site w w) (a : ℤ × ℤ) :
    (squareFiber w d a).val = squarePeriodMap w a + (Periods.square w w).lift d := rfl

end SigmaModel.PredReference
