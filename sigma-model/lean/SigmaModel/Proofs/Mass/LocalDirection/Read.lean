module

public import SigmaModel.Statements.Mass.Periods
public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Common cell observables for the period comparison in L6269. -/

public section

namespace SigmaModel.MassLocalDirection

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Reading a cell is a continuous map of the finite spin arrays. -/
theorem continuous_cell {R ℓ n : ℕ} (o : Site R R) :
    Continuous (mobCellSpins (n := n) (s := ℓ) o) :=
  continuous_pi fun x => continuous_apply (mobSite o x)

/-- The direction of the mean is a Borel function, including its value at zero. -/
theorem measurable_mean {ι : Type*} {n : ℕ} (Q : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q Q) := by
  unfold meanDir
  fun_prop

/-- The mean on an embedded cell equals the mean on its indexed read. -/
theorem mean_cell {R ℓ n : ℕ} (o : Site R R) (hℓ : ℓ ≤ R)
    (q : Config (Site R R) n) :
    meanDir (mobCellSpins o q : Config (MobOffset ℓ) n) Finset.univ =
      meanDir q (square o ℓ) := by
  classical
  have hs : (∑ x : MobOffset ℓ, (mobCellSpins o q x : Amb n)) =
      ∑ x ∈ square o ℓ, (q x : Amb n) := by
    calc
      _ = ∑ x : square o ℓ, (q x : Amb n) :=
        Equiv.sum_comp (CostTuples.squareEquiv o hℓ) (fun x => (q x : Amb n))
      _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (square o ℓ) (fun x => (q x : Amb n))
  simp [meanDir, hs]

/-- Transfer any scalar test of one lifted cell using the square-side estimate. -/
theorem cell_transfer {n R P ℓ : ℕ} [NeZero R] [NeZero P] {β p K : ℝ}
    (hside : ∀ (a : Site 0 0) (F : Config (square a ℓ) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (F : Config (MobOffset ℓ) n → ℝ) (hF : Measurable F)
    (o : Site R R) :
    eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal K *
      eLpNorm (fun q => F (mobCellSpins ((o.1.val : ZMod P), (o.2.val : ZMod P)) q))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) := by
  classical
  let a : Site 0 0 := ((o.1.val : ZMod 0), (o.2.val : ZMod 0))
  let e (d : MobOffset ℓ) : square a ℓ :=
    ⟨mobSite a d, CostTuples.mem_square_coords.mpr ⟨_, d.1.isLt, _, d.2.isLt, rfl⟩⟩
  let G : Config (square a ℓ) n → ℝ := fun q => F (fun d => q (e d))
  have hG : Measurable G := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he (T : ℕ) (q : Config (Site T T) n) :
      massRead Subtype.val G q =
        F (mobCellSpins ((o.1.val : ZMod T), (o.2.val : ZMod T)) q) := by
    unfold massRead G
    congr 1
    funext d
    change q ((coordInt (e d).val.1 : ZMod T), (coordInt (e d).val.2 : ZMod T)) =
      q (mobSite ((o.1.val : ZMod T), (o.2.val : ZMod T)) d)
    congr 1
    apply Prod.ext
    · change ((↑o.1.val + ↑d.1.val : ℤ) : ZMod T) = _
      push_cast
      rfl
    · change ((↑o.2.val + ↑d.2.val : ℤ) : ZMod T) = _
      push_cast
      rfl
  have h := hside a G hG
  rw [show massRead (t := R) (w := R) Subtype.val G =
    (fun q => F (mobCellSpins ((o.1.val : ZMod R), (o.2.val : ZMod R)) q)) from funext (he R),
    show massRead (t := P) (w := P) Subtype.val G = _ from funext (he P)] at h
  simpa only [ZMod.natCast_zmod_val, Prod.eta] using h

end
end SigmaModel.MassLocalDirection
