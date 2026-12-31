module

public import SigmaModel.Proofs.Mob.Radial.Cells
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation

/-! Arithmetic means on actual torus cells, L5152–L5156 and L5261. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory MobNested
open scoped ENNReal

/-- The lifted one-level mean equals the literal torus mean for an embedded square. -/
theorem cell_vector_read {n t w d : ℕ} [NeZero t] [NeZero w]
    (P : Periods (Site t w)) (hP : P = Periods.square t w)
    (q : Config (Site t w) n) (z : Lattice) (s : ℝ)
    (ht : d ≤ t) (hw : d ≤ w) :
    s⁻¹ • spinCellMean d z none (fun x => (q (P.proj x) : Amb n)) =
      mobMean s (square (P.proj ((d:ℤ) • z)) d) q := by
  subst P
  rw [cellMean_offsets]
  unfold mobMean
  rw [ScreenPairScore.square_card (Or.inr ht) (Or.inr hw),
    square_sum _ (Or.inr ht) (Or.inr hw),Nat.cast_pow,mul_inv,smul_smul,mul_comm]
  congr 1
  let e : (Fin 2 → Fin d) ≃ MobOffset d := finTwoArrowEquiv (Fin d)
  apply Fintype.sum_equiv e
  intro u
  congr 1
  ext
  simp [Periods.square,e,mobSite]

/-- Read a coarse cell at the origin using exactly the same child corner offsets. -/
theorem average_radial_read {n t w s d : ℕ} [NeZero t] [NeZero w]
    (ht : s ≤ t) (hw : s ≤ w) (Z : ℝ) (Ψ : Amb n → Amb n)
    (q : Config (Site t w) n) :
    spinCellMean d 0 none (fun x => Ψ (Z⁻¹ • spinCellMean s x none
      (fun y => (q ((Periods.square t w).proj y) : Amb n)))) =
    mobAverage (0 : Site t w) s d (fun a => Ψ (mobMean Z (square a s) q)) := by
  let P := Periods.square t w
  have hread x := cell_vector_read (Periods.square t w) rfl q x Z ht hw
  have he : (fun x => Ψ (Z⁻¹ • spinCellMean s x none
      (fun y => (q (P.proj y) : Amb n)))) =
      (fun x => Ψ (mobMean Z (square (P.proj ((s:ℤ) • x)) s) q)) := by
    funext x
    congr 1
    exact hread x
  rw [he]
  rw [cellMean_offsets]
  unfold mobAverage
  congr 1
  let e : (Fin 2 → Fin d) ≃ MobOffset d := finTwoArrowEquiv (Fin d)
  apply Fintype.sum_equiv e
  intro u
  congr 2
  ext
  simp [P,Periods.square,e]

/-- The error on an embedded translated cell has the same law as at zero. -/
theorem radial_translate {n t w s d : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (ht : s ≤ t) (hw : s ≤ w) (β Z α : ℝ) (Ψ : Amb n → Amb n)
    (hΨ : Measurable Ψ) (p : ℝ≥0∞) (a : Site t w) :
    let f := fun (a : Site t w) (q : Config (Site t w) n) =>
      mobAverage a s d (fun x => Ψ (mobMean Z (square x s) q) -
        α • mobMean Z (square x s) q)
    eLpNorm (f a) p (torusLaw β t w n) = eLpNorm (f 0) p (torusLaw β t w n) := by
  intro f
  let T := fun q : Config (Site t w) n => q ∘ Equiv.addLeft a
  have hT := torusLaw_translate hn β a
  have hmean (z : Site t w) (q : Config (Site t w) n) :
      mobMean Z (square z s) (T q) = mobMean Z (square (a+z) s) q := by
    unfold mobMean
    rw [ScreenPairScore.square_card (Or.inr ht) (Or.inr hw),
      ScreenPairScore.square_card (Or.inr ht) (Or.inr hw),
      square_sum _ (Or.inr ht) (Or.inr hw),square_sum _ (Or.inr ht) (Or.inr hw)]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    simp [T,mobSite,add_assoc]
  have hf : f a = f 0 ∘ T := by
    funext q
    unfold f mobAverage
    simp only [Function.comp_apply,zero_add,hmean]
  have hm (z : Site t w) : Measurable (fun q : Config (Site t w) n =>
      mobMean Z (square z s) q) := by
    unfold mobMean
    fun_prop
  have hfm : Measurable (f 0) := by
    let F (u : MobOffset d) (q : Config (Site t w) n) :=
      Ψ (mobMean Z (square (0 + (((s*u.1.val:ℕ):ZMod t), ((s*u.2.val:ℕ):ZMod w))) s) q) -
        α • mobMean Z (square (0 + (((s*u.1.val:ℕ):ZMod t), ((s*u.2.val:ℕ):ZMod w))) s) q
    change Measurable (((d:ℝ)^2)⁻¹ • (fun q => ∑ u, F u q))
    have hF u : Measurable (F u) := by
      unfold F
      exact (hΨ.comp (hm _)).sub ((hm _).const_smul α)
    exact (Finset.measurable_sum _ fun u _ => hF u).const_smul _
  rw [hf,eLpNorm_comp_measurePreserving hfm.aestronglyMeasurable hT]

end SigmaModel.MobRadialBounds

