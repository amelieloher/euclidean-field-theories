module

public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Proofs.Step.PolynomialSums.PolynomialSums
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# FormalAverage (L6825–L6843)
Reindex the absolutely summable displacement series before taking the finite square average.
-/

public section

namespace SigmaModel

private def identityCode : Bool × Bool × Bool := (false, false, false)

private noncomputable def pairEquiv (γ : Bool × Bool × Bool) (h : ℕ) :
    (Fin h → Site 0 0 × Site 0 0) ≃ (Fin h → Site 0 0 × Site 0 0) :=
  let γ' := Classical.choose (sqMap_leftInverse γ)
  let hγ := Classical.choose_spec (sqMap_leftInverse γ)
  ⟨mapPairs γ, mapPairs γ',
    fun _r => funext fun _i => Prod.ext (hγ.1 _) (hγ.1 _),
    fun _r => funext fun _i => Prod.ext (hγ.2 _) (hγ.2 _)⟩

private theorem pair_inner (γ : Bool × Bool × Bool) (x y : Site 0 0) :
    dispInner (sqMap γ x) (sqMap γ y) = dispInner x y := by
  obtain ⟨a,b,c⟩ := γ
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, dispInner,
      show ∀ z : ZMod 0, coordInt (-z) = -coordInt z from fun _ => rfl] <;> ring

private theorem polyAt_average (I : FormalInput Lattice Lattice) (hs : I.sym.Nonempty)
    (o : Lattice) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    I.polyAt o r =
      ((I.sym.card : ℝ)⁻¹) • ∑ γ ∈ I.sym,
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o
          (mapPairs γ r) := by
  classical
  have hn : (I.sym.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hs
  have he (s : Fin h → Site 0 0 × Site 0 0) :
      ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o s =
        (∏ i, formalDot (I.relative o (s i).1) (I.relative o (s i).2)) -
          if h = 1 then (∑ i, dispInner (s i).1 (s i).2) • I.square o else 0 := by
    unfold FormalInput.polyAt
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
    rfl
  simp only [he, mapPairs, pair_inner]
  unfold FormalInput.polyAt
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem tsum_average {ι : Type} {s : Finset (Bool × Bool × Bool)}
    (hs : s.Nonempty) (f : ι → ℝ) (hf : Summable f)
    (e : Bool × Bool × Bool → ι ≃ ι) :
    (∑' r, ((s.card : ℝ)⁻¹) * ∑ γ ∈ s, f (e γ r)) = ∑' r, f r := by
  rw [tsum_mul_left]
  rw [Summable.tsum_finsetSum (f := fun γ r => f (e γ r))
    (fun γ _ => (e γ).summable_iff.mpr hf)]
  simp only [Equiv.tsum_eq, Finset.sum_const, nsmul_eq_mul]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem poly_sum_coeff (I : FormalInput Lattice Lattice) (hs : I.sym.Nonempty)
    (hInv : I.poly.IsInvariant Finset.univ) (o : Lattice) (p : ℕ × ℕ)
    (hp : p ∈ polyOrders) (j : ℕ) (m : Sym2 (Leg Lattice Lattice) →₀ ℕ)
    (hSum : Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r))
    (hj : j ≤ 7) :
    MvPowerSeries.coeff m (PowerSeries.coeff j (formalSum
      fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r)) =
    MvPowerSeries.coeff m (PowerSeries.coeff j (formalSum
      fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r)) := by
  classical
  let J : FormalInput Lattice Lattice := {I with sym := {identityCode}}
  let f := fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
    MvPowerSeries.coeff m (PowerSeries.coeff j (I.poly p.1 p.2 r • J.polyAt o r))
  have hf : Summable f := (hSum j hj m).of_abs
  have hCoeff (r : Fin p.2 → Site 0 0 × Site 0 0) :
      MvPowerSeries.coeff m (PowerSeries.coeff j (I.poly p.1 p.2 r • I.polyAt o r)) =
        ((I.sym.card : ℝ)⁻¹) * ∑ γ ∈ I.sym, f (mapPairs γ r) := by
    rw [polyAt_average I hs, smul_comm, Finset.smul_sum]
    simp only [PowerSeries.coeff_smul, map_sum, MvPowerSeries.coeff_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro γ _
    have h := hInv p hp γ (Finset.mem_univ γ) r
    change I.poly p.1 p.2 (mapPairs γ r) = I.poly p.1 p.2 r at h
    unfold f
    simp only [PowerSeries.coeff_smul, MvPowerSeries.coeff_smul, h]
    rfl
  simp only [formalSum, PowerSeries.coeff_mk, gramSum, MvPowerSeries.coeff_apply]
  change (∑' r, MvPowerSeries.coeff m
    (PowerSeries.coeff j (I.poly p.1 p.2 r • I.polyAt o r))) = ∑' r, f r
  simp only [hCoeff]
  exact tsum_average hs f hf (fun γ => pairEquiv γ p.2)

private theorem anchor_coeff (I : FormalInput Lattice Lattice) (hs : I.sym.Nonempty)
    (hInv : I.poly.IsInvariant Finset.univ) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hSum : ∀ o, Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r))
    (Y : Lattice) (j : ℕ) (hj : j ≤ 7) :
    PowerSeries.coeff j (formalSum fun o => I.siteWeight Y o • formalSum
      fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r) =
    PowerSeries.coeff j (formalSum fun o => I.siteWeight Y o • formalSum
      fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r) := by
  ext m
  simp only [formalSum, PowerSeries.coeff_mk, gramSum, MvPowerSeries.coeff_apply,
    PowerSeries.coeff_smul]
  apply tsum_congr
  intro o
  change I.siteWeight Y o * _ = I.siteWeight Y o * _
  congr 1
  simpa only [formalSum, PowerSeries.coeff_mk, gramSum, MvPowerSeries.coeff_apply,
    PowerSeries.coeff_smul] using poly_sum_coeff I hs hInv o p hp j m (hSum o) hj

private theorem term_equal (I : FormalInput Lattice Lattice) (hs : I.sym.Nonempty)
    (hInv : I.poly.IsInvariant Finset.univ)
    (hSum : ∀ o p, p ∈ polyOrders → Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r))
    (Y : Lattice) (j : ℕ) (hj : j + 2 ≤ 7) :
    I.term j Y = ({I with sym := {identityCode}} : FormalInput Lattice Lattice).term j Y := by
  let P (K : FormalInput Lattice Lattice) (p : ℕ × ℕ) :=
    formalG ^ (2 + 2 * p.1 - 2 * p.2) * formalSum (fun o => K.siteWeight Y o •
      formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 => K.poly p.1 p.2 r • K.polyAt o r)
  let J : FormalInput Lattice Lattice := {I with sym := {identityCode}}
  have hP : PowerSeries.coeff (j + 2) (∑ p ∈ polyOrders, P I p) =
      PowerSeries.coeff (j + 2) (∑ p ∈ polyOrders, P J p) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [P, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_antidiagonal.mp hq
    have hq2 : q.2 ≤ 7 := by omega
    rw [anchor_coeff I hs hInv p hp (fun o => hSum o p hp) Y q.2 hq2]
    rfl
  change PowerSeries.coeff (j + 2) (I.exponentAt Y) =
    PowerSeries.coeff (j + 2) (J.exponentAt Y)
  unfold FormalInput.exponentAt
  simp only [map_add, map_sub]
  rw [show PowerSeries.coeff (j + 2) (∑ p ∈ polyOrders, P I p) =
      PowerSeries.coeff (j + 2) (∑ p ∈ polyOrders, P J p) from hP]
  rfl

private theorem step_equal (I : FormalInput Lattice Lattice) (hs : I.sym.Nonempty)
    (hInv : I.poly.IsInvariant Finset.univ)
    (hSum : ∀ o p, p ∈ polyOrders → Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r •
        ({I with sym := {identityCode}} : FormalInput Lattice Lattice).polyAt o r)) :
    formalStep I = formalStep {I with sym := {identityCode}} := by
  let J : FormalInput Lattice Lattice := {I with sym := {identityCode}}
  have h2 (Y : Lattice) : I.term 2 Y = J.term 2 Y :=
    term_equal I hs hInv hSum Y 2 (by decide)
  have h4 (Y : Lattice) : I.term 4 Y = J.term 4 Y :=
    term_equal I hs hInv hSum Y 4 (by decide)
  have hs₂ : I.second 0 = J.second 0 := by
    unfold FormalInput.second
    rw [h2]
    rfl
  have hs₄ : I.fourth 0 = J.fourth 0 := by
    unfold FormalInput.fourth
    simp only [h4, h2]
    rfl
  change formalStep I = formalStep J
  unfold formalStep
  rw [hs₂, hs₄]
  rfl

private theorem small_mono {g : StepGrid} {O : StepOps Lattice Lattice} {a b B : ℝ}
    (h : O.SmallOn g Periods.plane Periods.plane a b) (hb : b ≤ B) :
    O.SmallOn g Periods.plane Periods.plane a B := by
  cases h
  constructor <;> exact ObsEnergy.kernel_mono (by assumption) hb hb

theorem FormalAverage.proof : FormalAverage.Stmt := by
  intro 𝒞 g O κ C ε ε' h n σ 𝒜 a hσ ha hInv
  obtain ⟨c, b, hc, hb⟩ := StepSymmetry.regular_small h
  let B := b + ∑ p ∈ polyOrders, |𝒜 p| + |b|
  have hB : b ≤ B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s := polyOrders) (f := fun p => |𝒜 p|)
      (fun _ _ => abs_nonneg _), abs_nonneg b]
  have hbox : InBox σ (fun _ => B) a := by
    intro p hp S
    refine (ha p hp S).trans ((le_abs_self _).trans ?_)
    have hle := Finset.single_le_sum (f := fun p => |𝒜 p|) (fun _ _ => abs_nonneg _) hp
    dsimp [B]
    linarith [neg_abs_le b]
  have hsmall := small_mono hb hB
  let I (sym : Finset (Bool × Bool × Bool)) :=
    formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
  have hSum : ∀ o p, p ∈ polyOrders → Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
        a p.1 p.2 r • (I {identityCode}).polyAt o r) := by
    apply FormalPolynomialSums.proof Lattice Lattice (I {identityCode}) c B σ hc hσ
      h.regular.grid.lawful (StepSymmetry.plane_coarse g)
    · simpa only [I, formalInput, StepOps.fold_plane] using hsmall
    · exact hbox
  have hEq (sym : Finset (Bool × Bool × Bool)) (hs : sym.Nonempty) :
      formalStep (I sym) = formalStep (I {identityCode}) :=
    step_equal (I sym) hs hInv hSum
  exact (hEq Finset.univ Finset.univ_nonempty).trans
    (hEq turnCodes ⟨identityCode, by simp [identityCode, turnCodes]⟩).symm

end SigmaModel
