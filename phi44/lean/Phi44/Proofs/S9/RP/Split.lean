module

public import Phi44.Proofs.S9.RP.Geometry
public import Phi44.Defs.S7.FirstEnergy

/-! Splitting torus Lebesgue measure and the Gibbs energy at the two reflection planes. -/

open MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs.RP

variable {N : ℕ} [NeZero N] {k : Fin 4}

public abbrev Plus (N : ℕ) (k : Fin 4) := {x : TorusSite N // pos k x}
public abbrev HalfField (N : ℕ) (k : Fin 4) := Plus N k → ℝ

private def flipIndex (hN : Even N) (k : Fin 4) :
    Plus N k ≃ {x : TorusSite N // ¬ pos k x} where
  toFun x := ⟨reflect k x, fun h => (pos_reflect hN k x).mp h x.prop⟩
  invFun x := ⟨reflect k x, (pos_reflect hN k x).mpr x.prop⟩
  left_inv x := Subtype.ext (reflect_involutive k x.1)
  right_inv x := Subtype.ext (reflect_involutive k x.1)

public noncomputable def assemble (hN : Even N) (k : Fin 4) :
    HalfField N k × HalfField N k ≃ᵐ TorusField N :=
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite N => ℝ) (pos k)
  let r := MeasurableEquiv.piCongrLeft (fun _ : {x : TorusSite N // ¬ pos k x} => ℝ)
    (flipIndex hN k)
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) r).trans e.symm

public theorem assemble_preserving (hN : Even N) (k : Fin 4) :
    MeasurePreserving (assemble hN k) ((volume : Measure (HalfField N k)).prod volume) volume := by
  unfold assemble
  refine (volume_preserving_piEquivPiSubtypeProd (fun _ : TorusSite N => ℝ) (pos k)).symm _
    |>.comp ?_
  exact (MeasurePreserving.id volume).prod (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (flipIndex hN k))

public theorem assemble_pos (hN : Even N) (p : HalfField N k × HalfField N k)
    (x : Plus N k) : assemble hN k p x = p.1 x := by
  simp [assemble, MeasurableEquiv.prodCongr, x.prop]

public theorem assemble_reflect_pos (hN : Even N) (p : HalfField N k × HalfField N k)
    (x : Plus N k) : assemble hN k p (reflect k x) = p.2 x := by
  have hn : ¬ pos k (reflect k x.1) := (flipIndex hN k x).prop
  have he : ⟨reflect k x.1, hn⟩ = flipIndex hN k x := rfl
  simpa [assemble, MeasurableEquiv.prodCongr, hn, he] using
    MeasurableEquiv.piCongrLeft_apply_apply (flipIndex hN k) (β := fun _ => ℝ) p.2 x

private theorem sum_split (hN : Even N) (k : Fin 4) (f : TorusSite N → ℝ) :
    ∑ x, f x = (∑ x : Plus N k, f x) + ∑ x : Plus N k, f (reflect k x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (pos k) f]
  congr 1
  exact ((flipIndex hN k).sum_comp (fun x => f x)).symm

private def next (x : TorusSite N) (j : Fin 4) (b : Bool) : TorusSite N :=
  if b then x + unitSite j else x - unitSite j

private theorem next_crossing (hN : Even N) (x : Plus N k) (j : Fin 4) (b : Bool)
    (hn : ¬ pos k (next x.1 j b)) : next x.1 j b = reflect k x := by
  have hc : ¬ (pos k x.1 ↔ pos k (next x.1 j b)) := fun h => hn (h.mp x.prop)
  cases b
  · exact crossing_sub hN k j x hc
  · exact crossing_add hN k j x hc

private noncomputable def single (mass g a : ℝ) : ℝ :=
  (4 + mass / 2) * a ^ 2 + g / 4 * a ^ 4

private noncomputable def siteTerm (mass g : ℝ) (φ : TorusField N) (x : TorusSite N) : ℝ :=
  single mass g (φ x) - 1 / 2 * ∑ j : Fin 4, ∑ b : Bool, φ x * φ (next x j b)

private theorem symmetrize_energy (mass g : ℝ) (φ : TorusField N) :
    gibbsEnergy N mass g φ = ∑ x, siteTerm mass g φ x := by
  classical
  have shift_sq (j : Fin 4) :
      ∑ x : TorusSite N, φ (x + unitSite j) ^ 2 = ∑ x : TorusSite N, φ x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (unitSite j : TorusSite N)) (fun x => φ x ^ 2)
  have shift_mul (j : Fin 4) :
      ∑ x : TorusSite N, φ x * φ (x - unitSite j) =
        ∑ x : TorusSite N, φ x * φ (x + unitSite j) := by
    have he := Equiv.sum_comp (Equiv.addRight (unitSite j : TorusSite N))
      (fun x => φ x * φ (x - unitSite j))
    change (∑ x : TorusSite N, φ (x + unitSite j) * φ (x + unitSite j - unitSite j)) = _ at he
    simpa only [add_sub_cancel_right, mul_comm] using he.symm
  have bond (j : Fin 4) :
      ∑ x : TorusSite N, (φ (x + unitSite j) - φ x) ^ 2 =
        2 * (∑ x, φ x ^ 2) - ∑ x, (φ x * φ (x + unitSite j) + φ x * φ (x - unitSite j)) := by
    calc
      _ = ∑ x : TorusSite N, (φ (x + unitSite j) ^ 2 + φ x ^ 2 -
            2 * (φ x * φ (x + unitSite j))) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, shift_sq, ← Finset.mul_sum,
          Finset.sum_add_distrib, shift_mul]
        ring
  have hsum : (∑ x : TorusSite N, ∑ j : Fin 4, (φ (x + unitSite j) - φ x) ^ 2) =
      8 * (∑ x, φ x ^ 2) - ∑ x, ∑ j : Fin 4, ∑ b : Bool, φ x * φ (next x j b) := by
    rw [Finset.sum_comm]
    simp_rw [bond]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (TorusSite N)))]
    simp [next]
    ring
  unfold gibbsEnergy siteTerm torusGrad single
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, add_mul]
  simp_rw [← Finset.mul_sum]
  ring

omit [NeZero N] in
private theorem siteTerm_reflect (mass g : ℝ) (k : Fin 4) (φ : TorusField N)
    (x : TorusSite N) :
    siteTerm mass g φ (reflect k x) = siteTerm mass g (φ ∘ reflect k) x := by
  unfold siteTerm
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · simp [next, reflect_add, reflect_sub, hj, add_comm]
  · simp [next, reflect_add, reflect_sub, hj]

private noncomputable def extend (u : HalfField N k) (x : TorusSite N) : ℝ :=
  if h : pos k x then u ⟨x, h⟩ else 0

/-- In the symmetric bond expression, both square terms of every bond have
already been put into the single-site terms. -/
public noncomputable def halfEnergy (mass g : ℝ) (u : HalfField N k) : ℝ :=
  ∑ x : Plus N k, siteTerm mass g (extend u) x

public theorem continuous_halfEnergy (mass g : ℝ) :
    Continuous (halfEnergy (k := k) (N := N) mass g) := by
  have eval (x : TorusSite N) : Continuous (fun u : HalfField N k => extend u x) := by
    by_cases h : pos k x
    · simpa [extend, h] using (continuous_apply (⟨x, h⟩ : Plus N k) :
        Continuous (fun u : HalfField N k => u ⟨x, h⟩))
    · simpa [extend, h] using (continuous_const : Continuous (fun _ : HalfField N k => (0 : ℝ)))
  unfold halfEnergy siteTerm single
  fun_prop

public abbrev BondIndex (N : ℕ) (k : Fin 4) := Plus N k × Fin 4 × Bool

/-- A crossing oriented outward from the positive half contributes a coordinate
product. Keeping the two orientations here also handles side length two. -/
public noncomputable def crossCoord (j : BondIndex N k) (u : HalfField N k) : ℝ :=
  if pos k (next j.1.1 j.2.1 j.2.2) then 0 else u j.1

omit [NeZero N] in
public theorem continuous_crossCoord (j : BondIndex N k) :
    Continuous (crossCoord j) := by
  unfold crossCoord
  split
  · exact continuous_const
  · exact continuous_apply _

private theorem siteTerm_split (hN : Even N) (mass g : ℝ)
    (φ : TorusField N) (u v : HalfField N k)
    (hu : ∀ x : Plus N k, φ x = u x) (hv : ∀ x : Plus N k, φ (reflect k x) = v x)
    (x : Plus N k) :
    siteTerm mass g φ x = siteTerm mass g (extend u) x -
      1 / 2 * ∑ j : Fin 4, ∑ b : Bool, crossCoord (x, j, b) u * crossCoord (x, j, b) v := by
  have hx : extend u x = u x := by simp [extend, x.prop]
  have hb (j : Fin 4) (b : Bool) :
      φ x * φ (next x.1 j b) =
        extend u x * extend u (next x.1 j b) +
          crossCoord (x, j, b) u * crossCoord (x, j, b) v := by
    by_cases h : pos k (next x.1 j b)
    · simpa [extend, h, x.prop, crossCoord, hu x] using
        congrArg (fun a : ℝ => u x * a) (hu ⟨next x.1 j b, h⟩)
    · simp [crossCoord, h, extend, x.prop, hu x]
      exact Or.inl ((congrArg φ (next_crossing hN x j b h)).trans (hv x))
  unfold siteTerm
  simp_rw [hb, Finset.sum_add_distrib, hu x, hx]
  ring

public theorem energy_split (hN : Even N) (mass g : ℝ)
    (p : HalfField N k × HalfField N k) :
    gibbsEnergy N mass g (assemble hN k p) =
      halfEnergy mass g p.1 + halfEnergy mass g p.2 -
        ∑ j : BondIndex N k, crossCoord j p.1 * crossCoord j p.2 := by
  rw [symmetrize_energy, sum_split hN k]
  simp_rw [siteTerm_reflect mass g k (assemble hN k p)]
  have hu := assemble_pos hN p
  have hv := assemble_reflect_pos hN p
  have huv : ∀ x : Plus N k, (assemble hN k p ∘ reflect k) (reflect k x) = p.1 x := by
    intro x
    exact (congrArg (assemble hN k p) (reflect_involutive k x)).trans (hu x)
  simp_rw [siteTerm_split hN mass g _ _ _ hu hv,
    siteTerm_split hN mass g _ _ _ hv huv, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  unfold halfEnergy
  simp only [mul_comm (crossCoord _ p.2) (crossCoord _ p.1)]
  ring

end Phi44.Proofs.RP
