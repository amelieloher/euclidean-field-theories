module

public import SigmaModel.Statements.Step.NominalFold
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Connected lifts for FoldGather and FoldSmallCovariant (L1048, L1055, L1885–L1893,
L2108–L2114). -/

public section

namespace SigmaModel.FoldGather

open ObsLoads
open scoped Classical

variable {G : Type} [AddCommGroup G] {T : Periods G}

theorem small_diameter {w : ℝ} {B : Finset Lattice} (hB : IsSmallSet w B)
    {x y : Lattice} (hx : x ∈ B) (hy : y ∈ B) : euclNorm (x - y) ≤ w / 2 := by
  obtain ⟨c, hc⟩ := hB
  have h := euclNorm_add_le (x - c) (-(y - c))
  rw [euclNorm_neg, show x - c + -(y - c) = x - y by abel] at h
  linarith [hc x hx, hc y hy]

theorem small_inj {w : ℝ} (hw : 0 < w) (hT : T.Long w)
    {B : Finset Lattice} (hB : IsSmallSet w B) : Set.InjOn T.proj (B : Set Lattice) := by
  intro x hx y hy he
  by_contra hn
  have h := hT (x - y) (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])
  linarith [small_diameter hB hx hy]

theorem small_step {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {B : Finset Lattice} (hB : IsSmallSet w B) {x y : Lattice} (hx : x ∈ B) (hy : y ∈ B)
    (μ : Fin 2) (he : T.proj y = T.proj x + T.step μ) : y = x + unitStep μ := by
  by_contra hn
  have hp : T.proj (y - x - unitStep μ) = 0 := by
    rw [map_sub, map_sub, he, Periods.step]
    abel
  have hne : y - x - unitStep μ ≠ 0 := by
    intro h
    apply hn
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)).trans (add_comm _ _)
  have hh := euclNorm_add_le (y - x) (-unitStep μ)
  rw [euclNorm_neg, ← sub_eq_add_neg] at hh
  have hμ := euclNorm_le_stepNorm (unitStep μ)
  rw [stepNorm_unit, Nat.cast_one] at hμ
  linarith [hT _ hne hp, small_diameter hB hy hx]

/-- An anchored connected lift with image in a small set lies in that set. -/
theorem lift_subset {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {B Q : Finset Lattice} (hB : IsSmallSet w B) {a : Lattice}
    (ha : a ∈ B) (haQ : a ∈ Q) (hc : Periods.plane.Connected Q)
    (him : Q.image T.proj ⊆ B.image T.proj) : Q ⊆ B := by
  have hmem {b : Lattice}
      (hp : Relation.ReflTransGen (fun a b => b ∈ Q ∧ Periods.plane.Adj a b) a b) :
      b ∈ B := by
    induction hp with
    | refl => exact ha
    | tail _ hstep ih =>
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp
        (him (Finset.mem_image_of_mem T.proj hstep.1))
      obtain ⟨μ, h | h⟩ := hstep.2
      · change _ = _ + unitStep μ at h
        have hs := small_step hw hT hB ih hy μ (by rw [he, h, map_add, Periods.step])
        rwa [h, ← hs]
      · change _ = _ + unitStep μ at h
        have hs := small_step hw hT hB hy ih μ (by rw [he, h, map_add, Periods.step])
        have hsame := add_right_cancel (hs.symm.trans h)
        rwa [← hsame]
  exact fun b hb => hmem (hc a haQ b hb)

theorem mem_bonds {H : Type} [AddCommGroup H] {S : Periods H}
    {B : Finset H} {e : EdgeOf H} :
    e ∈ S.bondsIn B ↔ e.1 ∈ B ∧ S.tip e ∈ B := by
  simp [Periods.bondsIn]

theorem edge_inj {B : Finset Lattice} (hi : Set.InjOn T.proj (B : Set Lattice)) :
    Set.InjOn T.projEdge {e : EdgeOf Lattice | e.1 ∈ B} := by
  intro e he f hf h
  exact Prod.ext (hi he hf (congrArg Prod.fst h)) (congrArg (fun g : EdgeOf G => g.2) h)

theorem image_subset_lift {α β : Type} {f : α → β} {B Q R : Finset α}
    (hi : Set.InjOn f (B : Set α)) (hQ : Q ⊆ B) (hR : R ⊆ B)
    (h : Q.image f ⊆ R.image f) : Q ⊆ R := by
  classical
  intro x hx
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
  rwa [hi (hR hy) (hQ hx) he] at hy

theorem image_bonds {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {B : Finset Lattice} (hB : IsSmallSet w B) :
    (Periods.plane.bondsIn B).image T.projEdge = T.bondsIn (B.image T.proj) := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₁, h₂⟩ := mem_bonds.mp hf
    exact mem_bonds.mpr ⟨Finset.mem_image_of_mem _ h₁, by
      change T.proj f.1 + T.proj (unitStep f.2) ∈ B.image T.proj
      rw [← map_add]
      exact Finset.mem_image_of_mem T.proj h₂⟩
  · intro he
    obtain ⟨h₁, h₂⟩ := mem_bonds.mp he
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h₁
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h₂
    have hyx := small_step hw hT hB hx hy e.2 (by rw [hxe, hye, Periods.tip])
    exact Finset.mem_image.mpr ⟨(x, e.2), mem_bonds.mpr ⟨hx, by
      change x + unitStep e.2 ∈ B
      rwa [← hyx]⟩, Prod.ext hxe rfl⟩

end SigmaModel.FoldGather
