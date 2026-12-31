module

public import SigmaModel.Statements.Gap.StripParts
public import SigmaModel.Proofs.Gap.CutFamily.Rectangle

/-!
# `GapCutFamily`: the four cuts as a strip family without corners, P2:L5845

The free set is the union of the four rectangles, the strips at depth `i < g+1-b` start at the
normal coordinate `g+i`, there are no corners, `Λ = 12` and `g₀ = 2b+4K`.
-/

public section

namespace SigmaModel

open Gap

namespace GapCutFamily

variable {w : ℕ}

/-- The box of depth `k` about a strip stays in its rectangle. -/
private theorem normalBox_subset (D : Rectangle w) (axis : Bool) {g b k i : ℕ}
    (hD : D.axisLength axis = 3*g) (hk : 2*k ≤ g) (hi : i+b ≤ g) :
    ((D.slice axis (g+i) b).normalBox axis k).sites ⊆ D.sites := by
  rw [normalBox_slice D axis b (by omega)]
  exact slice_sites_subset D axis (by omega)

/-- The first rows of the strips at different depths are disjoint. -/
private theorem rows_disjoint (D : Rectangle w) (axis : Bool) {b m m' : ℕ}
    (hm : m < w) (hm' : m' < w) (h : m ≠ m') :
    Disjoint ((D.slice axis m b).slice axis 0 1).sites
      ((D.slice axis m' b).slice axis 0 1).sites := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, n, -, rfl⟩ := (mem_slice_sites _ axis 0 1 x).1 hx
  obtain ⟨a', ha', n', -, e⟩ := (mem_slice_sites _ axis 0 1 _).1 hx'
  obtain rfl : a = 0 := by omega
  obtain rfl : a' = 0 := by omega
  rw [slice_origin, slice_origin, add_assoc, add_assoc, axisPoint_add, axisPoint_add] at e
  have e' : (m : ZMod w) = (m' : ZMod w) := by
    have e := add_left_cancel e
    cases axis
    · simpa [axisPoint] using congrArg Prod.snd e
    · simpa [axisPoint] using congrArg Prod.fst e
  have := congrArg ZMod.val e'
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hm'] at this
  exact h this

/-- The balls about the trimmed first rows stay in the rectangle. -/
private theorem ball_subset [NeZero w] (D : Rectangle w) (axis : Bool) {g b i h : ℕ}
    (hD : D.axisLength axis = 3*g) (hD' : D.axisLength (!axis) = g) (hh : 2*h ≤ g)
    (hi : i < g) {x : Site w w}
    (hx : x ∈ (((D.slice axis (g+i) b).slice axis 0 1).slice (!axis) h
      ((D.slice axis (g+i) b).axisLength (!axis)-2*h)).sites) :
    Compact.ball x h ⊆ D.sites := by
  obtain ⟨m, hm, n, hn, rfl⟩ := (mem_slice_sites _ (!axis) _ _ x).1 hx
  rw [Bool.not_not, slice_axisLength] at hn
  obtain rfl : n = 0 := by omega
  rw [slice_axisLength_not, hD'] at hm
  intro y hy
  simp only [Compact.ball, SigmaModel.square, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists] at hy
  obtain ⟨p, q, ⟨hp, hq⟩, rfl⟩ := hy
  obtain ⟨p', q', hp', hq', e⟩ : ∃ p' q' : ℕ, p' < 2*h+1 ∧ q' < 2*h+1 ∧
      (((p : ZMod w), (q : ZMod w)) : Site w w) = axisPoint axis p' q' := by
    cases axis
    · exact ⟨q, p, hq, hp, rfl⟩
    · exact ⟨p, q, hp, hq, rfl⟩
  have eh : (((h : ZMod w), (h : ZMod w)) : Site w w) = axisPoint axis h h := by
    cases axis <;> rfl
  refine (mem_sites_axis D axis _).2 ⟨g+i-h+p', by omega, m+q', by omega, ?_⟩
  rw [e, eh, slice_origin, slice_origin, axisPoint_not, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  simp only [add_assoc, axisPoint_add]
  congr 2 <;> omega

end GapCutFamily

open GapCutFamily in
theorem GapCutFamily.proof : GapCutFamily.Stmt := by
  refine ⟨12, by omega, fun b K hb hbK => ⟨2*b+4*K, ?_⟩⟩
  intro w _ _ g hg D axis hD O hO
  obtain ⟨hD, hdis⟩ := hD
  have h3g : 3*g ≤ w := by
    obtain ⟨⟨-, -, hl⟩, ha, -⟩ := hD 0
    rw [← ha]
    refine le_trans ?_ hl
    cases axis 0
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hbox : ∀ k, 2*k ≤ g → ∀ i < g+1-b, ∀ σ,
      (((D σ).slice (axis σ) (g+i) b).normalBox (axis σ) k).sites ⊆ (D σ).sites :=
    fun k hk i hi σ => normalBox_subset (D σ) (axis σ) (hD σ).2.1 hk (by omega)
  refine ⟨by omega, g+1-b, Finset.univ.biUnion fun σ => (D σ).sites, by omega, by omega, ?_⟩
  refine ⟨?system, ?corner, ?length, ?rows, ?free, ?area, ?inner⟩
  case system =>
    intro i hi
    refine ⟨fun σ => ?_, fun σ => ?_, fun σ τ h => ?_, ?_⟩
    · have hn := slice_axisLength (D σ) (axis σ) (g+i) b
      have ht := slice_axisLength_not (D σ) (axis σ) (g+i) b
      rw [(hD σ).2.2] at ht
      refine ⟨?_, hn, by omega⟩
      unfold Rectangle.valid Rectangle.longest
      revert hn ht
      cases axis σ <;> simp [Rectangle.axisLength] <;> omega
    · exact Finset.disjoint_empty_left _
    · exact (hdis σ τ h).mono (hbox _ (by omega) i hi σ) (hbox _ (by omega) i hi τ)
    · rw [Finset.empty_union, Finset.disjoint_biUnion_right]
      exact fun σ _ => (hO σ).mono_right (hbox _ (by omega) i hi σ)
  case corner =>
    intro i _
    simp [boundary]
  case length =>
    intro i _ σ
    rw [slice_axisLength_not, (hD σ).2.2]
    omega
  case rows =>
    intro i hi i' hi' h σ
    exact rows_disjoint (D σ) (axis σ) (by omega) (by omega) (by omega)
  case free =>
    rw [Finset.disjoint_biUnion_left]
    exact fun σ _ => (hO σ).symm
  case area =>
    refine Finset.card_biUnion_le.trans ?_
    have h : ∀ σ, (D σ).sites.card ≤ 3*g*g := fun σ => by
      have h := card_sites_le_axis (D σ) (axis σ)
      rwa [(hD σ).2.1, (hD σ).2.2] at h
    refine (Finset.sum_le_sum fun σ _ => h σ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  case inner =>
    intro h hh i hi σ x hx
    refine (ball_subset (D σ) (axis σ) (hD σ).2.1 (hD σ).2.2 (by omega) (by omega) hx).trans ?_
    exact Finset.subset_biUnion_of_mem (fun σ => (D σ).sites) (Finset.mem_univ σ)

end SigmaModel
