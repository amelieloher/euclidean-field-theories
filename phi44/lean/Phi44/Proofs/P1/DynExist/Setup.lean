module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S8a.Stop

/-!
# Choosing the tuned setup

The numbers `κ, b, θ, Q, C̄, K'` of the tuned tori are chosen in the order of the paper (`TunedSetup.Eventually`), with `b ≥ 3`,
so that the sides `Q b^M` of the tori tend to infinity and increase.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44.Proofs.DynExist

/-- A property that holds eventually in the setup holds for some setup with `3 ≤ b`. -/
theorem exists_setup {A : TunedSetup → Prop} (h : TunedSetup.Eventually A) :
    ∃ D : TunedSetup, 3 ≤ D.b ∧ A D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.mp hk
  set b := 2 * max n 1 + 1 with hbdef
  have hb3 : 3 ≤ b := by have := le_max_right n 1; omega
  have hb : 0 < b := by omega
  have hodd : Odd b := ⟨max n 1, rfl⟩
  have hnb : n ≤ b := by have := le_max_left n 1; omega
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, hθA⟩ := (hpos.and (hn b hnb hb hodd)).exists
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hq0 : 0 < q := by exact_mod_cast ((zero_lt_one : (0 : ℝ) < 1).trans hq1)
  have hQ : 0 < 2 * q := by omega
  have hs : (q : ℝ) ≤ ((2 * q : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hr : IsDepthRatio b θ (2 * q) :=
    ⟨hθ, hQ, ⟨q, two_mul q⟩, ((le_max_right _ _).trans_lt hq).le.trans hs⟩
  obtain ⟨C, hC⟩ := (hθA (2 * q) hQ hr).exists
  obtain ⟨K, hK⟩ := hC.exists
  exact ⟨⟨k, b, θ, 2 * q, C, K, hb, hQ⟩, hb3, hK⟩

/-- Two properties holding eventually in the setup hold together. -/
theorem setup_eventually_and {A B : TunedSetup → Prop}
    (hA : TunedSetup.Eventually A) (hB : TunedSetup.Eventually B) :
    TunedSetup.Eventually (fun D => A D ∧ B D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hA, hB] with k hkA hkB
  filter_upwards [hkA, hkB] with b hbA hbB
  intro hb ho
  filter_upwards [hbA hb ho, hbB hb ho] with θ hθA hθB
  intro Q hQ hr
  filter_upwards [hθA Q hQ hr, hθB Q hQ hr] with C hCA hCB
  exact hCA.and hCB

/-- The sides `Q b^M` of the tuned tori increase with `M` when `b ≥ 1`. -/
theorem side_mono (D : TunedSetup) {M M' : ℕ} (h : M ≤ M') : D.side M ≤ D.side M' := by
  unfold TunedSetup.side levelSide
  simp only [Nat.sub_zero]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right D.b_pos h)

/-- The sides tend to infinity when `b ≥ 2`. -/
theorem tendsto_side (D : TunedSetup) (hb : 2 ≤ D.b) : Tendsto D.side atTop atTop := by
  refine tendsto_atTop_mono (fun M => ?_) tendsto_id
  unfold TunedSetup.side levelSide
  simp only [Nat.sub_zero]
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M ≤ D.b ^ M := Nat.pow_le_pow_left hb M
  have h3 : 1 ≤ D.Q := D.Q_pos
  calc M ≤ D.b ^ M := (h1.trans_le h2).le
    _ ≤ D.Q * D.b ^ M := Nat.le_mul_of_pos_left _ h3

end Phi44.Proofs.DynExist
