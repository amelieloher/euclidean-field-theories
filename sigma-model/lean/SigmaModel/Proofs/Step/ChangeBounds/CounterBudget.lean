module

public import SigmaModel.Proofs.Step.ChangeBounds.AffineValues
public import SigmaModel.Proofs.Step.ChangeBounds.Values

/-! The anchored budgets for affine subtraction and normalization (L2116–L2135). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- The unmasked scalar and affine exchange, before folding to a period. -/
@[expose] noncomputable def affineFamily : ChangeFamily 𝕜 n Lattice :=
  fun Y P V => ∑' E, affineKeyChange R Y P E V

/-- All quantities needed for the short values of the counterterm and
the absolute values of the unmasked affine terms. -/
structure CounterInput (r : ℕ) (s A B C : ℝ) : Prop where
  order : 2 ≤ r
  u_pos : 0 < R.u
  raw : R.raw.IsRegular Periods.plane r R.M R.u s A
  energy : R.energyRaw.IsRegular Periods.plane 8 R.M R.u s B
  poly : (R.polyRaw R.strength).NormLe Periods.plane 8 R.M R.u s C
  units : ∀ Y P E, R.raw Y P E ≠ 0 →
    ∀ μ, (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E

private theorem affine_group_budget {s N : ℝ} (hs : 0 ≤ s)
    (d : Lattice → Finset Lattice × Finset (EdgeOf Lattice) → ℝ)
    (hd : ∀ Y p, 0 ≤ d Y p)
    (hdb : ∀ Y (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))),
      ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * d Y p ≤ N)
    (haff : ∀ Y P E V, ‖affineKeyChange R Y P E V‖ ≤ d Y (P,E)) :
    Nonempty (Changes (affineFamily R) Periods.plane R.M s N) := by
  let I := Finset Lattice × Finset (EdgeOf Lattice)
  have hgroup (Y : Lattice) := group_budget Prod.fst (d Y)
    (fun P => Real.exp (s * Periods.plane.load R.M P)) _ (hd Y)
    (fun P => Real.one_le_exp (by positivity)) (hdb Y)
  let f (Y : Lattice) (P : Finset Lattice) :=
    ∑' p : {p : I // p.1 = P}, d Y p.1
  refine ⟨⟨f, fun Y P => tsum_nonneg fun p => hd _ _, ?_, fun Y => (hgroup Y).2⟩⟩
  intro Y P V
  let e : Finset (EdgeOf Lattice) ≃ {p : I // p.1 = P} :=
    ⟨fun E => ⟨(P,E), rfl⟩, fun p => p.1.2, fun E => rfl,
      fun p => Subtype.ext (Prod.ext p.2.symm rfl)⟩
  have hsub : Summable (fun p : {p : I // p.1 = P} => d Y p.1) :=
    (hgroup Y).1.subtype _
  have hS : Summable (fun E : Finset (EdgeOf Lattice) => d Y (P,E)) :=
    hsub.comp_injective e.injective
  have hnorm : Summable (fun E => ‖affineKeyChange R Y P E V‖) :=
    hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun E => haff Y P E V)
  have hle := (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun E => haff Y P E V) hS)
  exact hle.trans_eq (e.tsum_eq (fun p => d Y p.1))

/-- The absolute plane counterterm and affine-change budgets. -/
theorem counter_budgets {r : ℕ} {s A B C : ℝ} (hs : 0 ≤ s)
    (h : CounterInput R r s A B C) :
    Nonempty (Values R.counter Periods.plane R.M R.u s (3*A + 3*‖R.shift‖*B + C)) ∧
      Nonempty (Changes (affineFamily R) Periods.plane R.M s (3*A + 2*‖R.shift‖*B)) := by
  obtain ⟨a, ha, hab⟩ := h.raw.bound
  obtain ⟨b, hb, hbb⟩ := h.energy.bound
  obtain ⟨c, hc, hcb⟩ := h.poly
  have ht (Y P E) := term_tests R h.order h.u_pos R.raw
    ((TermFamily.isRegular_iff _).mp h.raw).2.1 a ha Y P E
  have he (Y P E) := term_tests R (by decide : 2 ≤ 8) h.u_pos R.energyRaw
    ((TermFamily.isRegular_iff _).mp h.energy).2.1 b hb Y P E
  have hk (Y P E) : KeyValues R Y P E (a Y P E) (b Y P E) :=
    ⟨(norm_nonneg _).trans (ht Y P E).1, (norm_nonneg _).trans (he Y P E).1,
      (ht Y P E).1, (ht Y P E).2, (he Y P E).2, h.units Y P E⟩
  have hc0 (Y P E) : 0 ≤ c Y P E := by
    refine (norm_nonneg _).trans (LogSmooth.jet_value (hc Y P E) h.u_pos
      (fun _ => tilt R.frame 0) ?_)
    intro f _
    simp only [Periods.diff, sub_self, norm_zero]
    exact mul_pos (by norm_num) h.u_pos
  have hab' (Y : Lattice) (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))) :
      ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * (3*a Y p.1 p.2) ≤ 3*A := by
    calc
      _ = 3 * ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * a Y p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hab Y S) (by norm_num)
  have hbb' (Y : Lattice) (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))) (j : ℝ)
      (hj : 0 ≤ j) :
      ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * (j*b Y p.1 p.2) ≤ j*B := by
    calc
      _ = j * ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * b Y p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbb Y S) hj
  have haff (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
      ∀ V, ‖affineKeyChange R Y P E V‖ ≤ 3*a Y P E + 2*‖R.shift‖*b Y P E :=
    affine_value R (hk Y P E) h.u_pos
  constructor
  · refine ⟨⟨fun Y P E => 3*a Y P E + 3*‖R.shift‖*b Y P E + c Y P E, ?_, ?_, ?_⟩⟩
    · intro Y P E
      have h := hk Y P E
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) h.a_nonneg)
        (mul_nonneg (by positivity) h.b_nonneg)) (hc0 Y P E)
    · intro Y P E V hV
      have hsV : ∀ f ∈ E, ‖Periods.plane.diff V f‖ < 4 * R.u :=
        fun f hf => (hV f hf).trans_lt (by linarith [h.u_pos])
      exact counter_value R (hk Y P E) h.u_pos V hV
        (LogSmooth.jet_value (hb Y P E) h.u_pos V hsV)
        (LogSmooth.jet_value (hc Y P E) h.u_pos V hsV)
    · intro Y S
      simp only [mul_add, Finset.sum_add_distrib]
      exact add_le_add (add_le_add (hab' Y S) (hbb' Y S _ (by positivity))) (hcb Y S)
  · let d (Y : Lattice) (p : Finset Lattice × Finset (EdgeOf Lattice)) :=
      3*a Y p.1 p.2 + 2*‖R.shift‖*b Y p.1 p.2
    have hd (Y : Lattice) (p : Finset Lattice × Finset (EdgeOf Lattice)) : 0 ≤ d Y p := by
      have h := hk Y p.1 p.2
      dsimp [d]
      exact add_nonneg (mul_nonneg (by norm_num) h.a_nonneg)
        (mul_nonneg (by positivity) h.b_nonneg)
    have hdb (Y : Lattice) (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))) :
        ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * d Y p ≤ 3*A + 2*‖R.shift‖*B := by
      simp only [d, mul_add, Finset.sum_add_distrib]
      exact add_le_add (hab' Y S) (hbb' Y S _ (by positivity))
    exact affine_group_budget R hs d hd hdb haff

end SigmaModel.ChangeBudget
