module

public import SigmaModel.Statements.Step.Assembly

/-!
# Short-orbit contraction and the nominal strength domain

l.step.contract/short, L1824–L1869, and l.step.restore/low, L2081–L2092.
-/

@[expose] public section

namespace SigmaModel

private theorem jetLe_of_orders {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    {A : ℝ} (hr : r ≤ 8) (hA : 0 ≤ A) (h : ∀ j ≤ r, T.JetOrderLe j u o E f A) :
    T.JetLe r u o E f (9 * A) := by
  refine ⟨fun _ => A, ?_, fun j hj => h j hj⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r + 1 ≤ 9 by omega)) hA

private theorem jetLe_of_split {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r : ℕ} {u : ℝ} {o : G} {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    {C₁ C₂ d N : ℝ} (hr : r ≤ 8) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hd : 0 ≤ d) (hN : 0 ≤ N)
    (hlo : ∀ j ≤ r, j ≤ 3 → T.JetOrderLe j u o E f (C₁ / d * N))
    (hhi : ∀ j ≤ r, 4 ≤ j → T.JetOrderLe j u o E f (C₂ / d * N)) :
    T.JetLe r u o E f (9 * (C₁ + C₂) / d * N) := by
  have e : 9 * (C₁ + C₂) / d * N = 9 * ((C₁ + C₂) / d * N) := by ring
  rw [e]
  refine jetLe_of_orders hr (mul_nonneg (div_nonneg (add_nonneg h₁ h₂) hd) hN) ?_
  intro j hj V hV Z hZ
  by_cases hj' : j ≤ 3
  · exact (hlo j hj hj' V hV Z hZ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right h₂) hd) hN)
  · have h4 : 4 ≤ j := by omega
    exact (hhi j hj h4 V hV Z hZ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left h₁) hd) hN)

section Combine

variable {n : ℕ} {Cl : StepClass}
  {P Q : ∀ {𝕜 : Type} [RCLike 𝕜], StepData → ℕ → Lattice → Finset Lattice →
    Finset (EdgeOf Lattice) → (Config Lattice n → 𝕜) → ℝ → Prop}

private theorem ForShortOrbit.and (hn : 2 ≤ n) (hp : ForShortOrbit n Cl P)
    (hq : ForShortOrbit n Cl Q) :
    ForShortOrbit n Cl fun X r x S E f N => P X r x S E f N ∧ Q X r x S E f N := by
  have same : ∀ {R : StepData → Prop}, IsMonotoneBound (fun _ _ X => R X) :=
    fun _ _ _ _ _ _ _ _ _ h => h
  exact Uniformly.mono hn (Uniformly.and hn hp hq same same) fun _ _ _ _ _ h
    hu 𝕜 _ r hr x S E f N ht hs ha =>
      ⟨h.1 hu 𝕜 r hr x S E f N ht hs ha, h.2 hu 𝕜 r hr x S E f N ht hs ha⟩

private theorem ForShortOrbit.mono (hn : 2 ≤ n) (hp : ForShortOrbit n Cl P)
    (h : ∀ {𝕜 : Type} [RCLike 𝕜] (X : StepData) (r : ℕ) (x : Lattice) (S : Finset Lattice)
      (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜) (N : ℝ),
      0 < X.u → r ≤ 8 → Periods.plane.IsTermAt r X.u x S E f N →
        P X r x S E f N → Q X r x S E f N) : ForShortOrbit n Cl Q :=
  Uniformly.mono hn hp fun _ _ X _ _ hp hu 𝕜 _ r hr x S E f N ht hs ha =>
    h X r x S E f N hu (by rcases hr with rfl | rfl <;> decide) ht (hp hu 𝕜 r hr x S E f N ht hs ha)

end Combine

/-- Combine the short-orbit support and both jet ranges at common scale thresholds. -/
theorem movedOrbit (hS : MovedOrbitSupport.Stmt) (hLo : MovedOrbitJets.At true)
    (hHi : MovedOrbitJets.At false) : MovedOrbit.Stmt := by
  intro n Cl hn hCl
  have hn2 : 2 ≤ n := by omega
  obtain ⟨C₁, hC₁, hLo⟩ := hLo n Cl hn hCl
  obtain ⟨C₂, hC₂, hHi⟩ := hHi n Cl hn hCl
  have hw := (hS n Cl hn hCl).and hn2 (hLo.and hn2 hHi)
  refine ⟨9 * (C₁ + C₂), by positivity, hw.mono hn2 ?_⟩
  intro 𝕜 _ X₀ r x Q E f N hu hr hT ⟨⟨⟨hs, hsm⟩, _⟩, hlo, hhi⟩
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hN := hT.bound.2.nonneg hu
  have hd : 0 ≤ (X₀.g.side : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) _
  refine ⟨hs, hsm, jetLe_of_split hr hC₁.le hC₂.le hd hN ?_ ?_⟩
  · exact hlo
  · exact hhi

/-- Put the nominal output strength in the domain of the polynomial estimates, before
bounding the tails of the nominal family. -/
theorem nominalStrengthDomain (hI : StepIncrementBound.Stmt) (hS : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X => |X.increment n| ≤ X.b / 4 :=
  Uniformly.step hS hn (hI n Cl hn hCl) id id (fun _ K => 4 * K) (fun _ K => K)
    (fun _ _ hK => hK) fun _ K _ _ hL hi =>
      hL.nominal_close hi (le_max_right 1 (4 * K))

/-- The disk contraction implies the ordinary contraction with identical constants. -/
theorem contract_of_disk (h : Contract.At true) : Contract.At := by
  intro n Cl s hn hCl hs
  obtain ⟨Cs, hCs, h⟩ := h n Cl s hn hCl hs
  exact ⟨Cs, hCs, h.forOrdinary (by omega)⟩

end SigmaModel


