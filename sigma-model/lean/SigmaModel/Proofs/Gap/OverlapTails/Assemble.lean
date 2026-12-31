module

public import SigmaModel.Proofs.Gap.OverlapTails.Chart

/-!
# Assembly of one trial, for `GapOverlapTails` (P2:L6084–6094)

The data of one split, the conclusion for one time, and the deduction of this conclusion from a
chart and a depth which describe the rectangle ahead, the prescribed end and the tapered strip.
-/

public section

namespace SigmaModel.GapOverlapTails

open Gap

variable {w : ℕ}

/-- The facts on one split which both the interval and the circle use. -/
structure Data (D : Rectangle w) (axis : Bool) (N b B : ℕ) (C c S : ℝ) : Prop where
  c_pos : 0 < c
  C_pos : 0 < C
  S_pos : 0 < S
  peaks : ∀ (n : ℕ) (z : ℤ), ∑ v ∈ Finset.range n, peak c z v ≤ S
  allowed : D.allowed
  longest : D.longest = N
  along : D.axisLength axis = N
  across_le : D.axisLength (!axis) ≤ N
  width : N ≤ w
  one_le : 1 ≤ B
  half : b < N / 2
  quarter : b + 1 ≤ N / 4
  far : C * ((N * D.axisLength (!axis) : ℕ) : ℝ) ^ 2 * Real.exp (-(c * B)) ≤ (N : ℝ) ^ (-11 : ℝ)

/-- The conclusion of `GapOverlapTails` for one split and one time, with `K` the constant of the
first exponential sum. -/
@[expose] def Goal [NeZero w] (D : Rectangle w) (axis fwd : Bool) (k b t B : ℕ) (C c K C₁ : ℝ) :
    Prop :=
  let h := D.axisLength (!axis)
  let E := Finset.univ \ D.sites
  let St := fun t => Finset.univ \ (D.ahead axis fwd k b t).sites
  ∃ (κ κ' : ℕ) (orientation : Bool) (t' : ℕ), D.trialLegal axis κ κ' (2 * B + 1) ∧
    (let ends := D.trialEnds axis κ κ' (2 * B + 1)
     St t = E ∪ (if orientation then ends.1 else ends.2)) ∧
    t' ≤ t + 4 * B ∧ St t ⊆ St t' ∧
    D.endAt axis (!fwd) k b ⊆ (D.ahead axis fwd k b t').sites ∧
    ∀ u : ℕ → ℕ, (∀ y < h, u y ≤ B ∧ (u y : ℝ) ≤ C₁ * Real.log (2 + h)) →
      (∑ y ∈ Finset.range h, Real.exp (-c * u y)) ≤ C₁ * Real.sqrt (Real.log (2 + h)) →
      let T₁ := D.tapered axis κ κ' B u
      ∃ T₂ A₁ B₁ B₂ : Finset (Site w w),
        (Disjoint (St t) T₁ ∧ Disjoint (St t) T₂ ∧ Disjoint T₁ T₂ ∧ T₁ ⊆ St t' ∧
            T₂ ⊆ St t') ∧
        (Disjoint A₁ B₁ ∧ Disjoint A₁ (St t ∪ T₁) ∧ A₁ ∪ B₁ ∪ (St t ∪ T₁) = Finset.univ ∧
          T₂ ⊆ A₁ ∧ (∀ x ∈ St t ∪ T₁, x ∉ B₁ → x ∈ E ∨ x ∈ T₁) ∧
          interaction C c A₁ B₁ ≤ K * C₁ * Real.sqrt (Real.log (2 + h))) ∧
        Disjoint (D.ahead axis fwd k b t').sites B₂ ∧
        (∀ x ∈ St t', x ∉ B₂ → x ∈ E ∨ x ∈ T₁ ∨ x ∈ T₂) ∧
        interaction C c (D.ahead axis fwd k b t').sites B₂ ≤ (D.longest : ℝ) ^ (-11 : ℝ)

/-- The conclusion for one split follows from a chart and a depth which describe its sets. -/
theorem assemble [NeZero w] {D : Rectangle w} {axis : Bool} {N b B : ℕ} {C c S : ℝ}
    (H : Data D axis N b B C c S) (G : Chart w N (D.axisLength (!axis))) (fwd : Bool)
    (k t κ κ' : ℕ) (o : Bool) (C₁ : ℝ) (δ : ℕ → ℤ) (za : Fin 3 → ℤ) (zb : ℕ → Fin 4 → ℤ)
    (F1 : ∀ μ ≤ B, ∀ v < N, ∀ v' < N, 0 < δ v → δ v' < -(μ : ℤ) →
      ∃ i j, (μ : ℤ) + |(v : ℤ) - za i| + |(v' : ℤ) - zb μ j| ≤ cyc w ((v : ℤ) - v'))
    (F2 : ∀ v < N, ∀ v' < N, (B : ℤ) < δ v → δ v' < 0 → B ≤ cyc w ((v : ℤ) - v'))
    (hD : D.sites = G.region fun _ _ => True)
    (hA : (D.ahead axis fwd k b t).sites = G.region fun v _ => -(B : ℤ) ≤ δ v)
    (hA' : (D.ahead axis fwd k b (t + (2 * B + 1))).sites = G.region fun v _ => (B : ℤ) < δ v)
    (hEnd : (if o then (D.trialEnds axis κ κ' (2 * B + 1)).1
      else (D.trialEnds axis κ κ' (2 * B + 1)).2) = G.region fun v _ => δ v < -(B : ℤ))
    (hT : ∀ u : ℕ → ℕ, (∀ y < D.axisLength (!axis), u y ≤ B) → D.tapered axis κ κ' B u =
      G.region fun v y => -(u y : ℤ) ≤ δ v ∧ δ v ≤ u y)
    (hlegal : D.trialLegal axis κ κ' (2 * B + 1))
    (hfin : D.endAt axis (!fwd) k b ⊆ G.region fun v _ => (B : ℤ) < δ v) :
    Goal D axis fwd k b t B C c (C * (36 * S ^ 3)) C₁ := by
  unfold Goal
  intro h E St
  have hSt : St t = Finset.univ \ G.region fun v _ => -(B : ℤ) ≤ δ v := by
    simp only [St, hA]
  have hSt' : St (t + (2 * B + 1)) = Finset.univ \ G.region fun v _ => (B : ℤ) < δ v := by
    simp only [St, hA']
  have hE : E = Finset.univ \ G.region fun _ _ => True := by
    simp only [E, hD]
  have hB := H.one_le
  refine ⟨κ, κ', o, t + (2 * B + 1), hlegal, ?_, by omega, ?_, hA' ▸ hfin, ?_⟩
  · intro ends
    have e : (if o then ends.1 else ends.2) = G.region fun v _ => δ v < -(B : ℤ) := hEnd
    rw [e, hSt, hE]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hx : x ∈ G.region fun _ _ => True
    · obtain ⟨v, hv, y, hy, -, rfl⟩ := (G.mem_region _ _).1 hx
      have key : ∀ P : ℕ → ℕ → Prop, G.pt v y ∈ G.region P ↔ P v y := by
        intro P
        refine ⟨fun hP => ?_, fun hP => (G.mem_region _ _).2 ⟨v, hv, y, hy, hP, rfl⟩⟩
        obtain ⟨v', hv', y', hy', hP', e⟩ := (G.mem_region _ _).1 hP
        obtain ⟨rfl, rfl⟩ := G.inj hv' hy' hv hy e
        exact hP'
      simp only [key, not_true, false_or, not_le]
    · have h1 : x ∉ G.region fun v _ => -(B : ℤ) ≤ δ v := fun h =>
        hx (G.region_mono (fun _ _ _ _ _ => trivial) h)
      exact iff_of_true h1 (.inl hx)
  · rw [hSt, hSt']
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (G.region_mono fun v _ _ _ h => by omega)
  · intro u hu hsum T₁
    have : NeZero w := inferInstance
    have huB : ∀ y < h, u y ≤ B := fun y hy => (hu y hy).1
    have hT₁ : T₁ = G.region fun v y => -(u y : ℤ) ≤ δ v ∧ δ v ≤ u y := hT u huB
    obtain ⟨s1, ⟨a1, a2, a3, a4, a5⟩, b1, b2⟩ := G.sets δ u B huB
    rw [← hSt, ← hSt', ← hT₁] at s1
    rw [← hSt, ← hT₁] at a2 a3
    rw [← hSt, ← hT₁, ← hE] at a5
    rw [← hA'] at b1
    rw [← hSt', ← hT₁, ← hE] at b2
    refine ⟨_, _, _, _, s1, ⟨a1, a2, a3, a4, a5, ?_⟩, b1, b2, ?_⟩
    · have hC := H.C_pos
      have hS := H.S_pos
      refine (G.near H.c_pos hC H.peaks δ u B huB za zb F1).trans ?_
      rw [mul_assoc (C * (36 * S ^ 3))]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    · rw [hA', H.longest]
      exact (G.far H.c_pos H.C_pos δ u B F2).trans H.far

end SigmaModel.GapOverlapTails
