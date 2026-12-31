module

public import Phi44.Proofs.Foundations.GPPS.Switch.MicroscopicMass
public import Phi44.Proofs.Foundations.GPPS.Switch.Pairing
public import Phi44.Proofs.Foundations.GPPS.Switch.PairingTest
import all Phi44.Proofs.Foundations.GPPS.Switch.Pairing

/-! # Renormalized switching at a fixed projected total -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology symmDiff

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ}

private theorem microMarks_supported (U U' : Finset V) (ghost ghost' : Bool)
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) (O B : Moment V)
    (hB : ∀ x ∉ U', B x = 0) (hp : ghost' = false → Even (∑ x ∈ U', B x)) :
    microMarks U N ghost O B = microMarks U' N ghost' O B := by
  classical
  ext a
  obtain _ | ⟨x, i⟩ := a
  · have hs : (∑ x ∈ U, B x) = ∑ x ∈ U', B x :=
      (Finset.sum_subset hU fun x _ hx => hB x hx).symm
    rw [mem_microMarks_none, mem_microMarks_none, hs]
    cases ghost'
    · simp [Nat.not_odd_iff_even.mpr (hp rfl)]
    · simp [hg rfl]
  · simp only [mem_microMarks_some]
    by_cases hx : x ∈ U'
    · simp [hx, hU hx]
    · simp [hx, hB x hx]

private theorem microMarks_empty (U : Finset V) (ghost : Bool) :
    microMarks U N ghost 0 0 = ∅ := by
  classical
  ext a
  cases a with
  | none => simp
  | some z => obtain ⟨x, i⟩ := z; simp

private theorem eq_isingWeight_offset (U : Finset V) (ghost : Bool) (O A : Moment V)
    (hN : ∀ x ∈ U, O x + A x ≤ N)
    (K : Edge (Option (V × Fin N)) → ℝ≥0) (a : Current (Option (V × Fin N))) :
    by classical exact
      (if HasOffsetSources U O A a then bondWeight (cutCoupling K (microVolume U N) ghost) a
       else 0) = isingWeight (microVertices U N ghost) (microMarks U N ghost O A) K a := by
  classical
  have he (z : Option (V × Fin N)) : z ∈ microVertices U N ghost ↔
      z.elim (ghost = true) (· ∈ microVolume U N) := by
    cases z with
    | none => exact mem_microVertices_none U N ghost
    | some z =>
      rw [mem_microVertices_some]
      simp [microVolume]
  have hc : (fun e : Edge (Option (V × Fin N)) =>
      if ∀ z ∈ e, z ∈ microVertices U N ghost then K e else 0) =
      cutCoupling K (microVolume U N) ghost := by
    funext e
    unfold cutCoupling
    simp only [he]
  rw [isingWeight, hc]
  by_cases ha : Supported (microVolume U N) ghost a
  · simp only [isingSources_microMarks_iff U N ghost O A hN a ha, HasOffsetSources]
    by_cases h : ∀ x i, Odd (degree a (some (x, i))) ↔
      x ∈ U ∧ O x ≤ i.val ∧ i.val < O x + A x
    · simp only [h]
    · simp only [h, ite_false]
  · rw [bondWeight_zero_of_unsupported _ _ _ _ ha]
    simp

private theorem isingWeight_supported (U : Finset V) (ghost : Bool)
    (S : Finset (Option (V × Fin N))) (K : Edge (Option (V × Fin N)) → ℝ≥0)
    (a : Current (Option (V × Fin N)))
    (ha : isingWeight (microVertices U N ghost) S K a ≠ 0) :
    Supported (microVolume U N) ghost a := by
  classical
  by_contra hb
  have he (z : Option (V × Fin N)) : z ∈ microVertices U N ghost ↔
      z.elim (ghost = true) (· ∈ microVolume U N) := by
    cases z with
    | none => exact mem_microVertices_none U N ghost
    | some z => rw [mem_microVertices_some]; simp [microVolume]
  apply ha
  unfold isingWeight
  simp only [he]
  change (if IsingSources S a then bondWeight (cutCoupling K (microVolume U N) ghost) a
    else 0) = 0
  rw [bondWeight_zero_of_unsupported _ _ _ _ hb, ite_self]

private theorem normFactor_add (g lam : ℝ) (N : ℕ) (U : Finset V) (A B : Moment V) :
    normFactor g lam N U A * normFactor g lam N U B =
      normFactor g lam N U (A + B) * normFactor g lam N U 0 := by
  unfold normFactor
  simp only [Pi.add_apply, Finset.sum_add_distrib, pow_add, Pi.zero_apply, Finset.sum_const_zero,
    pow_zero, div_eq_mul_inv, one_mul]
  ac_rfl

/-- All projected decompositions of a fixed total, with the tested microscopic
weights still inside each lift sum. -/
@[expose] public noncomputable def microscopicSlice (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0) (q : Current (Option V)) (A O B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q},
    ∑' (a : Current (Option (V × Fin N))) (b : Current (Option (V × Fin N))),
      scaledLiftWeight g lam U ghost K 0 A p.val.1 a *
        scaledLiftWeight g lam U ghost K' O B p.val.2 b *
        F (microReader U ghost (A + B) (a + b))

/-- The slice can be taken directly at the microscopic total. -/
public theorem microscopicSlice_eq (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0) (q : Current (Option V)) (A O B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) :
    by classical exact
      microscopicSlice g lam N U ghost K K' q A O B F =
        (normFactor g lam N U A * normFactor g lam N U B) *
          ∑' (a : Current (Option (V × Fin N))) (b : Current (Option (V × Fin N))),
            (if HasOffsetSources U 0 A a then
              bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) a else 0) *
            (if HasOffsetSources U O B b then
              bondWeight (cutCoupling (microCoupling g lam N K') (microVolume U N) ghost) b else 0) *
            (if project (a + b) = q then F (microReader U ghost (A + B) (a + b)) else 0) := by
  classical
  unfold microscopicSlice
  rw [ENNReal.tsum_comm]
  have he (a : Current (Option (V × Fin N))) :
      (∑' (p : {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q})
          (b : Current (Option (V × Fin N))),
        scaledLiftWeight g lam U ghost K 0 A p.val.1 a *
          scaledLiftWeight g lam U ghost K' O B p.val.2 b *
          F (microReader U ghost (A + B) (a + b))) =
      ∑' (b : Current (Option (V × Fin N)))
        (p : {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q}),
        scaledLiftWeight g lam U ghost K 0 A p.val.1 a *
          scaledLiftWeight g lam U ghost K' O B p.val.2 b *
          F (microReader U ghost (A + B) (a + b)) := ENNReal.tsum_comm
  simp_rw [he]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  simp only [scaledLiftWeight, projectsTo_iff_eq, map_add]
  by_cases ha : HasOffsetSources U 0 A a
  · by_cases hb : HasOffsetSources U O B b
    · simp only [ha, hb, true_and, ite_true]
      by_cases h : project a + project b = q
      · let p : {p : Current (Option V) × Current (Option V) // p.1 + p.2 = q} :=
          ⟨(project a, project b), h⟩
        rw [ite_eq_left h, tsum_eq_single p]
        · change _ = _
          simp only [p, ite_true]
          ac_rfl
        · intro z hz
          have hne : ¬ (z.val.1 = project a ∧ z.val.2 = project b) :=
            fun he => hz (Subtype.ext (Prod.ext he.1 he.2))
          by_cases h₁ : z.val.1 = project a <;> by_cases h₂ : z.val.2 = project b
          · exact (hne ⟨h₁, h₂⟩).elim
          · simp [h₂]
          · simp [h₁]
          · simp [h₁]
      · rw [ite_eq_right h]
        simp only [mul_zero]
        apply ENNReal.tsum_eq_zero.mpr
        intro z
        by_cases h₁ : z.val.1 = project a <;> by_cases h₂ : z.val.2 = project b
        · exact (h (h₁ ▸ h₂ ▸ z.property)).elim
        · simp [h₂]
        · simp [h₁]
        · simp [h₁]
    · simp [hb]
  · simp [ha]

/-- The selected projected total has the same normalized tested mass before
and after microscopic switching. The right-hand test includes the pairing
indicator in the smaller graph. -/
public theorem microscopicSlice_switch (hsw : GPPSIsingSwitching.Stmt)
    (g lam : ℝ) (U U' : Finset V) (hU : U' ⊆ U) (ghost ghost' : Bool)
    (hg : ghost' = true → ghost = true) (A B : Moment V)
    (hB : ∀ x ∉ U', B x = 0) (hBp : ghost' = false → Even (∑ x ∈ U', B x))
    (hN : ∀ x ∈ U, A x + B x ≤ N)
    (K : Edge (Option V) → ℝ≥0) (q : Current (Option V))
    (F : TangledGraph V (Port V) → ℝ≥0∞) {C : ℝ≥0} (hF : ∀ G, F G ≤ C) :
    by classical exact
      microscopicSlice g lam N U ghost K (cutCoupling K U' ghost') q A A B F =
      (microscopicSlice g lam N U ghost K (cutCoupling K U' ghost') q (A + B) 0 0
        (fun G => if TangledPairing U' ghost' A B G.adj then F G else 0)) := by
  classical
  let S := microMarks U N ghost 0 A
  let T := microMarks U' N ghost' A B
  let K' := cutCoupling K U' ghost'
  let k := microCoupling g lam N K
  let k' := microCoupling g lam N K'
  let P := paddedBonds (N := N) U' ghost'
  let W := microVertices U N ghost
  let G (a : Current (Option (V × Fin N))) :=
    if project a = q then F (microReader U ghost (A + B) a) else 0
  have hh : ∀ a, G a ≤ (C : ℝ≥0∞) := by
    intro a
    unfold G
    split
    · exact hF _
    · exact bot_le
  have hS : S ⊆ W := microMarks_subset U N ghost 0 A
  have hT : T ⊆ W := (microMarks_subset U' N ghost' A B).trans (microVertices_mono hU hg)
  have hk : restrictCoupling P k = k' := (microCoupling_cut g lam N U' ghost' K).symm
  have hs :
      (letI : DecidableEq (Option (V × Fin N)) := fun a b => Classical.propDecidable (a = b)
       S ∆ T) = microMarks U N ghost 0 (A + B) := by
    calc
      _ = S ∆ T := by ext z; simp only [Finset.mem_symmDiff]
      _ = _ := microMarks_switch hU hg hB hBp
  have ht : T = microMarks U N ghost A B := (microMarks_supported U U' ghost ghost' hU hg A B hB hBp).symm
  have hA (x : V) (hx : x ∈ U) : 0 + A x ≤ N := by have := hN x hx; omega
  have hz (x : V) (_ : x ∈ U) : (0 : Moment V) x + (0 : Moment V) x ≤ N := by simp
  have hf := ising_switch_masked hsw P W S T hS hT k G hh
  rw [hk] at hf
  rw [microscopicSlice_eq, microscopicSlice_eq, ← normFactor_add]
  simp only [add_zero]
  congr 1
  simp_rw [eq_isingWeight_offset U ghost 0 A hA, eq_isingWeight_offset U ghost A B hN,
    ← ht, eq_isingWeight_offset U ghost 0 (A + B)
      (fun x hx => by simpa only [Pi.zero_apply, Pi.add_apply, zero_add] using hN x hx),
    eq_isingWeight_offset U ghost 0 0 hz, microMarks_empty]
  change (∑' (a : Current (Option (V × Fin N))) (b : Current (Option (V × Fin N))),
    isingWeight W S k a * isingWeight W T k' b * G (a + b)) = _
  rw [hf]
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  rw [hs]
  change isingWeight W (microMarks U N ghost 0 (A + B)) k a * isingWeight W ∅ k' b *
      (if IsingPairing W T (restrictBonds P (a + b)) then G (a + b) else 0) =
    isingWeight W (microMarks U N ghost 0 (A + B)) k a * isingWeight W ∅ k' b *
      (if project (a + b) = q then
        if TangledPairing U' ghost' A B (microReader U ghost (A + B) (a + b)).adj then
          F (microReader U ghost (A + B) (a + b)) else 0 else 0)
  by_cases ha : isingWeight W (microMarks U N ghost 0 (A + B)) k a = 0
  · simp only [ha, zero_mul]
  by_cases hb : isingWeight W ∅ k' b = 0
  · simp only [hb, mul_zero, zero_mul]
  have hq : Supported (microVolume U N) ghost (a + b) := by
    intro e he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact isingWeight_supported U ghost _ k a ha e h
    · exact isingWeight_supported U ghost ∅ k' b hb e h
  have hp := ising_pairing_reader U U' ghost ghost' hU hg A B (fun x hx => hN x (hU hx)) (a + b) hq
  simp only [P, W, T, hp, G]
  by_cases he : project (a + b) = q <;>
    by_cases hf : TangledPairing U' ghost' A B (microReader U ghost (A + B) (a + b)).adj <;>
      simp only [he, hf, ite_true, ite_false, mul_zero]

end Phi44.Proofs.GPPS.Switch
