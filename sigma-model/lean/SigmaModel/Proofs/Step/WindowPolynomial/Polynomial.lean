module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Step.Expectation.Degree
public import SigmaModel.Proofs.Step.WindowPolynomial.PoleExclusion
public import SigmaModel.Proofs.Step.WindowPolynomial.FiniteCoefficients

/-! # FormalWindowPolynomial (L1949–L1963)
Degree in non-pole legs bounds each nonzero exponent, and the window bounds their support. -/

public section

namespace SigmaModel

namespace WindowPolynomial

open Classical

private theorem exponent_le_degree {G G' : Type} (m : Sym2 (Leg G G') →₀ ℕ)
    (s : Sym2 (Leg G G')) (hs : s ≠ s(Leg.pole, Leg.pole)) : m s ≤ legDegree m := by
  let w : Leg G G' → ℕ := fun a => match a with
    | .pole => 0
    | _ => 1
  let wt (t : Sym2 (Leg G G')) := t.lift ⟨fun a b => w a + w b, fun _ _ => add_comm _ _⟩
  have hw : 1 ≤ wt s := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      cases a <;> cases b <;> simp_all [wt, w]
  by_cases hm : m s = 0
  · simp [hm]
  · change m s ≤ ∑ t ∈ m.support, m t * wt t
    exact (Nat.le_mul_of_pos_right _ hw).trans
      (Finset.single_le_sum (fun t _ => Nat.zero_le (m t * wt t))
        (Finsupp.mem_support_iff.mpr hm))

private theorem window_bounded {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (Y : G') (j : ℕ) (J : Finset (Leg G G')) :
    ∃ b : Sym2 (Leg G G') →₀ ℕ,
      ∀ m, MvPowerSeries.coeff m ((I.term j Y).inWindow J) ≠ 0 → m ≤ b := by
  classical
  let S := (J ×ˢ J).image fun p => s(p.1, p.2)
  let b : Sym2 (Leg G G') →₀ ℕ := ∑ s ∈ S, Finsupp.single s (j + 2)
  refine ⟨b, ?_⟩
  intro m hm
  change (if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then
    MvPowerSeries.coeff m (I.term j Y) else 0) ≠ 0 at hm
  split_ifs at hm with hw <;> try contradiction
  have ht := hm
  have hd := (FormalDegree.proof G G' I Y m).1 (j + 2) ht
  have hp := term_pole_excluded I Y j m ht
  intro s
  by_cases hs : m s = 0
  · simp [hs]
  · have hmem : s ∈ m.support := Finsupp.mem_support_iff.mpr hs
    have hS : s ∈ S := by
      induction s using Sym2.inductionOn with
      | _ a b =>
        exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr
          ⟨hw _ hmem _ (Sym2.mem_mk_left _ _), hw _ hmem _ (Sym2.mem_mk_right _ _)⟩, rfl⟩
    have hne : s ≠ s(Leg.pole, Leg.pole) := fun he => hs (by rw [he]; exact hp)
    have hdeg := (exponent_le_degree m s hne).trans hd
    calc
      m s ≤ j + 2 := hdeg
      _ = Finsupp.single s (j + 2) s := by simp
      _ ≤ b s := by
        simp only [b, Finset.sum_apply']
        exact Finset.single_le_sum (fun t _ => Nat.zero_le (Finsupp.single t (j + 2) s)) hS

end WindowPolynomial

theorem FormalWindowPolynomial.proof : FormalWindowPolynomial.Stmt := by
  intro G G' _ _ I Y j J _
  obtain ⟨b, hb⟩ := WindowPolynomial.window_bounded I Y j J
  exact WindowPolynomial.exists_polynomial_of_coeff_le _ b hb

end SigmaModel
