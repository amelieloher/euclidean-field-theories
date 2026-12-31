module

public import YMFlow.M2.Proofs.TorusMoment.ETrans
public import YMFlow.M2.Proofs.TorusMoment.Moment
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Taylor.Taylor26

/-!
# The `E` part of the torus moment

The sets with `10 diam X ≤ P` contribute nothing (`key_moment`); the others are bounded by the weighted
sums of `|D²E_X|` over the sets of diameter at least `P/10` (the quantity of x.omission).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem restrX_atLink (X : Finset (Link (Torus L))) (e : Link (Torus L)) (he : e ∈ X) (ξ : Lie N) :
    Lib.Taylor.restrX X (atLink e ξ) = Pi.single (⟨e, he⟩ : X) ξ := by
  funext g
  simp only [Lib.Taylor.restrX, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, atLink,
    Pi.single_apply, Subtype.ext_iff]

theorem hessE_le_grp (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e f : Link (Torus L)) (ξ : Lie N) (hξ : ‖ξ‖ ≤ 1) :
    ENNReal.ofReal |hessE d X ![atLink e ξ, atLink f ξ]| ≤
      M2.grpCoef (d.E X) X 1 (![e, f] : Fin 2 → Link (Torus L)) := by
  by_cases he : e ∈ X
  · by_cases hf : f ∈ X
    · have h : ∀ i, (![e, f] : Fin 2 → Link (Torus L)) i ∈ X := by
        intro i; fin_cases i
        · exact he
        · exact hf
      unfold M2.grpCoef
      refine le_iSup_of_le h (le_iSup_of_le ![ξ, ξ] (le_iSup_of_le (by intro i; fin_cases i <;> exact hξ) ?_))
      rw [hessE_eq_derivX, restrX_atLink X e he, restrX_atLink X f hf, ← Real.enorm_eq_ofReal_abs]
      refine le_of_eq ?_
      congr 3
      funext i; fin_cases i <;> rfl
    · rw [(hessE_notMem d X f hf ξ (atLink e ξ)).1]; simp
  · rw [(hessE_notMem d X e he ξ (atLink f ξ)).2]; simp

theorem grp_notMem (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e f : Link (Torus L)) (he : e ∉ X) :
    M2.grpCoef (d.E X) X 1 (![e, f] : Fin 2 → Link (Torus L)) = 0 := by
  unfold M2.grpCoef
  rw [iSup_neg (fun h => he (h 0))]
  rfl

theorem sum_dir_le (g : Link (Torus L) → ℝ≥0∞) :
    ∑ y : Pt (Torus L), g (y, (1 : Dir)) ≤ ∑ f : Link (Torus L), g f := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ =>
    Finset.single_le_sum (f := fun i : Dir => g (y, i)) (fun _ _ => zero_le) (Finset.mem_univ _)

theorem grp_le_term (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e : Link (Torus L)) :
    ∑ f : Link (Torus L), M2.grpCoef (d.E X) X 1 (![e, f] : Fin 2 → Link (Torus L)) ≤
      ∑' es : Fin 1 → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ (1 : ℝ)) *
          M2.grpCoef (d.E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  let g : Link (Torus L) → (Fin 1 → Link (Torus L)) := fun f => ![f]
  have hg : Function.Injective g := fun f f' h => by simpa [g] using congrFun h 0
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hg _)
  refine ENNReal.tsum_le_tsum fun f => ?_
  have hc : (Fin.cons e (g f) : Fin (1 + 1) → Link (Torus L)) = ![e, f] := by
    funext i; fin_cases i <;> rfl
  simp only [hc]
  refine le_mul_of_one_le_left zero_le ?_
  rw [Real.rpow_one]
  exact ENNReal.one_le_ofReal.2 (by have := (tupleDiam (![e, f] : Fin 2 → Link (Torus L))).cast_nonneg (α := ℝ); linarith)

/-- The sum over the large sets of `|D²E_X|` at pairs of links of direction `2`. -/
theorem large_sum_le (d : AdmissibleData N c C Cj L α H) (B : ℝ) (ξ : Lie N) (hξ : ‖ξ‖ ≤ 1)
    (hOrd : ∀ e : Link (Torus L),
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X ∧ ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
        ∑' es : Fin 1 → Link (Torus L),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ (1 : ℝ)) *
            M2.grpCoef (d.E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ≤ ENNReal.ofReal B) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
      ∑ t : Pt (Torus L), ∑ y : Pt (Torus L),
        ENNReal.ofReal |hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ]| ≤
      (Fintype.card (Link (Torus L)) : ℝ≥0∞) * ENNReal.ofReal B := by
  set G := fun (X : Finset (Link (Torus L))) (e f : Link (Torus L)) =>
    M2.grpCoef (d.E X) X 1 (![e, f] : Fin 2 → Link (Torus L))
  have h1 : ∀ X, ∑ t : Pt (Torus L), ∑ y : Pt (Torus L),
      ENNReal.ofReal |hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ]| ≤
        ∑ e : Link (Torus L), ∑ f : Link (Torus L), G X e f := by
    intro X
    calc _ ≤ ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), G X (t, 1) (y, 1) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hessE_le_grp d X _ _ ξ hξ
      _ ≤ ∑ t : Pt (Torus L), ∑ f : Link (Torus L), G X (t, 1) f :=
          Finset.sum_le_sum fun t _ => sum_dir_le (fun f => G X (t, 1) f)
      _ ≤ _ := sum_dir_le (fun e => ∑ f : Link (Torus L), G X e f)
  refine (Finset.sum_le_sum fun X _ => h1 X).trans ?_
  rw [Finset.sum_comm]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  refine le_trans ?_ (hOrd e)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases he : e ∈ X
  · by_cases hl : ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)
    · rw [if_pos hl, if_pos ⟨he, hl⟩]
      exact grp_le_term d X e
    · rw [if_neg hl]; exact zero_le
  · have : ∑ f : Link (Torus L), G X e f = 0 :=
      Finset.sum_eq_zero fun f _ => grp_notMem d X e f he
    rw [this]
    split_ifs <;> exact zero_le

end YMFlow.M2.Proofs.TorusMoment
