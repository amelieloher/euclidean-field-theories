module

public import SigmaModel.Proofs.Count.TransferCover.AffineJet
public import SigmaModel.Defs.Exp.Selections

/-! Pointwise budgets for coefficients in the finite join (L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

variable {n : ℕ} {G : Type} [AddCommGroup G]

theorem CountRemainder.value_le_smoothNorm {T : Periods G} {M r : ℕ} {u p B : ℝ}
    (F : TermFamily ℂ n G) (hu : 0 < u) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hF : CountRemainder.smoothNorm T r M u p F ≤ ENNReal.ofReal B)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)
    (hV : T.Short u E V) : ‖F Y P E V‖ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine (CountRemainder.value_le_jet (r := r) (o := Y) (E := E)
    (F Y P E) hu V (fun e he => by linarith [hV e he])).trans ?_
  let f (k : Finset G × Finset (EdgeOf G)) :=
    ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      CountRemainder.jet T r u Y k.2 (F Y k.1 k.2)
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (p * T.load M P)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  exact (le_mul_of_one_le_left' h1).trans
    ((ENNReal.le_tsum (f := f) (P, E)).trans ((le_iSup _ Y).trans hF))

theorem CountRemainder.value_le_coverNorm {T : Periods G} {M : ℕ} {p B : ℝ}
    (F : WeightFamily ℂ n G) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hF : CountRemainder.coverNorm T M p F ≤ ENNReal.ofReal B)
    (P : Finset G) (hP : P.Nonempty) (E : Finset (EdgeOf G)) (V : Config G n) :
    ‖F P E V‖ ≤ B := by
  classical
  obtain ⟨x, hx⟩ := hP
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ofReal_norm]
  let f (k : Finset G × Finset (EdgeOf G)) :=
    if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      (⨆ q, ‖F k.1 k.2 q‖ₑ) else 0
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (p * T.load M P)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have h2 : ‖F P E V‖ₑ ≤ f (P, E) := by
    simp only [f, hx, ite_true]
    exact (le_iSup (fun q => ‖F P E q‖ₑ) V).trans (le_mul_of_one_le_left' h1)
  exact h2.trans ((ENNReal.le_tsum (f := f) (P, E)).trans ((le_iSup _ x).trans hF))

/-- A site majorant bounds each coefficient with nonempty support. -/
theorem SiteLe.value_le {I : Type} {T : Periods G} {M : ℕ} {s B : ℝ}
    {supp : I → Finset G} {a : I → ℝ} (h : SiteLe T M s supp a B) (hs : 0 ≤ s)
    (i : I) (hi : (supp i).Nonempty) (ha : 0 ≤ a i) : a i ≤ B := by
  classical
  obtain ⟨x, hx⟩ := hi
  have hh := h x {i} (by simpa)
  rw [Finset.sum_singleton] at hh
  exact (le_mul_of_one_le_left ha (Real.one_le_exp (by positivity))).trans hh

end SigmaModel


