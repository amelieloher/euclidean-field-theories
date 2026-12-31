module

public import YMFlow.M2.Proofs.Halving.Sample
public import YMFlow.Lib.Gaussian.Gaussian02

/-!
# x.halving: one pair `(e₂, e₃)` and one basis triple (10:308-334)

`|D³𝓡_m(B)(e₁,e₂,e₃)[X]| ≤ E|D³𝓡_{m'}(X_{m'})[A₁,A₂,A₃]| + (error of (e.telescope))`, and the
expectation is bounded by `lintegral_split` with the deterministic bound `sample_bound` off the bad
event and `sample_bnd` on it.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- **One pair and one basis triple**, for an abstract family of samples `X`. -/
theorem pair_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β' : ℝ} (R : WeaklyLocal N β') (X : Ω → Field ℤ (Lie N))
    {p : BlockParams} {c C : ℝ} {Km Kmj : Kern} {j n m' : ℕ}
    (hB : LiftAll.BodyOf p c C Km Kmj (Jmulti p m' n) j) (hc : 0 < c) (hC : 0 < C) (hb : 0 < p.b)
    (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) {ρ : ℝ} {KR F ag pb : ℝ≥0∞}
    (hKR : ∀ ω f0, ∑' q : Link ℤ × Link ℤ, tau R (X ω) f0 q.1 q.2 ≤ KR) (hKRf : KR ≠ ⊤)
    (hF : ∀ ω f0, ∑' q : Link ℤ × Link ℤ, ENNReal.ofReal ((1 + (ldist f0 q.1 : ℝ)) *
      (1 + (ldist f0 q.2 : ℝ))) * tauFar R (X ω) f0 q.1 q.2 ≤ F)
    (Bad : Link ℤ → Set Ω)
    (hgauge : ∀ ω, ∀ f ∈ bigY β' p.b j (es 1) ρ, ω ∉ Bad f →
      ∀ Z0 Z1 Z2 : Lie N, ‖Z0‖ ≤ 1 → ‖Z1‖ ≤ 1 → ‖Z2‖ ≤ 1 →
      ∀ (b' : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ), (∀ g, |b' g| ≤ ggOf C p.b j) →
        (∀ g, |grad ψ g| ≤ ggOf C p.b j) →
        ‖∑' q : Link ℤ × Link ℤ, b' q.1 * grad ψ q.2 * R.deriv (X ω) ![f, q.1, q.2] ![Z0, Z1, Z2]‖ₑ ≤ ag)
    (hP : ∀ f ∈ bigY β' p.b j (es 1) ρ, P (Bad f) ≤ pb)
    (hW : ∀ f ∈ bigY β' p.b j (es 1) ρ, AEMeasurable (fun ω => wlRowNorm R 2 (X ω) f 0) P)
    {d Tel : ℝ}
    (hd : |d - ∫ ω, pairing3 R (X ω) (slotFields p m' n es (Lib.Gaussian.bas as)) ∂P| ≤ Tel) :
    ‖d‖ₑ ≤ detE0 β' c C p.b j (es 1) ρ KR F ag +
        ∑ f ∈ bigY β' p.b j (es 1) ρ, detC1 β' C p.b j * ∫⁻ ω, wlRowNorm R 2 (X ω) f 0 ∂P +
        ENNReal.ofReal (colOf c C p.b j) * ENNReal.ofReal (C ^ j) * ENNReal.ofReal (C ^ j) * KR *
          ((bigY β' p.b j (es 1) ρ).card * pb) + ENNReal.ofReal Tel := by
  refine (enorm_le_of_tele hd).trans (add_le_add ?_ le_rfl)
  have e : ∀ ω, pairing3 R (X ω) (slotFields p m' n es (Lib.Gaussian.bas as)) =
      trip R (X ω) (Lib.Gaussian.bas as 0) (Lib.Gaussian.bas as 1) (Lib.Gaussian.bas as 2) (fun f => Jmulti p m' n f (es 0))
        (fun f => Jmulti p m' n f (es 1)) (fun f => Jmulti p m' n f (es 2)) :=
    fun ω => pairing3_trip R p m' n (X ω) es (Lib.Gaussian.bas as)
  simp_rw [e]
  refine lintegral_split (Bad := Bad) (fun ω hω => ?_) (fun ω => ?_) hW hP
  · exact sample_bound R (X ω) hB hc hC hb es as (hKR ω) hKRf (hF ω)
      fun f hf => hgauge ω f hf (hω f hf)
  · exact sample_bnd R (X ω) hB hc hb es as (hKR ω)

end YMFlow.M2.Proofs.Halving
