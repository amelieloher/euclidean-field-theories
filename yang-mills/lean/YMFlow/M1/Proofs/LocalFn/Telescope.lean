module

public import YMFlow.M1.Proofs.LocalFn.Chain
public import YMFlow.M1.Proofs.LocalFn.Tele

/-!
# LocalFn, helper: Step 2 of the note, the telescoping sum over the `I` steps
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem chain_bound (F : Flow K) (β c₁ : ℝ) (X₀ : Lie N) (M I : ℕ)
    (hdef : ∀ m ≤ M + I + 1, F.Def m) (Q : ℕ → Poly N 4) {ν cn E : ℝ} (hν : 0 ≤ ν) (hcn : 0 < cn)
    (hE0 : 0 ≤ E) (hQw : ∀ n ≤ I, (Q n).wnorm ν ≤ ENNReal.ofReal cn)
    (hJ : ∀ n < I, ∀ B : Field ℤ (Lie N), GrowsPoly B →
      Jexp K.params (M + n) 1 (Q n) B = (Q (n + 1)).eval B)
    (hBm : ∀ n ≤ I, Measurable (Bfield (F.βs (M + n)) c₁ X₀ (Backstep.radiusY F β) :
      Field (Torus (F.side (M + n))) (SU N) → Field ℤ (Lie N)))
    {Cb : ℕ → ℝ} (hbd : ∀ n ≤ I, ∀ (U : Field (Torus (F.side (M + n))) (SU N)) (e : Link ℤ),
      ‖Bfield (F.βs (M + n)) c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ Cb n)
    (hE : ∀ n (hn : n < I), Backstep.lhs F β c₁ X₀ (M + n) (hdef (M + n + 1) (by omega))
      (polySc cn⁻¹ (Q n)) ≤ ENNReal.ofReal E) :
    |(∫ U, (Q 0).eval (Bfield (F.βs M) c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law M (hdef M (by omega)))) -
        ∫ U, (Q I).eval (Bfield (F.βs (M + I)) c₁ X₀ (Backstep.radiusY F β) U)
          ∂(F.law (M + I) (hdef (M + I) (by omega)))| ≤ I * (cn * E) := by
  classical
  let a : ℕ → ℝ := fun n => if h : F.Def (M + n) then
    ∫ U, (Q n).eval (Bfield (F.βs (M + n)) c₁ X₀ (Backstep.radiusY F β) U) ∂(F.law (M + n) h) else 0
  have ha : ∀ n (hn : n ≤ I), a n = ∫ U, (Q n).eval (Bfield (F.βs (M + n)) c₁ X₀ (Backstep.radiusY F β) U)
      ∂(F.law (M + n) (hdef (M + n) (by omega))) := fun n hn => dif_pos _
  have hstep : ∀ n < I, |a n - a (n + 1)| ≤ cn * E := by
    intro n hn
    rw [ha n hn.le, ha (n + 1) hn]
    exact step_bound (F := F) β c₁ X₀ (M + n) (hdef (M + n + 1) (by omega)) hν hcn (Q n) (Q (n + 1))
      (hQw n hn.le) (hQw (n + 1) hn) (hJ n hn) (hBm n hn.le) (hBm (n + 1) hn) (hbd n hn.le)
      (hbd (n + 1) hn) hE0 (hE n hn)
  have := tele_real a (cn * E) I hstep I le_rfl
  rwa [ha 0 (by omega), ha I le_rfl] at this

end YMFlow.M1.LocalFn
