module

public import SigmaModel.Proofs.Spin.JetRows.Basic

/-!
# A common family of harmonic coefficients
L3475 and L3479–L3482. Choose the coefficients of all five Taylor terms
at one exponential rate and with one uniform budget.
-/

public section

namespace SigmaModel.SpinSource

/-- One ordered polynomial family represents all the harmonic chart coefficients
on the uncut region, with a common exponential weight. -/
theorem harmonic_coefficient_family (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ 0 < C₀ ∧
      ∀ {X : Type} [Fintype X] (dist : X → X → ℝ) (o : X) (e : Sph n) (σ : ℝ), 0 < σ →
        (∀ x, 0 ≤ dist o x) →
        ∀ p : X → ℝ, (∑ x, p x) = 1 →
        (∑ x, Real.exp (η * dist o x) * |p x|) ≤ K →
        ∃ A : ∀ m : Fin 5, (Fin l → Fin n) → (Fin m.val → X × Fin n) → ℝ,
          (∀ m j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
            spinWickEval (A m j) z = spinHarmonicJet (l := l) e σ p m.val z j) ∧
          ∀ m j, (∑ v, |A m j v| * Real.exp (η₀ * ∑ i, dist o (v i).1)) ≤ C₀ := by
  classical
  have H (m : Fin 5) := SpinHarmonicJetRows.proof n l m.val hn hl (by omega) η K hη hK
  choose rate C hrate hC hrep using H
  let R := Finset.univ.image rate
  have hR : R.Nonempty := ⟨rate 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let η₀ := R.min' hR
  let C₀ := ∑ m, C m
  have hη₀ : 0 < η₀ := by
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
    change rate m = η₀ at hm
    rw [← hm]
    exact hrate m
  have hηle (m : Fin 5) : η₀ ≤ rate m :=
    Finset.min'_le R _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
  have hCle (m : Fin 5) : C m ≤ C₀ :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ m)
  refine ⟨η₀, C₀, hη₀, (hC 0).trans_le (hCle 0), ?_⟩
  intro X _ dist o e σ hσ hd p hp hmass
  have hpol (m : Fin 5) (j : Fin l → Fin n) :=
    hrep m dist o e σ hσ hd p p hp hp hmass hmass j
  choose A B hA hAbound hAB using hpol
  refine ⟨A, fun m j z hz => (hA m j z hz).1, fun m j => ?_⟩
  refine (Finset.sum_le_sum fun v _ => ?_).trans ((hAbound m j).trans (hCle m))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (hηle m) (Finset.sum_nonneg fun i _ => hd _)

end SigmaModel.SpinSource
