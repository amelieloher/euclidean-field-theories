module

public import SigmaModel.Proofs.Cal.Trace.Rank
public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Closed.CalPosteriorAgreement
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Closed.CalPosteriorCovariance

/-!
# CalTrace, P2:L5130–5157

The Fischer components of the first monomial are matched at constant fields
and removed along the ancestor line. The bounds on the other factors use the
actual posterior law at the coarser level.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory Compact Stiff Cal CalTrace Bg

noncomputable section

private theorem eval_rescaled_sum {n : ℕ} {I : Type*} [Fintype I]
    (ρ : I → ℝ) (Q : I → MvPolynomial (Fin n) ℝ) (u : Amb n) :
    MvPolynomial.eval (fun h => u h) (∑ j, ρ j • Q j) =
      ∑ j, ρ j * MvPolynomial.eval (fun h => u h) (Q j) := by
  simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C]

private theorem assemble_fischer {n d : ℕ} {a : Fin n →₀ ℕ}
    (B : ∀ j : Fin (d/2+1), Tensor n (d-2*j.val) →L[ℝ] ℝ)
    (Q : Fin (d/2+1) → MvPolynomial (Fin n) ℝ) (ρ : Fin (d/2+1) → ℝ)
    (heval : ∀ j u, MvPolynomial.eval (fun h => u h) (Q j) =
      B j (spinHarmonic (projection n (d-2*j.val)) (normalization n (d-2*j.val)) u))
    (hF : ∀ u : Amb n, ‖u‖^2 * monomialValue a u =
      ∑ j, ‖u‖^(2*j.val+2) * MvPolynomial.eval (fun h => u h) (Q j)) (u : Amb n) :
    ‖u‖^2 * monomialValue a u - MvPolynomial.eval (fun h => u h) (∑ j, ρ j • Q j) =
      ∑ j, B j (matchedTensor (projection n (d-2*j.val)) (normalization n (d-2*j.val))
        (2*j.val+2) (ρ j) u) := by
  rw [hF, eval_rescaled_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heval, matchedTensor, map_sub, map_smul, radialTensor, radialTensor, pow_zero, one_smul,
    map_smul]
  rfl

/-- Trace removal from the harmonic decomposition, with the open reverse-law estimates
supplied by their statement names. P2:L5130–5157. -/
theorem CalTrace.proof_of (moments : CalScalarMoments.Stmt)
    (controlled : CalScalarControlled.Stmt) (cancel : CalCancel.Stmt) : CalTrace.Stmt := by
  unfold CalTrace.Stmt
  refine Cal.forLargeRules_mono (fun r hr ⟨I⟩ => ?_)
    (inputs_of CalBonds.proof moments controlled cancel CalPosteriorAgreement.proof
      CalPosteriorCovariance.proof)
  classical
  refine ⟨I.H₀, I.hH₀, fun H hH a₀ ha₀ M hM => ?_⟩
  obtain ⟨K, hK, hF⟩ := uniform_fischer r.n a₀ hr.1
  let J := {p : Fin (a₀+1) × Fin (a₀+1) // p.2.val + p.1.val ≤ a₀}
  have hj (p : J) := rank_bound I hr hH (show 0 < a₀ by omega) p.2 hK hM
  unfold RankBound at hj
  choose C A hC hA N h using hj
  let Csum := 1 + ∑ p : J, C p
  let Asum := 1 + ∑ p : J, A p
  have hCsum : 0 < Csum := by
    have h0 : (0 : ℝ) ≤ ∑ p : J, C p := Finset.sum_nonneg fun p _ => (hC p).le
    dsimp [Csum]
    linarith
  have hAsum : 0 < Asum := by
    have h0 : (0 : ℝ) ≤ ∑ p : J, A p := Finset.sum_nonneg fun p _ => (hA p).le
    dsimp [Asum]
    linarith
  have hCmax (p : J) : C p ≤ Csum :=
    (Finset.single_le_sum (fun p' _ => (hC p').le) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hAmax (p : J) : A p ≤ Asum :=
    (Finset.single_le_sum (fun p' _ => (hA p').le) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left zero_le_one)
  let Cfinal := (a₀+1 : ℕ) * (3*K + Csum)
  refine ⟨Cfinal, Asum, by dsimp [Cfinal]; positivity, hAsum, Finset.univ.sup N,
    fun s hs D hSH E hE i hi x a ha => ?_⟩
  have hb : 1 ≤ D.b i.val := ((I.hH₀.trans hH).trans_eq hSH.symm).trans
    ((clock_bounds hE).2.2.1 i.val (by omega))
  let d := monomialDegree a
  rw [← hE.1.1] at hF
  obtain ⟨B, Q, hQ, heval, hF⟩ := hF d (by dsimp [d]; omega) a rfl
  let pair (j : Fin (d/2+1)) : J := by
    have hj : 2*j.val ≤ d := by have := j.isLt; omega
    have hda : d + 2 ≤ a₀ := by dsimp [d]; omega
    exact ⟨(⟨d-2*j.val, by omega⟩, ⟨2*j.val+2, by omega⟩), by dsimp; omega⟩
  have hj₀ (p : J) : N p ≤ depth i :=
    (Finset.le_sup (f := N) (Finset.mem_univ p)).trans hi
  have hcomp (j : Fin (d/2+1)) := h (pair j) hSH hE i (hj₀ (pair j)) x
  choose ρ hρ hcomp using hcomp
  refine ⟨∑ j, ρ j • Q j, ?_, ?_, fun t ht xs α hx _ hα hsep ν hν => ?_⟩
  · exact (scaled_fischer_polynomial (fun j => (hQ j).2.2) (fun j => (hQ j).2.1) hρ).1
  · refine (scaled_fischer_polynomial (fun j => (hQ j).2.2) (fun j => (hQ j).2.1) hρ).2.trans ?_
    have hda : d/2+1 ≤ a₀+1 := by dsimp [d]; omega
    exact mul_le_mul (by exact_mod_cast hda) (le_add_of_nonneg_right hCsum.le)
      (by positivity) (by positivity)
  · have := fromEnd_prob hE hν.1
    let g : Level s true 0 → ℝ := otherMonomials D i xs α
    let f (j : Fin (d/2+1)) (q : Level s true 0) :=
      B j (matchedTensor (projection s.n (d-2*j.val)) (normalization s.n (d-2*j.val))
        (2*j.val+2) (ρ j) (readout D i x q)) * g q
    have hfi (j : Fin (d/2+1)) : Integrable (fun z : Run s true => f j z.q) (E.fromEnd ν) :=
      integrable_micro (((B j).continuous.comp
        (continuous_matchedTensor.comp (continuous_readout i x))).mul
        (continuous_otherMonomials xs α)) _
    have he (z : Run s true) :
        (‖z.U D i x‖^2 * monomialValue a (z.U D i x) -
          MvPolynomial.eval (fun k => z.U D i x k) (∑ j, ρ j • Q j)) *
          (∏ h ∈ Finset.univ.erase (0 : Fin (t+1)), monomialValue (α h) (z.U D i (xs h))) =
          ∑ j, f j z.q := by
      let u := readout D i x z.q
      change (‖u‖^2 * monomialValue a u - MvPolynomial.eval (fun k => u k)
        (∑ j, ρ j • Q j)) * g z.q = _
      rw [assemble_fischer B Q ρ heval hF u, Finset.sum_mul]
    dsimp only
    simp_rw [he]
    refine ⟨integrable_finsetSum _ (fun j _ => hfi j), ?_⟩
    rw [integral_finsetSum _ (fun j _ => hfi j)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hPow := Real.rpow_nonneg (zero_le_one.trans hb) (-M)
    have hm (j : Fin (d/2+1)) : |∫ z, f j z.q ∂E.fromEnd ν| ≤ Csum * (D.b i.val)^(-M) := by
      have hx' (k : Fin (t+1)) (hk : k ≠ 0) :
          (D.b i.val)^(A (pair j)) ≤ siteDist x (xs k) :=
        (Real.rpow_le_rpow_of_exponent_le hb (hAmax _)).trans (hx ▸ hsep 0 k hk.symm)
      exact (hcomp j (B j) (hQ j).1 ht xs α (hα.trans (Nat.sub_le _ _)) hx' ν hν).trans
        (mul_le_mul_of_nonneg_right (hCmax _) hPow)
    calc
      _ ≤ ∑ _j : Fin (d/2+1), Csum * (D.b i.val)^(-M) := Finset.sum_le_sum fun j _ => hm j
      _ = (d/2+1 : ℕ) * Csum * (D.b i.val)^(-M) := by simp [nsmul_eq_mul]; ring
      _ ≤ Cfinal * (D.b i.val)^(-M) := by
        have hda : d/2+1 ≤ a₀+1 := by dsimp [d]; omega
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast hda) (le_add_of_nonneg_left (by positivity))
            hCsum.le (by positivity)) hPow

end
end SigmaModel
