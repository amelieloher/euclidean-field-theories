module

public import YMFlow.Lib.Taylor.Taylor41

/-!
# YMFlow.Lib.Taylor.PG1

For M2 FixedField: the insertion into the Hessian is `𝒞⁻¹`, moved from
`YMFlow.M2.Proofs.CriticalField` (`CriticalField/Clause2a.lean`) unchanged apart from the namespace and the library names of
its dependencies: `rho_part2` (the coarse terms of `insert_hess` are `Σ_{i ≤ n} Sq i (n-i)`, by
`rho_term_eq` and the Leibniz rule `YMFlow.Lib.Misc.taylorCoeff_mul`), `sum_fin3`, and `rest_two_a` (with `qq_apply` and
`cinv_apply`: the first half of the second clause of `Rest`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.Misc (coeff_anchor taylorCoeff_congr)
open YMFlow.Lib.SUChart (cinv_apply)
open YMFlow.Lib.Torus (taylorCoeff_fun_sum)

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The coarse terms of the Hessian insertion.** -/
theorem rho_part2 (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), taylorCoeff n (fun t =>
        hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y') =
      ∑ i ∈ Finset.range (n + 1), Sq K X i (n - i) e e' Y Y' := by
  have hf : ∀ f : Link ℤ, taylorCoeff n (fun t =>
      hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y') =
      ∑ α, ∑ i ∈ Finset.range (n + 1), Tq K X i f α e Y * Tq K X (n - i) f α e' Y' := by
    intro f
    rw [taylorCoeff_congr (rho_term_eq K hI X hX f e e' Y Y') n]
    have hs : (fun t => inner ℝ (qDerivAt K (magTilde K.b X t) (magField X t) f e Y)
        (qDerivAt K (magTilde K.b X t) (magField X t) f e' Y')) =
        fun t => ∑ α, inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) f e Y) *
          inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) f e' Y') := by
      funext t
      rw [← (lieBasis N).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [real_inner_comm]
    rw [hs, taylorCoeff_fun_sum _ fun α _ =>
      (contDiffAt_qD K hI X hX f e Y _ n).mul (contDiffAt_qD K hI X hX f e' Y' _ n)]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact YMFlow.Lib.Misc.taylorCoeff_mul (contDiffAt_qD K hI X hX f e Y _ n)
      (contDiffAt_qD K hI X hX f e' Y' _ n)
  simp only [hf]
  unfold Sq
  refine (Finset.sum_congr rfl fun f _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

theorem sum_fin3 (S : ℕ → ℕ → ℝ) (n : Fin 3) :
    ∑ i ∈ Finset.range ((n : ℕ) + 1), S i (n - i) =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then S i j else 0 := by
  fin_cases n <;> simp [Finset.sum_range_succ, Fin.sum_univ_three]

/-- **The first half of the second clause of `Rest`.** -/
theorem rest_two_a {K : Construction N ε} (hI : M2.Image.Stmt N ε K) {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : M2.CritField.Body K W0 r r') (hB : M2.CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r r' Ustar Cst Lst) (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ)
    (a a' : FreeIdx K.b N) (hp : p.1 = (a.1.link y, a.1.2.2)) (hp' : p'.1 = (a'.1.link y', a'.1.2.2))
    (n : Fin 3) :
    M2.taylorInsert (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) (magA1 X) n =
      M2.CinvOp K W0 X n y y' a a' := by
  obtain ⟨⟨Lg, hC⟩, hD, hinv, c₁, C₁, hc₁, hH⟩ := jet_hyps hI hr hr' hexp hF hB X hX hfam
  have hHB : ∀ k, ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ M2.CoeffBound (Hfun K W0 Ustar p.1.1 p'.1.1 (lieBasis N p.1.2)
      (lieBasis N p'.1.2)) 0 ![M2.cellZ K.b p.1.1.1] k c₂ C₂ := by
    intro k
    obtain ⟨c₂, C₂, hc₂, hBZ, -⟩ := hB.2.1 k
    exact ⟨c₂, C₂, hc₂, coeff_anchor hc₂.le ((hBZ Ustar Cst Lst hfam 1 (abs_one_lt K hr')).2 p p').1⟩
  have e1 : M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1 =
      Hfun K W0 Ustar p.1.1 p'.1.1 (lieBasis N p.1.2) (lieBasis N p'.1.2) := rfl
  rw [e1, insert_hess hC hD hI X hX hinv hc₁ hH _ _ _ _ hHB n, rho_part2 K hI X hX, cinv_apply, qq_apply,
    ← sum_fin3 (fun i j => Sq K X i j (a.1.link y) (a'.1.link y') (lieBasis N a.1.2.2) (lieBasis N a'.1.2.2)),
    hp, hp']
  rfl

end YMFlow.Lib.Taylor
