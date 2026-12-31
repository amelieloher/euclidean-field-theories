module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Gaussian.Gaussian04

/-!
# l.ends, helper: the energy on the fine lattice (Step 5 at `ϑ = 0`, B:616)

Every object of s.kernels at `U^{(t)}` depends on `t` and `X` through `tX`. So the two-loop functional for `X/b²` and the
families at the flux `b⁻²t` is the functional for `X` with the coefficient of `tⁿ` multiplied by `b^{-2n}`. The factor
`b⁻⁴` at `n = 2` is cancelled by the `b⁴` fine cells of a coarse cell: `2b⁴[t²]ℱ = ℰ_{bR}`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Gaussian

theorem coefProd_scale {m : ℕ} {f g : Fin m → Fin 3 → ℝ} {c : ℝ} (h : ∀ i n, f i n = c ^ (n : ℕ) * g i n)
    (n : ℕ) : coefProd f n = c ^ n * coefProd g n := by
  unfold coefProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hn
  · simp only [h]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  · rw [mul_zero]

section Generic

variable {F Gp C CG : Type} {S S' : LoopSpace F Gp C CG} {G G' : Fin 3 → F → F → ℝ} {Nk Nk' : Fin 3 → Gp → F → ℝ} {c : ℝ}

private theorem cubic_scale (hp : S'.pos = S.pos) (hc : S'.cell = S.cell)
    (h3 : ∀ is n, S'.phiV 3 is n = c ^ (n : ℕ) * S.phiV 3 is n) (hG : ∀ n i j, G' n i j = c ^ (n : ℕ) * G n i j)
    (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) :
    S'.toLoopPhi.cubicGraph ψ G' G' G' n = c ^ (n : ℕ) * S.toLoopPhi.cubicGraph ψ G G G n := by
  unfold LoopPhi.cubicGraph
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  unfold LoopPhi.cubicSummand
  simp only [hp, hc]
  rw [coefProd_scale (c := c) (g := ![S.phiV 3 ![S.cell p.1, p.2 0, p.2 1], S.phiV 3 ![p.2 2, p.2 3, p.2 4],
    fun m => G m (S.cell p.1) (p.2 2), fun m => G m (p.2 0) (p.2 3), fun m => G m (p.2 1) (p.2 4)])
    (fun i n => by fin_cases i <;> simp [h3, hG])]
  ring

private theorem ghost_scale (hp : S'.pos = S.pos) (hc : S'.cell = S.cell)
    (h1 : ∀ is k φ n, S'.dV 1 is k φ n = c ^ (n : ℕ) * S.dV 1 is k φ n) (hG : ∀ n i j, G' n i j = c ^ (n : ℕ) * G n i j)
    (hN : ∀ n i j, Nk' n i j = c ^ (n : ℕ) * Nk n i j) (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) :
    S'.toLoopGauge.ghostGraph ψ Nk' Nk' G' n = c ^ (n : ℕ) * S.toLoopGauge.ghostGraph ψ Nk Nk G n := by
  unfold LoopGauge.ghostGraph
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  unfold LoopGauge.ghostSummand
  simp only [hp, hc]
  rw [coefProd_scale (c := c) (g := ![fun m => Nk m p.2.2.1 p.2.2.2.1, S.dV 1 ![S.cell p.1] p.2.2.2.1 p.2.2.2.2.1,
    fun m => Nk m p.2.2.2.2.1 p.2.2.2.2.2, S.dV 1 ![p.2.1] p.2.2.2.2.2 p.2.2.1, fun m => G m (S.cell p.1) p.2.1])
    (fun i n => by fin_cases i <;> simp [h1, hG, hN])]
  ring

private theorem local_scale (hc : S'.cell = S.cell) (h4 : ∀ is n, S'.phiV 4 is n = c ^ (n : ℕ) * S.phiV 4 is n)
    (h2 : ∀ is k φ n, S'.dV 2 is k φ n = c ^ (n : ℕ) * S.dV 2 is k φ n)
    (hw : ∀ is n, S'.wV 2 is n = c ^ (n : ℕ) * S.wV 2 is n) (hG : ∀ n i j, G' n i j = c ^ (n : ℕ) * G n i j)
    (hN : ∀ n i j, Nk' n i j = c ^ (n : ℕ) * Nk n i j) (n : Fin 3) :
    S'.functionalLocal G' Nk' n = c ^ (n : ℕ) * S.functionalLocal G Nk n := by
  have e1 : ∀ p : C × F, coefProd ![S'.wV 2 ![S.cell p.1, p.2], fun m => G' m p.2 (S.cell p.1)] n =
      c ^ (n : ℕ) * coefProd ![S.wV 2 ![S.cell p.1, p.2], fun m => G m p.2 (S.cell p.1)] n := fun p =>
    coefProd_scale (fun i n => by fin_cases i <;> simp [hw, hG]) _
  have e2 : ∀ p : C × (Fin 3 → F), coefProd ![S'.phiV 4 ![S.cell p.1, p.2 0, p.2 1, p.2 2],
      fun m => G' m (S.cell p.1) (p.2 0), fun m => G' m (p.2 1) (p.2 2)] n =
      c ^ (n : ℕ) * coefProd ![S.phiV 4 ![S.cell p.1, p.2 0, p.2 1, p.2 2],
        fun m => G m (S.cell p.1) (p.2 0), fun m => G m (p.2 1) (p.2 2)] n := fun p =>
    coefProd_scale (fun i n => by fin_cases i <;> simp [h4, hG]) _
  have e3 : ∀ p : C × F × Gp × F, coefProd ![fun m => Nk' m p.2.2.1 p.2.2.2,
      S'.dV 2 ![S.cell p.1, p.2.1] p.2.2.2 p.2.2.1, fun m => G' m (S.cell p.1) p.2.1] n =
      c ^ (n : ℕ) * coefProd ![fun m => Nk m p.2.2.1 p.2.2.2,
        S.dV 2 ![S.cell p.1, p.2.1] p.2.2.2 p.2.2.1, fun m => G m (S.cell p.1) p.2.1] n := fun p =>
    coefProd_scale (fun i n => by fin_cases i <;> simp [h2, hG, hN]) _
  unfold LoopSpace.functionalLocal
  simp only [hc, e1, e2, e3, tsum_mul_left]
  ring

end Generic

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem phiVert_fineX (W : LocalTerms N c₀ Cj₀) (b : ℕ) (X : Lie N) {l : ℕ} [NeZero l] (is : Fin l → FLab N)
    (n : Fin 3) : phiVert W (fineX b X) is n = cb b ^ (n : ℕ) * phiVert W X is n := by
  simp only [phiVert, transDerivW, transField_fineX]
  exact YMFlow.Lib.Taylor.taylorCoeff_comp_mul (cb b) (fun t => transDerivW W X t (fun m => (is m).1)
    fun m => lieBasis N (is m).2) n

theorem calWVert_fineX (W : LocalTerms N c₁ Cj₁) (H : HaarChart N) (b : ℕ) (X : Lie N) {l : ℕ} [NeZero l]
    (is : Fin l → FLab N) (n : Fin 3) :
    calWVert W H (fineX b X) is n = cb b ^ (n : ℕ) * calWVert W H X is n := by
  have e : ∀ t, negLogHaar H (fineX b X) t = negLogHaar H X (cb b * t) := fun t => by
    funext A
    simp only [negLogHaar, Upsilon_fineX]
  simp only [calWVert, transDerivW, transField_fineX, e]
  exact YMFlow.Lib.Taylor.taylorCoeff_comp_mul (cb b) (fun t => transDerivW W X t (fun m => (is m).1)
    (fun m => lieBasis N (is m).2) + dirDeriv (negLogHaar H X t) 0 (fun m => (is m).1) fun m => lieBasis N (is m).2) n

/-- **The functional at the flux `b⁻²t`**: the coefficient of `tⁿ` is multiplied by `b^{-2n}`. -/
theorem functional_fineX (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (b : ℕ) (X : Lie N)
    (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (ψ : (Dir → ℝ) → ℝ) (n : Fin 3) :
    (oneLattice W0 W1 H (fineX b X)).functional (G.fluxScale b).labFF (Nk.fluxScale b).labGF ψ n =
      cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).functional G.labFF Nk.labGF ψ n := by
  have hG : ∀ (n : Fin 3) i j, (G.fluxScale b).labFF n i j = cb b ^ (n : ℕ) * G.labFF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b G n i.1 j.1) i.2) j.2
  have hN : ∀ (n : Fin 3) i j, (Nk.fluxScale b).labGF n i j = cb b ^ (n : ℕ) * Nk.labGF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b Nk n i.1 j.1) i.2) j.2
  have hD : ∀ (l : ℕ) (is : Fin l → FLab N) (k : FLab N) (φ : GLab N) (n : Fin 3),
      (oneLattice W0 W1 H (fineX b X)).dV l is k φ n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).dV l is k φ n :=
    fun l is k φ n => by
      show (Dker (fineX b X) is).entFG k φ n = _
      rw [Dker_fineX]
      exact congrFun (congrFun (fluxScale_apply b (Dker X is) n k.1 φ.1) k.2) φ.2
  have h1 := local_scale (S := oneLattice W0 W1 H X) (S' := oneLattice W0 W1 H (fineX b X)) (c := cb b) rfl
    (fun is n => phiVert_fineX W0 b X is n) (hD 2) (fun is n => calWVert_fineX W1 H b X is n) hG hN n
  have h2 := cubic_scale (S := oneLattice W0 W1 H X) (S' := oneLattice W0 W1 H (fineX b X)) (c := cb b) rfl rfl
    (fun is n => phiVert_fineX W0 b X is n) hG ψ n
  have h3 := ghost_scale (S := oneLattice W0 W1 H X) (S' := oneLattice W0 W1 H (fineX b X)) (c := cb b) rfl rfl
    (hD 1) hG hN ψ n
  unfold LoopSpace.functional LoopPhi.functionalPsi
  rw [h1, h2, h3]
  ring

/-- **The tadpole at the flux `b⁻²t`**: the coefficient of `tⁿ` is multiplied by `b^{-2n}`. -/
theorem tadpole_fineX (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (b : ℕ) (X : Lie N)
    (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ)) (i : FLab N) (n : Fin 3) :
    tadpole W0 W1 H (fineX b X) (G.fluxScale b) (Nk.fluxScale b) i n = cb b ^ (n : ℕ) * tadpole W0 W1 H X G Nk i n := by
  have hG : ∀ (n : Fin 3) i j, (G.fluxScale b).labFF n i j = cb b ^ (n : ℕ) * G.labFF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b G n i.1 j.1) i.2) j.2
  have hN : ∀ (n : Fin 3) i j, (Nk.fluxScale b).labGF n i j = cb b ^ (n : ℕ) * Nk.labGF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b Nk n i.1 j.1) i.2) j.2
  have hD : ∀ (is : Fin 1 → FLab N) (k : FLab N) (φ : GLab N) (n : Fin 3),
      (oneLattice W0 W1 H (fineX b X)).dV 1 is k φ n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).dV 1 is k φ n :=
    fun is k φ n => by
      show (Dker (fineX b X) is).entFG k φ n = _
      rw [Dker_fineX]
      exact congrFun (congrFun (fluxScale_apply b (Dker X is) n k.1 φ.1) k.2) φ.2
  have h3 : ∀ (is : Fin 3 → FLab N) (n : Fin 3), (oneLattice W0 W1 H (fineX b X)).phiV 3 is n =
      cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).phiV 3 is n := fun is n => phiVert_fineX W0 b X is n
  have e2 : ∀ p : FLab N × FLab N, coefProd ![fun m => (G.fluxScale b).labFF m p.1 p.2,
      (oneLattice W0 W1 H (fineX b X)).phiV 3 ![i, p.2, p.1]] n =
      cb b ^ (n : ℕ) * coefProd ![fun m => G.labFF m p.1 p.2, (oneLattice W0 W1 H X).phiV 3 ![i, p.2, p.1]] n := fun p =>
    coefProd_scale (fun j m => by fin_cases j <;> simp [hG, h3]) _
  have e3 : ∀ p : GLab N × FLab N, coefProd ![fun m => (Nk.fluxScale b).labGF m p.1 p.2,
      (oneLattice W0 W1 H (fineX b X)).dV 1 ![i] p.2 p.1] n =
      cb b ^ (n : ℕ) * coefProd ![fun m => Nk.labGF m p.1 p.2, (oneLattice W0 W1 H X).dV 1 ![i] p.2 p.1] n := fun p =>
    coefProd_scale (fun j m => by fin_cases j <;> simp [hN, hD]) _
  have e1 : (oneLattice W0 W1 H (fineX b X)).wV 1 ![i] n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).wV 1 ![i] n :=
    calWVert_fineX W1 H b X ![i] n
  unfold tadpole LoopSpace.tadpole
  simp only [e1, e2, e3, tsum_mul_left]
  ring

/-- **`ℰ_{bR}` from the fine lattice** (B:616): `2b⁴[t²]ℱ_{bR}` for `X/b²` and the families at the flux `b⁻²t`. -/
theorem energy_fine (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {b : ℕ} (hb : 1 ≤ b)
    (X : Lie N) (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (R : ℝ) :
    energyFn W0 W1 H X χ G S (b * R) = 2 * ((b : ℝ) ^ 4 * functionalF W0.toLocalTerms W1.toLocalTerms H (fineX b X) χ
      (b * R) ((G (b * R)).fluxScale b) (((S (b * R)).fluxScale b).mul (Dker0 (fineX b X)).adj) 2) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold energyFn twoLoopEnergy functionalF
  rw [Dker0_fineX, fluxScale_adj, fluxScale_mul, functional_fineX]
  have e : (b : ℝ) ^ 4 * cb b ^ ((2 : Fin 3) : ℕ) = 1 := by
    rw [cb_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 4 hb0)
  rw [← mul_assoc ((b : ℝ) ^ 4), e, one_mul]

end YMFlow.M3.Proofs.Ends
