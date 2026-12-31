module

public import YMFlow.M2.Proofs.Output.SymL
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.SUChart.SUChart03

/-!
# Invariance of `G'_{h,l}` under the point symmetries of `ℤ⁴` (Steps 2 and 4 of l.output, 08:273-296)

On a torus, `log I_r(exp(sB)^σ) - log I_r(exp(sB)) = O(e^{-c'β})` (the integral over `regionS` against the one
over `𝒱_r`, l.laplace (ii)), so `P^Λ_j(B^σ) = P^Λ_j(B)` by the uniqueness of the expansion (`torusPj_sym`). The
derivatives at `0` at the projected links give, in the limit `L_c → ∞`, `G'_{h,l}(σe)[s·X] = G'_{h,l}(e)[X]` with
the orientation signs `s`, that is `(G'_{h,l})^σ = G'_{h,l}` (`gprime_symInv`), and with translations,
conjugations and `G'_{h,1} = 0` this is part (i) (`partI`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The signed pull of a Lie algebra field: `B^σ(e) = ±B(σe)`. -/
def pullLie {R : Type} [CommRing R] (σ : PointSym) (B : Field R (Lie N)) : Field R (Lie N) :=
  fun e => (if orR σ e then (1 : ℝ) else -1) • B (lkR σ e)

theorem expField_pullLie {L : ℕ+} (σ : PointSym) (s : ℝ) (B : Field (Torus L) (Lie N)) :
    expField (s • pullLie σ B) = (σ.toSym : Sym (Torus L)).pull (expField (s • B)) := by
  funext e
  rw [pullR_fun]
  simp only [expField, pullLie, Pi.smul_apply]
  cases orR σ e
  · simp only [Bool.false_eq_true, if_false, neg_one_smul, smul_neg, Lib.SUChart.expSU_neg]
  · simp

/-- **`P^Λ_j(B^σ) = P^Λ_j(B)`.** -/
theorem torusPj_sym (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) (σ : PointSym) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j (pullLie σ B) = torusPj K W H (K.fineSide Lc) j B := by
  obtain ⟨C₂, hC₂⟩ := hW
  obtain ⟨ε₀, hε₀, hε₀δ, -, hbody, hreg⟩ := hL c Cj C₂
  have hM : (1 : ℝ) ≤ 8 * K.b + 1 := by have : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _; linarith
  have hM0 : (0 : ℝ) < 8 * K.b + 1 := by linarith
  set r := ε₀ / (8 * K.b + 1) with hr_def
  have hr : 0 < r := div_pos hε₀ hM0
  have hMr : (8 * K.b + 1) * r = ε₀ := by rw [hr_def]; field_simp
  have hrε : r ≤ ε₀ := by rw [← hMr]; exact le_mul_of_one_le_left hr.le hM
  set r₀ := ∑ f, ‖B f‖
  have hB : ∀ f, ‖B f‖ ≤ r₀ := bound_sum B
  obtain ⟨C, c', β₀, hc', -, h⟩ :=
    log_close_regions K hreg hC₂ Lc hε₀ le_rfl r₀ (ε' := r / (8 * K.b + 1)) (by positivity)
  have hR1 := isLaplaceRegion_regionS K Lc σ hr (by rw [hMr]; exact hε₀δ)
  rw [hMr] at hR1
  have hR2 : IsLaplaceRegion K ε₀ (r / (8 * K.b + 1)) (regionV K Lc r) :=
    isLaplaceRegion_regionV K Lc (by positivity) (div_le_self hr.le hM) hrε hε₀δ
  refine torusPj_eq_of_close K hbody hC₂ H Lc hr hrε B (pullLie σ B) hc' (C := C) (β₀ := β₀)
    (fun β hβ => ?_) j
  rw [expField_pullLie, Ieps_pull K W β σ hr.le (by rw [hMr]; linarith)]
  exact (h _ _ hR1 hR2 β hβ B hB).2

/-! ## The coefficients on `ℤ⁴` -/

theorem projLink_lk (L : ℕ+) (σ : PointSym) (e : Link ℤ) :
    projLink L (Lib.LatticeSym.linkMap σ e) = lkR σ (projLink L e) := by
  obtain ⟨x, i⟩ := e
  rw [Lib.LatticeSym.lk_def]
  show projLink L _ = lkR σ (proj L x, i)
  rw [lkR_def]
  split_ifs <;> simp only [projLink, proj_sub_unit, Lib.LatticeSym.proj_ap]

theorem orR_projLink (L : ℕ+) (σ : PointSym) (e : Link ℤ) :
    orR σ (projLink L e) = !σ.2 (σ.1 e.2) :=
  orR_def σ _ _

theorem pullLie_sum {L : ℕ+} {l : ℕ} (σ : PointSym) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (t : Fin l → ℝ) :
    pullLie σ (∑ i, t i • atLink (projLink L (Lib.LatticeSym.linkMap σ (es i))) (Lib.LatticeSym.sg σ (es i) • Xs i)) =
      ∑ i, t i • atLink (projLink L (es i)) (Xs i) := by
  funext f
  simp only [pullLie, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atLink, Pi.single_apply, projLink_lk]
  by_cases hf : f = projLink L (es i)
  · subst hf
    rw [if_pos rfl, if_pos rfl, orR_projLink]
    obtain ⟨x, k⟩ := es i
    rw [Lib.LatticeSym.sg_def]
    cases σ.2 (σ.1 k) <;> simp [smul_smul]
  · have : lkR σ f ≠ lkR σ (projLink L (es i)) := fun h => hf ((lkEquiv σ).injective h)
    simp [hf, this]

/-- **`G'_{h,l}` is invariant under the point symmetries of `ℤ⁴`.** -/
theorem gprime_symInv {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) : (GprimeZ K H q (W 0).kernel (actionForms W) h l).SymInv := by
  intro σ
  funext es
  ext Xs
  simp only [Form.pull, smul_apply]
  have e1 : (fun i => ((σ.toSym : Sym ℤ).applyLink (es i)).1) = fun i => Lib.LatticeSym.linkMap σ (es i) := rfl
  have e2 : ∀ i, (σ.toSym : Sym ℤ).linkSign (es i) = Lib.LatticeSym.sg σ (es i) := fun i => rfl
  simp only [e1, e2]
  rw [← ContinuousMultilinearMap.map_smul_univ]
  refine hy.gprime_eq W hW H h l es (fun i => Lib.LatticeSym.linkMap σ (es i)) Xs (fun i => Lib.LatticeSym.sg σ (es i) • Xs i) 0
    fun Lc _ => ?_
  exact (dirDeriv_comp _ (pullLie σ) (torusPj_sym K hy.hL W hW H Lc σ _) _ _ _ _ (pullLie_sum σ es Xs)).symm

/-- **l.output (i).** -/
theorem partI {K : Construction N ε} (hy : Hyps N ε K) : _root_.YMFlow.M2.Output.PartI N ε K := by
  intro q c Cj W hW H
  exact ⟨fun h l => ⟨gprime_transInv hy W hW H h l, gprime_symInv hy W hW H h l,
    gprime_conjInv hy W hW H h l⟩, fun h => gprime_one hy W hW H h⟩

end YMFlow.M2.Proofs.Output
