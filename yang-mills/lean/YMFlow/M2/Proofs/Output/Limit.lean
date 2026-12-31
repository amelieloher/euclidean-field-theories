module

public import YMFlow.M2.Proofs.Output.Poly
public import YMFlow.M2.Proofs.Output.Inputs
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Resolvent.Resolvent10
import YMFlow.Lib.Taylor.Taylor23

/-!
# The coefficients of the torus block average and their limits

* `dirDeriv_torusPj`: the mixed derivative at `0` of `P^Λ_j` at projected links is the coordinate form of
  the torus recursion `G'^Λ_{h,l}` (x.heatgauss `PartG`), `l + 2h - 2 = j`; the other orders give `0`.
* `tendsto_series`: as `L_c → ∞` these derivatives converge to `seriesForms`: l.graphs (iv) for the weights
  `≥ 1`, and for `G'_{0,2} = K'` the periodic kernel `(K')^Λ` of Fluctuation (vi) (`perKern_approx`, copied
  from M1 `Kcompare/Kernel`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset
open scoped ENNReal NNReal

/-! ## Periodic kernels (copied from M1 `Kcompare/Kernel.lean`) -/

/-! ## The derivatives of `P^Λ_j` at `0` -/

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dirDeriv_torusPj (K : Construction N ε) (hG : _root_.YMFlow.M2.HeatGauss.PartG K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) {j l : ℕ} (hm : Matches j l)
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (torusPj K W H (K.fineSide Lc) j) 0 (fun i => projLink Lc (es i)) Xs =
      CKern.toForm (fun s => GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc)
        ((j + 2 - l) / 2) l (fun i => (projLink Lc (s i).1, (s i).2))) es Xs := by
  obtain ⟨hl1, hl2, hpar⟩ := hm
  have hj : l + 2 * ((j + 2 - l) / 2) - 2 = j := by omega
  have e1 : dirDeriv (torusPj K W H (K.fineSide Lc) j) 0 (fun i => projLink Lc (es i)) Xs =
      torusGprime K W H (K.fineSide Lc) ((j + 2 - l) / 2) l
        (fun i => atLink (projLink Lc (es i)) (Xs i)) := by
    unfold dirDeriv torusGprime
    rw [hj]
    simp only [zero_add]
  rw [e1, hG c Cj q W H Lc (K.fineSide Lc) hcl rfl _ l hl1, Lib.Taylor.toForm_apply,
    Finset.sum_eq_single (fun i => projLink Lc (es i))]
  · simp [atLink]
  · intro f _ hf
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ projLink Lc (es i) := by
      by_contra h
      push Not at h
      exact hf (funext h)
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [atLink, hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem dirDeriv_torusPj_eq_zero (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) {j l : ℕ} (hm : ¬ Matches j l)
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (torusPj K W H (K.fineSide Lc) j) 0 (fun i => projLink Lc (es i)) Xs = 0 := by
  unfold dirDeriv
  simp only [zero_add]
  rw [iteratedFDeriv_torusPj_eq_zero K hP W H Lc hcl hm]
  rfl

/-! ## Limits -/

theorem tendsto_of_exp {u : ℕ+ → ℝ} {a C c₁ : ℝ} (hc : 0 < c₁) (m : ℕ)
    (h : ∀ Lc : ℕ+, m ≤ (Lc : ℕ) → |u Lc - a| ≤ C * Real.exp (-(c₁ * (Lc : ℕ)))) :
    Tendsto u atTop (𝓝 a) := by
  have hL : Tendsto (fun Lc : ℕ+ => ((Lc : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hg : Tendsto (fun Lc : ℕ+ => C * Real.exp (-(c₁ * (Lc : ℕ)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hL.const_mul_atTop hc))).const_mul C
    simpa [Function.comp_def] using h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop (Nat.succPNat m)] with Lc hLc
  have : ((Nat.succPNat m : ℕ+) : ℕ) ≤ Lc := hLc
  rw [Nat.succPNat_coe] at this
  exact h Lc (by omega)

theorem tendsto_toForm {l : ℕ} {F : ℕ+ → CKern (Link ℤ) N l} {G : CKern (Link ℤ) N l}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (h : ∀ α : Fin l → LieIdx N,
      Tendsto (fun Lc => F Lc (fun i => (es i, α i))) atTop (𝓝 (G (fun i => (es i, α i))))) :
    Tendsto (fun Lc => CKern.toForm (F Lc) es Xs) atTop (𝓝 (CKern.toForm G es Xs)) := by
  simp only [Lib.Taylor.toForm_apply]
  exact tendsto_finsetSum _ fun α _ => (h α).mul_const _

theorem le_fineSide (K : Construction N ε) (Lc : ℕ+) :
    ((Lc : ℕ) : ℝ) ≤ (K.fineSide Lc : ℝ) := by
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  have : (Lc : ℕ) ≤ (K.fineSide Lc : ℕ) := by
    change (Lc : ℕ) ≤ K.b * Lc
    exact Nat.le_mul_of_pos_left _ hb
  exact_mod_cast this

/-- The forms of weight `≥ 1`: l.graphs (iv) in operator norm. -/
theorem tendsto_weight_pos (K : Construction N ε) (hGT : _root_.YMFlow.M2.GraphsTorus.Stmt N ε K)
    (hDN : DerivNorm.Stmt N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) (H : HaarChart N) {h l : ℕ} (hl : 1 ≤ l)
    (hw : 1 ≤ l + 2 * h - 2) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun Lc : ℕ+ => CKern.toForm (fun s => GprimeT K H q (W 0).kernel (actionForms W) Lc
        (K.fineSide Lc) h l (fun i => (projLink Lc (s i).1, (s i).2))) es Xs) atTop
      (𝓝 (GprimeZ K H q (W 0).kernel (actionForms W) h l es Xs)) := by
  obtain ⟨η, hη, hη1, hcl, hin⟩ := exists_inputs hDN W hW (l + 2 * h - 2)
  obtain ⟨c₁, C₁, hc₁, hT⟩ := hGT (l + 2 * h - 2) η (c / 2) hη hη1 (by have := (W 0).c_pos; positivity)
  refine tendsto_of_exp (C := C₁ * ∏ i, ‖Xs i‖) hc₁ (2 * tupleDiam es) fun Lc hLc => ?_
  have hb := (hT H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) hcl hin rfl).2.2 h l hl hw le_rfl
    es hLc
  set D := CKern.toForm (fun s => GprimeT K H q (W 0).kernel (actionForms W) Lc
        (K.fineSide Lc) h l (fun i => (projLink Lc (s i).1, (s i).2))) es -
      GprimeZ K H q (W 0).kernel (actionForms W) h l es with hD
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg D).trans hb
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have he : Real.exp (-(c₁ * (K.fineSide Lc : ℝ))) ≤ Real.exp (-(c₁ * ((Lc : ℕ) : ℝ))) := by
    gcongr
    exact_mod_cast le_fineSide K Lc
  have hp : 0 ≤ ∏ i, ‖Xs i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  calc |CKern.toForm (fun s => GprimeT K H q (W 0).kernel (actionForms W) Lc
        (K.fineSide Lc) h l (fun i => (projLink Lc (s i).1, (s i).2))) es Xs -
        GprimeZ K H q (W 0).kernel (actionForms W) h l es Xs| = ‖D Xs‖ := by
        rw [Real.norm_eq_abs, hD, sub_apply]
    _ ≤ ‖D‖ * ∏ i, ‖Xs i‖ := D.le_opNorm Xs
    _ ≤ C₁ * Real.exp (-(c₁ * (K.fineSide Lc : ℝ))) * ∏ i, ‖Xs i‖ := by gcongr
    _ ≤ C₁ * Real.exp (-(c₁ * ((Lc : ℕ) : ℝ))) * ∏ i, ‖Xs i‖ := by gcongr
    _ = C₁ * (∏ i, ‖Xs i‖) * Real.exp (-(c₁ * ((Lc : ℕ) : ℝ))) := by ring

/-- `G'_{0,2} = K'`: the periodic kernel `(K')^Λ` of Fluctuation (vi) converges to `K'`. -/
theorem tendsto_prime (K : Construction N ε) (hF : _root_.YMFlow.Fluctuation.Stmt N ε K) {Kq : Kern}
    {η ν : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν : 0 < ν) (hK : InClass η ν Kq) (H : HaarChart N) (q : ℕ)
    (G : ℕ → (l : ℕ) → Form N l) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) :
    Tendsto (fun Lc : ℕ+ => CKern.toForm (fun s => GprimeT K H q Kq G Lc (K.fineSide Lc) 0 2
        (fun i => (projLink Lc (s i).1, (s i).2))) es Xs) atTop (𝓝 (GprimeZ K H q Kq G 0 2 es Xs)) := by
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hF η ν hη hη1 hν
  have hbody := hB Kq hK
  have hcl : InClass c₁ c₁ (Kq.prime K.params) := hbody.2.1.2.1
  have hR : Lib.OneStep.WRow (Kq.prime K.params) c₁ c₁⁻¹ :=
    Lib.OneStep.wrow_of_wnorm (inv_nonneg.2 hc₁.le) hcl.wnorm_le
  have hZ : GprimeZ K H q Kq G 0 2 = CKern.toForm (primeCoord (Kq.prime K.params) 2) := by
    simp [GprimeZ]
  rw [hZ]
  refine tendsto_toForm es Xs fun α => ?_
  have hT : ∀ Lc : ℕ+, GprimeT K H q Kq G Lc (K.fineSide Lc) 0 2
      (fun i => (projLink Lc (es i), α i)) =
        perKern Lc Lc (Kq.prime K.params) (projLink Lc (es 0)) (projLink Lc (es 1)) *
          (if α 0 = α 1 then 1 else 0) := by
    intro Lc
    rw [← (hbody.2.2.2.2.2 Lc (K.fineSide Lc) rfl).2.2.2.2.2.2.1]
    simp [GprimeT, primeCoord]
  simp only [hT, primeCoord, dite_true]
  refine Tendsto.mul_const _ ?_
  refine tendsto_of_exp (C := c₁⁻¹) (half_pos hc₁) (2 * ldist (es 0) (es 1)) fun Lc hLc => ?_
  have := Lib.Resolvent.perKern_approx hcl.transInv hc₁.le hR Lc (es 0) (es 1) hLc
  calc _ ≤ _ := this
    _ = c₁⁻¹ * Real.exp (-(c₁ / 2 * ((Lc : ℕ) : ℝ))) := by ring_nf

end YMFlow.M2.Proofs.Output
