module

public import YMFlow.M3.Proofs.FieldEnergyS.LimQ
public import YMFlow.M3.Proofs.FieldEnergyS.EndStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.RR1

/-!
# l.fieldenergy, Part B: the form `f₂` (B:71-79)

`qF q`: the form of degree two with the entries `q`. For a family `DFam` it is the limit of the second derivatives
(`DFam.qF_lim`), symmetric, with exponential decay; it vanishes on gradients if the second derivatives on the tori do
(`DFam.qF_grad`); its insertion of `u` is `2 e u` (`DFam.qF_insert`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## The form of a kernel -/

/-- The form with the entries `q`. -/
def qF (q : FLab N → FLab N → ℝ) : Form N 2 := fun es =>
  ∑ p : LieIdx N × LieIdx N, q (es 0, p.1) (es 1, p.2) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      fun i => innerSL ℝ (lieBasis N (![p.1, p.2] i))

theorem qF_apply (q : FLab N → FLab N → ℝ) (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    qF q es Ys = ∑ p : LieIdx N × LieIdx N, q (es 0, p.1) (es 1, p.2) *
      (inner ℝ (lieBasis N p.1) (Ys 0) * inner ℝ (lieBasis N p.2) (Ys 1)) := by
  unfold qF
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Fin.prod_univ_two]

theorem qF_norm {q : FLab N → FLab N → ℝ} {es : Fin 2 → Link ℤ} {M : ℝ}
    (h : ∀ p : LieIdx N × LieIdx N, |q (es 0, p.1) (es 1, p.2)| ≤ M) :
    ‖qF q es‖ ≤ Fintype.card (LieIdx N × LieIdx N) * M := by
  have hM : 0 ≤ Fintype.card (LieIdx N × LieIdx N) * M := by
    by_cases hc : Nonempty (LieIdx N × LieIdx N)
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (h hc.some))
    · rw [not_nonempty_iff] at hc; simp
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun Ys => ?_
  rw [qF_apply, Fin.prod_univ_two, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * (‖Ys 0‖ * ‖Ys 1‖)) fun p _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ, mul_assoc])))
  have hi : ∀ (α : LieIdx N) (Y : Lie N), |inner ℝ (lieBasis N α) Y| ≤ ‖Y‖ := fun α Y => by
    have h1 := abs_real_inner_le_norm (lieBasis N α) Y
    rwa [(lieBasis N).orthonormal.1, one_mul] at h1
  rw [abs_mul, abs_mul]
  exact mul_le_mul (h p) (mul_le_mul (hi _ _) (hi _ _) (abs_nonneg _) (norm_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (h p))

theorem qF_symm {q : FLab N → FLab N → ℝ} (h : ∀ ℓ ℓ', q ℓ ℓ' = q ℓ' ℓ) : (qF q).IsSymm := by
  intro σ es X
  rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0
  · have h1 : σ 1 = 1 := by
      have : σ 1 ≠ σ 0 := fun h' => by simpa using σ.injective h'
      omega
    have e : ⇑σ = id := by funext i; fin_cases i <;> simp [h0, h1]
    rw [e]; rfl
  · have h1 : σ 1 = 0 := by
      have : σ 1 ≠ σ 0 := fun h' => by simpa using σ.injective h'
      omega
    rw [qF_apply, qF_apply]
    simp only [Function.comp_apply, h0, h1]
    rw [← (Equiv.prodComm (LieIdx N) (LieIdx N)).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h]; ring

/-! ## Fields on the torus -/

theorem D2_atLink {L : ℕ+} (F : Field (Torus L) (Lie N) → ℝ) (e e' : Link (Torus L)) (Y Y' : Lie N) :
    fderiv ℝ (fderiv ℝ F) 0 (atLink e Y) (atLink e' Y') = ∑ p : LieIdx N × LieIdx N, D2 F (e, p.1) (e', p.2) *
      (inner ℝ (lieBasis N p.1) Y * inner ℝ (lieBasis N p.2) Y') := by
  rw [YMFlow.Lib.Misc.atLink_expand e Y, YMFlow.Lib.Misc.atLink_expand e' Y', Fintype.sum_prod_type]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [D2]; ring

theorem summable_fin_ite {ψ : Pt ℤ → Lie N} (P : Pt ℤ → Prop) (hψ : ψ.support.Finite) :
    Summable fun y => if P y then ψ y else 0 := by
  refine summable_of_hasFiniteSupport (hψ.subset fun y hy => ?_)
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy ⊢
  exact hy.2

/-- The image on the torus of a finitely supported field. -/
theorem push_apply (L : ℕ+) (ψ : Link ℤ →₀ Lie N) (x : Pt (Torus L)) (i : Dir) :
    (∑ e ∈ ψ.support, atLink (projLink L e) (ψ e)) (x, i) = ∑' y : Pt ℤ, if proj L y = x then ψ (y, i) else 0 := by
  rw [Finset.sum_apply]
  have e1 : ∑ e ∈ ψ.support, atLink (projLink L e) (ψ e) (x, i) =
      ∑' e : Link ℤ, if projLink L e = (x, i) then ψ e else 0 := by
    rw [tsum_eq_sum (s := ψ.support) fun e he => by rw [Finsupp.notMem_support_iff.1 he, ite_self]]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold atLink
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hs : Summable fun e : Link ℤ => if projLink L e = (x, i) then ψ e else 0 := by
    refine summable_of_hasFiniteSupport (ψ.support.finite_toSet.subset fun e he => ?_)
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at he
    simpa using he.2
  have e2 : ∀ y : Pt ℤ, (∑' j : Dir, if projLink L (y, j) = (x, i) then ψ (y, j) else 0) =
      if proj L y = x then ψ (y, i) else 0 := fun y => by
    rw [tsum_fintype]
    simp only [projLink, Prod.mk.injEq, ite_and]
    split_ifs with h
    · simp
    · simp
  rw [e1, hs.tsum_prod' fun y => Summable.of_finite, tsum_congr e2]

theorem shift_tsum {P P' : Pt ℤ → Prop} [DecidablePred P] [DecidablePred P'] (u : Pt ℤ) {φ ψ : Pt ℤ → Lie N}
    (hφ : φ.support.Finite) (hψ : ∀ y, ψ y = φ (y + u) - φ y) (hP : ∀ y, P' (y + u) ↔ P y) :
    (∑' y, if P y then ψ y else 0) = (∑' y, if P' y then φ y else 0) - ∑' y, if P y then φ y else 0 := by
  have hs : ∀ (Q : Pt ℤ → Prop) [DecidablePred Q], Summable fun y => if Q y then φ y else 0 := by
    intro Q _
    refine (summable_fin_ite Q hφ).congr fun y => ?_
    split_ifs <;> rfl
  have e3 : ∀ y : Pt ℤ, (if P y then ψ y else 0) = (if P' (y + u) then φ (y + u) else 0) - if P y then φ y else 0 := fun y => by
    by_cases h : P y
    · rw [if_pos h, if_pos h, if_pos ((hP y).2 h), hψ]
    · rw [if_neg h, if_neg h, if_neg fun h' => h ((hP y).1 h'), sub_zero]
  rw [tsum_congr e3]
  have h5 : Summable fun y : Pt ℤ => if P' (y + u) then φ (y + u) else 0 := (Equiv.addRight u).summable_iff.2 (hs P')
  rw [h5.tsum_sub (hs P)]
  congr 1
  exact (Equiv.addRight u).tsum_eq fun y => if P' y then φ y else 0

/-- The image on the torus of a function. -/
def pushP (L : ℕ+) (φ : Pt ℤ →₀ Lie N) (x : Pt (Torus L)) : Lie N := ∑' y : Pt ℤ, if proj L y = x then φ y else 0

/-- The image on the torus of the gradient is the gradient of the image. -/
theorem grad_push (L : ℕ+) (φ : Pt ℤ →₀ Lie N) :
    ∑ e ∈ (gradFin φ).support, atLink (projLink L e) (gradFin φ e) = grad (pushP L φ) := by
  funext ⟨x, i⟩
  rw [push_apply]
  exact shift_tsum (unit i) φ.hasFiniteSupport (fun y => gradFin_apply φ (y, i)) fun y => by
    rw [YMFlow.Lib.LatticeSym.proj_add_unit]; exact add_left_inj (unit i)

/-! ## The form of a family -/

variable {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {θ θ' : ℝ}
  {E : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ} {e : (FLab N → ℝ) → ℝ} (h : DFam hL θ E e)
include h

theorem DFam.qF_lim (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    Tendsto (fun m => fderiv ℝ (fderiv ℝ (E m)) 0 (atLink (projLink (Lc m) (es 0)) (Ys 0))
      (atLink (projLink (Lc m) (es 1)) (Ys 1))) atTop (𝓝 (qF h.q es Ys)) := by
  simp only [D2_atLink, qF_apply]
  exact tendsto_finsetSum _ fun p _ => (h.q_lim (es 0, p.1) (es 1, p.2)).mul_const _

theorem DFam.qF_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ es, ‖qF h.q es‖ ≤ C * Real.exp (-(θ * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) := by
  obtain ⟨C, hC0, hC⟩ := h.q_bound
  refine ⟨Fintype.card (LieIdx N × LieIdx N) * C, by positivity, fun es => ?_⟩
  rw [mul_assoc]
  exact qF_norm fun p => hC (es 0, p.1) (es 1, p.2)

/-- **The form vanishes on gradients.** -/
theorem DFam.qF_grad (hg : ∀ m (φ : Pt (Torus (Lc m)) → Lie N) (A : Field (Torus (Lc m)) (Lie N)),
    fderiv ℝ (fderiv ℝ (E m)) 0 (grad φ) A = 0) (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N) :
    (qF h.q).evalFin ![gradFin φ, A] = 0 := by
  unfold Form.evalFin
  have h1 := tendsto_finsetSum (Fintype.piFinset fun i => ((![gradFin φ, A] : Fin 2 → (Link ℤ →₀ Lie N)) i).support)
    fun es _ => h.qF_lim es fun i => (![gradFin φ, A] : Fin 2 → (Link ℤ →₀ Lie N)) i (es i)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
  have h2 := (iteratedFDeriv ℝ 2 (E m) 0).toMultilinearMap.map_sum_finset
    (fun i (e : Link ℤ) => atLink (projLink (Lc m) e) ((![gradFin φ, A] : Fin 2 → (Link ℤ →₀ Lie N)) i e))
    fun i => ((![gradFin φ, A] : Fin 2 → (Link ℤ →₀ Lie N)) i).support
  simp only [ContinuousMultilinearMap.coe_coe, iteratedFDeriv_two_apply] at h2
  refine Eq.trans ?_ h2
  simp only [Matrix.cons_val_zero]
  rw [grad_push, hg]

/-- **The insertion.** -/
theorem DFam.qF_insert (hθ' : 0 < θ') (h2 : 2 * θ' ≤ θ) {a : Field ℤ (Lie N)}
    (hA : YMFlow.Lib.Critical.LG fun ℓ => YMFlow.Lib.Critical.crd a ℓ) : 2 * e (fun ℓ => YMFlow.Lib.Critical.crd a ℓ) = ∑' es : Fin 2 → Link ℤ, qF h.q es fun i => a (es i) := by
  rw [h.e_eq hθ' h2 (YMFlow.Lib.Critical.pLift_line hL hA hθ')]
  obtain ⟨C, hC, hq⟩ := h.q_bound
  obtain ⟨D, hD, hb⟩ := YMFlow.Lib.Critical.pLift_line hL hA hθ' |>.dec
  have hu : ∀ ℓ : FLab N, |YMFlow.Lib.Critical.crd a ℓ| ≤ D * Real.exp (θ' * (pdist ℓ.1.1 0 : ℝ)) := fun ℓ => by
    obtain ⟨m, h1, h2⟩ := (hb.and ((YMFlow.Lib.Critical.fSys N hL).lf_ev ℓ)).exists
    have h3 := h1 ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ)
    have e1 : YMFlow.Lib.Critical.crd (YMFlow.Lib.Critical.pLift a (Lc m)) ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ) = YMFlow.Lib.Critical.crd a ((YMFlow.Lib.Critical.fSys N hL).lf m ((YMFlow.Lib.Critical.fSys N hL).pr m ℓ)) := rfl
    rw [e1, ← (YMFlow.Lib.Critical.fSys N hL).nT_lf, h2] at h3
    exact h3
  set w : FLab N → ℝ := fun ℓ => Real.exp (-(θ' * (pdist ℓ.1.1 0 : ℝ)))
  have hw : Summable w := (YMFlow.Lib.Critical.fSys N hL).sm θ' hθ'
  have hs : Summable fun p : FLab N × FLab N => h.q p.1 p.2 * (YMFlow.Lib.Critical.crd a p.1 * YMFlow.Lib.Critical.crd a p.2) := by
    refine Summable.of_norm_bounded (g := fun p => C * D ^ 2 * (w p.1 * w p.2)) ((hw.mul_of_nonneg hw
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left _) fun p => ?_
    rw [Real.norm_eq_abs]
    have h3 := YMFlow.Lib.Critical.ins_term_two (a := θ) (x := 0) hθ'.le zero_le_one (by linarith) (Nat.cast_nonneg (pdist p.1.1.1 0))
      (Nat.cast_nonneg (pdist p.2.1.1 0)) (by rw [zero_add]) (by rw [zero_add]) (hq p.1 p.2)
      (by rw [one_mul]; exact hu p.1) (by rw [one_mul]; exact hu p.2) hC hD
    simpa [w] using h3
  set T : (Fin 2 → Link ℤ) × (LieIdx N × LieIdx N) ≃ FLab N × FLab N :=
    ((finTwoArrowEquiv (Link ℤ)).prodCongr (Equiv.refl _)).trans (Equiv.prodProdProdComm _ _ _ _)
  have hs' : Summable fun c => h.q (T c).1 (T c).2 * (YMFlow.Lib.Critical.crd a (T c).1 * YMFlow.Lib.Critical.crd a (T c).2) := T.summable_iff.2 hs
  rw [← T.tsum_eq, hs'.tsum_prod' fun es => Summable.of_finite]
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, qF_apply]
  rfl

end YMFlow.M3.Proofs.FieldEnergyS
