module

public import YMFlow.M3.Proofs.FieldEnergyS.SymM

/-!
# l.fieldenergy, Part B: the density of the graph sum under a symmetry

`Cov`: the fields `(V', U')` and `(V, U)` are related by the symmetry `S` of the labels, and the sets `χ'`, `χ` as well. Then the
vertices and the lines are transformed by the orthogonal matrix of `S`, and the densities are equal (`Cov.eT_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ+}

/-- The derivatives of a function composed with the map of the fields. -/
theorem dir_sym {b : ℕ} (S : LSym b L N) {F F' : Field (Torus L) (Lie N) → ℝ} {d : ℕ} {k : ℝ} (hk : k = 0 ∨ d ≠ 0)
    (hF : ContDiffAt ℝ d F 0) (hF' : F' =ᶠ[𝓝 0] fun A => F (S.σ A) + k) (is : Fin d → FLabT L N) :
    dirDeriv F' 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) = ∑ js, oT S.O is js * dirDeriv F 0 (YMFlow.Lib.Critical.lk js) (YMFlow.Lib.Critical.bs js) := by
  have h0 : ContDiffAt ℝ d F (0 + S.σ 0) := by rw [map_zero, add_zero]; exact hF
  have h1 : ContDiffAt ℝ d (fun A => F (S.σ A)) 0 :=
    ContDiffAt.comp (g := F) 0 (by rw [map_zero]; exact hF) S.σ.contDiff.contDiffAt
  have h2 : iteratedFDeriv ℝ d (fun A => F (S.σ A) + k) 0 = iteratedFDeriv ℝ d (fun A => F (S.σ A)) 0 := by
    rcases hk with rfl | hd
    · simp only [add_zero]
    · rw [fun_iteratedFDeriv_add_apply h1 contDiffAt_const, iteratedFDeriv_const_of_ne hd]
      simp
  have h3 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine S.σ h0
  simp only [zero_add, map_zero] at h3
  rw [YMFlow.Lib.Critical.dirDeriv_eq_iter ((h1.add contDiffAt_const).congr_of_eventuallyEq hF'), (hF'.iteratedFDeriv ℝ d).eq_of_nhds, h2, h3,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h4 : (fun r => S.σ (atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r))) = fun r => ∑ j, S.O (is r) j • atLink j.1 (lieBasis N j.2) :=
    funext fun r => S.hσ (is r)
  rw [h4, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun js _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, YMFlow.Lib.Critical.dirDeriv_eq_iter hF]
  rfl

variable {TT : Type} {ε c₀ : ℝ} {Cj : ℕ → ℝ}

/-- The data `(V', U', χ')` and `(V, U, χ)` are related by the symmetry. -/
structure Cov (K : Construction N ε) (S : LSym K.b L N) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) {Lc : ℕ+}
    (V V' : Field (Torus Lc) (SU N)) (U U' : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT)
    (G : GaugeKernels (Torus L) N TT) (χ χ' : Pt (Torus L) → Prop) : Prop where
  phi : (fun A => torusPhi K W0 (expMul A U') V') =ᶠ[𝓝 0] fun A => torusPhi K W0 (expMul (S.σ A) U) V
  w1 : ∀ A, W1.onTorus (expMul A U') = W1.onTorus (expMul (S.σ A) U)
  w2 : ∀ A, W2.onTorus (expMul A U') = W2.onTorus (expMul (S.σ A) U)
  logh : (fun A : Field (Torus L) (Lie N) => ∑ e, logUpsilonNeg H (A e)) =ᶠ[𝓝 0] fun A => ∑ e, logUpsilonNeg H (S.σ A e)
  g : GCov S tg G U U'
  on2 : YMFlow.Lib.Critical.onX W2.toLocalTerms χ' U' = YMFlow.Lib.Critical.onX W2.toLocalTerms χ U
  chi : ∀ i j, S.O i j ≠ 0 → (χ' i.1.1 ↔ χ j.1.1)

/-- The second derivative of `Φ` on all field labels. -/
def mH (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus L) (SU N)) :
    Matrix (FLabT L N) (FLabT L N) ℝ := fun i j =>
  dirDeriv (fun A => torusPhi K W0 (expMul A U) V) 0 (YMFlow.Lib.Critical.lk ![i, j]) (YMFlow.Lib.Critical.bs ![i, j])

/-- `𝒢^𝒯` as a matrix. -/
def mT (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus L) (SU N)) :
    Matrix (FLabT L N) (FLabT L N) ℝ := fun i j => treeInvT K W0 V U i j

/-- The lines as a matrix. -/
def mL (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N)) (U : Field (Torus L) (SU N))
    (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) : Matrix (FLabT L N) (FLabT L N) ℝ := fun i j =>
  lineT K W0 V U tg G i j

theorem mL_eq (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) :
    mL K W0 V U tg G = mPi tg G K.b U * mT K W0 V U * (mPi tg G K.b U).transpose := by
  ext i j
  rw [Matrix.mul_apply]
  show ∑ k, ∑ l, _ = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem lk_two (i j : FLabT L N) : (![i.1, j.1] : Fin 2 → Link (Torus L)) = YMFlow.Lib.Critical.lk ![i, j] := by
  funext r; fin_cases r <;> rfl

theorem bs_two (i j : FLabT L N) : (![lieBasis N i.2, lieBasis N j.2] : Fin 2 → Lie N) = YMFlow.Lib.Critical.bs ![i, j] := by
  funext r; fin_cases r <;> rfl

theorem critHess_apply (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus L) (SU N)) (p p' : FreeLinkT K.b L N) : critHessT K W0 V U p p' = mH K W0 V U p.1 p'.1 := by
  unfold critHessT mH
  rw [lk_two, bs_two]

theorem extP_pos {I : Type} {P : I → Prop} (M : Matrix {i // P i} {i // P i} ℝ) {i j : I} (h : P i ∧ P j) :
    extP P M i j = M ⟨i, h.1⟩ ⟨j, h.2⟩ := dif_pos h

theorem extP_neg {I : Type} {P : I → Prop} (M : Matrix {i // P i} {i // P i} ℝ) {i j : I} (h : ¬ (P i ∧ P j)) :
    extP P M i j = 0 := dif_neg h

theorem mT_eq (K : Construction N ε) (W0 : LocalAction N c₀ Cj) {Lc : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus L) (SU N)) :
    mT K W0 V U = extP (fun i => ¬ inTreeT K.b i.1) (blk (mH K W0 V U) fun i => ¬ inTreeT K.b i.1)⁻¹ := by
  have h1 : critHessT K W0 V U = blk (mH K W0 V U) fun i => ¬ inTreeT K.b i.1 :=
    funext fun p => funext fun p' => critHess_apply K W0 V U p p'
  ext i j
  by_cases h : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
  · refine Eq.trans ?_ (extP_pos (P := fun i : FLabT L N => ¬ inTreeT K.b i.1) _ h).symm
    unfold mT treeInvT CfieldT
    rw [dif_pos h, h1]
  · refine Eq.trans ?_ (extP_neg (P := fun i : FLabT L N => ¬ inTreeT K.b i.1) _ h).symm
    unfold mT treeInvT
    rw [dif_neg h]

section Cov

variable {K : Construction N ε} {S : LSym K.b L N} {W0 W1 W2 : LocalAction N c₀ Cj} {H : HaarChart N} {Lc : ℕ+}
  {V V' : Field (Torus Lc) (SU N)} {U U' : Field (Torus L) (SU N)} {tg : GaugeTarget (Torus L) N TT}
  {G : GaugeKernels (Torus L) N TT} {χ χ' : Pt (Torus L) → Prop}

/-- The vertex functions are smooth. -/
def VSm (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (V : Field (Torus Lc) (SU N))
    (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) : Prop :=
  ∀ (κ : VKind) (d : ℕ), d ≤ 6 → (κ = .logdet → d ≤ 2) → ContDiffAt ℝ d (vertexFnT K W0 W1 W2 H V U tg G κ) 0

variable (h : Cov K S W0 W1 W2 H V V' U U' tg G χ χ') [Fintype {τ // tg.comp τ}] {δ c : ℝ} {C : ℕ → ℝ}
  (hG : IsGaugeCondOn (InCoarseT K.b (L := L)) tg δ c C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
  (hU' : ∀ p, absSU (hol U' p) ≤ δ)
include h hG hU hU'

theorem Cov.logdet (hd : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), (mR tg G K.b U A).det ≠ 0) :
    ∃ k : ℝ, negLogDetT tg G K.b U' =ᶠ[𝓝 0] fun A => negLogDetT tg G K.b U (S.σ A) + k := by
  refine ⟨-(Real.log ((mM tg G K.b U' 0).transpose * mM tg G K.b U' 0).det / 2) +
    Real.log ((mM tg G K.b U 0).transpose * mM tg G K.b U 0).det / 2, ?_⟩
  have hc : Tendsto S.σ (𝓝 0) (𝓝 0) := by simpa using S.σ.continuous.tendsto 0
  filter_upwards [hc.eventually hd, h.g.det hG hU hU'] with A hA e
  rw [negLogDet_eq hG hU' A (by rw [e]; exact hA), negLogDet_eq hG hU (S.σ A) hA, e]
  ring

theorem Cov.vertex (hd : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), (mR tg G K.b U A).det ≠ 0)
    (hs : VSm K W0 W1 W2 H V U tg G) {κ : VKind} {d : ℕ} (hd0 : 0 < d) (hd6 : d ≤ 6) (hld : κ = .logdet → d ≤ 2)
    (is : Fin d → FLabT L N) :
    vertexT K W0 W1 W2 H V' U' tg G κ is = ∑ js, oT S.O is js * vertexT K W0 W1 W2 H V U tg G κ js := by
  have key : ∃ k : ℝ, vertexFnT K W0 W1 W2 H V' U' tg G κ =ᶠ[𝓝 0]
      fun A => vertexFnT K W0 W1 W2 H V U tg G κ (S.σ A) + k := by
    cases κ with
    | phi => exact ⟨0, h.phi.mono fun A hA => hA.trans (add_zero _).symm⟩
    | w1 => exact ⟨0, Eventually.of_forall fun A => (h.w1 A).trans (add_zero _).symm⟩
    | w2 => exact ⟨0, Eventually.of_forall fun A => (h.w2 A).trans (add_zero _).symm⟩
    | logh => exact ⟨0, h.logh.mono fun A hA => hA.trans (add_zero _).symm⟩
    | logdet => exact h.logdet hG hU hU' hd
  obtain ⟨k, hk⟩ := key
  exact dir_sym S (Or.inr hd0.ne') (hs κ d hd6 hld) hk is

omit hG hU hU' [Fintype {τ // tg.comp τ}] in
/-- `𝒢^𝒯` under the symmetry. -/
theorem Cov.tree (hs : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expMul A U) V) 0) :
    mT K W0 V' U' = S.O * mT K W0 V U * S.O.transpose := by
  have hH : mH K W0 V' U' = S.O * mH K W0 V U * S.O.transpose := by
    ext i j
    have h1 := dir_sym S (k := 0) (d := 2) (Or.inl rfl) hs (h.phi.mono fun A hA => hA.trans (add_zero _).symm) ![i, j]
    refine h1.trans ?_
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (FLabT L N)) _ (fun p : FLabT L N × FLabT L N =>
      S.O i p.1 * S.O j p.2 * mH K W0 V U p.1 p.2) fun js => ?_).trans ?_
    · have e : js = ![js 0, js 1] := by funext r; fin_cases r <;> rfl
      unfold oT
      rw [Fin.prod_univ_two]
      show _ = S.O i (js 0) * S.O j (js 1) * dirDeriv _ 0 (YMFlow.Lib.Critical.lk ![js 0, js 1]) (YMFlow.Lib.Critical.bs ![js 0, js 1])
      rw [← e]
      rfl
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]; ring
  rw [mT_eq, mT_eq]
  exact extP_inv S.hO S.tree hH

/-- The lines under the symmetry. -/
theorem Cov.line (hs : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expMul A U) V) 0) (i j : FLabT L N) :
    lineT K W0 V' U' tg G i j = ∑ k, ∑ l, S.O i k * S.O j l * lineT K W0 V U tg G k l := by
  have h1 := alg_line S.hO (h.g.proj hG hU hU') (h.tree hs)
  rw [← mL_eq, ← mL_eq] at h1
  have h2 := congrFun (congrFun h1 i) j
  refine h2.trans ?_
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]; unfold mL; ring

/-- **The density is invariant under the symmetry.** -/
theorem Cov.eT_eq (hd : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), (mR tg G K.b U A).det ≠ 0)
    (hs : VSm K W0 W1 W2 H V U tg G) : eT K W0 W1 W2 H V' U' tg G χ' = eT K W0 W1 W2 H V U tg G χ := by
  unfold eT
  refine Finset.sum_congr rfl fun nm hnm => Finset.sum_congr rfl fun Γ _ => ?_
  have hnm2 : nm.2 < 7 := Finset.mem_range.1 (Finset.mem_product.1 hnm).2
  by_cases hΓ : GOK Γ
  swap
  · rw [if_neg hΓ, if_neg hΓ]
  rw [if_pos hΓ, if_pos hΓ]
  congr 1
  unfold gValT
  by_cases hq : 0 < nm.2
  · rw [dif_pos hq, dif_pos hq]
    refine contraction_sym hΓ.1 (O := S.O) (fun j k => ?_) (χ := fun i => χ i.1.1) (χ' := fun i => χ' i.1.1) h.chi _
      (fun v => vertexT K W0 W1 W2 H V U tg G (Γ.kind v)) (fun v => vertexT K W0 W1 W2 H V' U' tg G (Γ.kind v))
      (lineT K W0 V U tg G) (lineT K W0 V' U' tg G) (fun v is => ?_) fun i j => ?_
    · have e := congrFun (congrFun S.hO j) k
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      refine e.trans ?_
      by_cases hjk : j = k
      · rw [if_pos hjk, if_pos hjk]
      · rw [if_neg hjk, if_neg hjk]
    · have hv := order_vertices hΓ.1 hΓ.2.1 hΓ.2.2 hq v
      have hd6 : Γ.deg v ≤ 6 := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
      exact h.vertex hG hU hU' hd hs hv.1 hd6 hv.2.2 is
    · exact h.line hG hU hU' (hs .phi 2 (by norm_num) (by simp)) i j
  · rw [dif_neg hq, dif_neg hq]
    exact h.on2

end Cov

end YMFlow.M3.Proofs.FieldEnergyS
