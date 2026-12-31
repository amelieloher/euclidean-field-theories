module

public import YMFlow.M3.Proofs.FieldEnergyS.VertD
public import YMFlow.M3.Proofs.FieldEnergyS.LineB
public import YMFlow.M3.Proofs.FieldEnergyS.Clause2
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Misc.Misc05

/-!
# l.fieldenergy: the absolute convergence `F2AbsConvS` at every order

The vertex of `-log 𝔥` is local and does not depend on `t` (`vbf_logh`); with the bounds of the other vertices
(`VertB`, `VertD`) and of the lines (`LineB`) the first clause follows from `clause1_gen`. The clauses 2 to 9 are
the theorems `clause2_gen`, …, `clause9_gen`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## The vertex of `-log 𝔥` -/

/-- **The bounds `VB` of the vertex of `-log 𝔥`.** -/
theorem vbf_logh (H : HaarChart N) {d : ℕ} : VBf fun is : Fin d → FLab N =>
    dirDeriv (negLogHaarZ H) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2 := by
  refine ⟨d * ‖iteratedFDeriv ℝ d (logUpsilonNeg H) 0‖, 0, 1, by positivity, one_pos, fun is => ?_⟩
  beta_reduce
  rw [YMFlow.Lib.Critical.dirDeriv_negLogHaar, pow_zero, mul_one]
  have hE := Real.exp_pos (-(1 * vlen is))
  have h1 : ∀ e ∈ Finset.univ.image fun r => (is r).1, |dirDeriv (fun B : Field ℤ (Lie N) => logUpsilonNeg H (B e)) 0
      (fun r => (is r).1) fun r => lieBasis N (is r).2| ≤
      ‖iteratedFDeriv ℝ d (logUpsilonNeg H) 0‖ * Real.exp (-(1 * vlen is)) := by
    intro e _
    refine (YMFlow.Lib.Critical.abs_dirDeriv_link_le (YMFlow.Lib.Ward.contDiffAt_logUps H d) e _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases h : ∀ r, (is r).1 = e
    · have hv : vlen is = 0 := by
        unfold vlen
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_
        rw [h r, h r', YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero]
      rw [hv, mul_zero, neg_zero, Real.exp_zero]
      refine le_of_eq (Finset.prod_eq_one fun r _ => ?_)
      rw [if_pos (h r), Lib.SUChart.norm_lieBasis]
    · push Not at h
      obtain ⟨r, hr⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [if_neg hr])]
      exact hE.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  have hc : ((Finset.univ.image fun r => (is r).1).card : ℝ) ≤ d := by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  rw [nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) hE.le)

/-! ## The vertices -/

theorem VBf.zero {d : ℕ} : VBf fun _ : Fin d → FLab N => (0 : ℝ) :=
  ⟨0, 0, 1, le_rfl, one_pos, fun _ => by simp⟩

section All

variable {ε cW : ℝ} {CjW : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N cW CjW} (W1 W2 : LocalAction N cW CjW)
  (H : HaarChart N) {X : Lie N} {T : Type} {tg : GaugeTarget ℤ N T} {G : GaugeKernels ℤ N T}
  {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} {coarse : Pt ℤ → Prop} {δ c : ℝ} {C : ℕ → ℝ}

/-- The vertex coefficients of `graphFactor`. -/
def vF (K : Construction N ε) (W0 W1 W2 : LocalAction N cW CjW) (H : HaarChart N) (X : Lie N)
    (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (κ : VKind) (d : ℕ) (is : Fin d → FLab N) (k : ℕ) : ℝ :=
  if κ = .logdet then insertCoef (fun U => logDetDerivZ tg G K.b U is) k (magTildeA1 K.b X)
  else taylorCoeff k fun t => vertexAt K W0 W1 W2 H X tg G κ is t

theorem graphFactor_eq_gF {n m : ℕ} (Γ : VacGraph n m) (ℓ : Fin m → FLab N) :
    graphFactor K W0 W1 W2 H X tg G G0 Γ ℓ = gF (vF K W0 W1 W2 H X tg G) (lineCoef K W0 X tg G G0) Γ ℓ := by
  funext x k
  cases x with
  | inl v => simp only [graphFactor, gF, vF]
  | inr s => simp only [graphFactor, gF]

theorem vbf_action (hX : ‖X‖ = 1) (W : LocalAction N cW CjW) {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    haveI : NeZero d := ⟨hd⟩
    VBf fun is : Fin d → FLab N => taylorCoeff k fun t =>
      actionDerivZ W.toLocalTerms (magTilde K.b X t) (fun r => (is r).1) fun r => lieBasis N (is r).2 := by
  haveI : NeZero d := ⟨hd⟩
  obtain ⟨Cc, hC, h⟩ := tc_actionDeriv_le K X hX W.toLocalTerms d k
  have hc := W.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  exact VBf.of_link (Nat.pos_of_ne_zero hd) hC (a := cW / (2 * (d : ℝ) ^ 2)) (by positivity) fun is => h _ _ _

theorem vbf_phi (hX : ‖X‖ = 1) (W : LocalAction N cW CjW) {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    VBf fun is : Fin d → FLab N => taylorCoeff k (YMFlow.Lib.Critical.phiD K W X (fun r => (is r).1) fun r => lieBasis N (is r).2) := by
  haveI : NeZero d := ⟨hd⟩
  obtain ⟨Cc, hC, h⟩ := tc_phi_le K W X hX d k
  have hc := W.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  exact VBf.of_link (Nat.pos_of_ne_zero hd) hC (a := cW / (2 * (d : ℝ) ^ 2)) (by positivity) fun is => h _ _ _

variable (hb : 0 < K.b) (htg : tg.IsRepOn (InCoarseZ K.b) (InCellB K.b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (hδ0 : 0 < δ) (hX : ‖X‖ = 1)
include hb htg hG hN hc hδ0 hX

/-- **The bounds of the vertices.** -/
theorem vF_VB : VB (vF K W0 W1 W2 H X tg G) := by
  intro κ d k
  suffices h : VBf fun is : Fin d → FLab N => vF K W0 W1 W2 H X tg G κ d is k by
    obtain ⟨C', p, a, hC, ha, h⟩ := h
    exact ⟨C', p, a, hC, ha, fun _ => h⟩
  by_cases hd : d = 0
  · exact VBf.zero_order hd _
  cases κ with
  | phi =>
    refine (vbf_phi (K := K) hX W0 hd k).congr fun is => ?_
    simp only [vF, vertexAt, hd, reduceCtorEq, if_false, dif_neg, not_false_iff]
    rfl
  | w1 =>
    refine (vbf_action (K := K) hX W1 hd k).congr fun is => ?_
    simp only [vF, vertexAt, hd, reduceCtorEq, if_false, dif_neg, not_false_iff]
  | w2 =>
    refine (vbf_action (K := K) hX W2 hd k).congr fun is => ?_
    simp only [vF, vertexAt, hd, reduceCtorEq, if_false, dif_neg, not_false_iff]
  | logh =>
    by_cases hk : k = 0
    · refine (vbf_logh H).congr fun is => ?_
      simp only [vF, vertexAt, hd, reduceCtorEq, if_false, dif_neg, not_false_iff]
      rw [YMFlow.Lib.Misc.tc_const, if_pos hk]
    · refine VBf.zero.congr fun is => ?_
      simp only [vF, vertexAt, hd, reduceCtorEq, if_false, dif_neg, not_false_iff]
      rw [YMFlow.Lib.Misc.tc_const, if_neg hk]
  | logdet =>
    refine (vbf_logdet hb htg hG hN hc H hδ0 X hX (Nat.pos_of_ne_zero hd) k).congr fun is => ?_
    simp only [vF, if_true]

/-- **The absolute convergence of the sums of `𝔉₂`.** -/
theorem f2AbsConvS (hG0 : IsTreeInv0 K W0 X G0) (nt : ℕ) : F2AbsConvS K W0 W1 W2 H X tg G G0 nt := by
  have hA : ∀ e, ‖magTildeA1 K.b X e‖ ≤ 3 * (pdist e.1 0 : ℝ) + 3 := fun e =>
    (norm_magTildeA1_le K.b hb X hX e).trans (by linarith)
  have hVB := vF_VB (K := K) (W0 := W0) W1 W2 H hb htg hG hN hc hδ0 hX
  have hLB := lineCoef_LB hX hG0 hb htg hG hN hc H hδ0
  refine ⟨fun j _ n m Γ h hv hcn _ => ?_, fun a a' a'' i j _ => clause2_gen hb htg hG hN hc H hδ0 hX hG0 a a' a'' i j,
    fun k _ i j => clause3_gen hb htg hG hN hc H hδ0 k _ (by norm_num) hA i j,
    fun k _ d is => clause4_gen hb htg hG hN hc H hδ0 k _ (by norm_num) hA is,
    fun n _ k p' p'' _ => clause5_gen hX hG0 n k p' p'', fun n _ p p'' => clause6_gen hX hG0 n p p'',
    fun k _ es φ i => clause7_gen hb htg hG hc H (by omega) hδ0 es _ φ i,
    fun k _ es i j => clause8_gen hb htg hG hc H (by omega) hδ0 es _ i j,
    fun k _ es d m is σ _ hσ => clause9_gen hb htg hG hc H (by omega) hδ0 es _ d m is σ hσ⟩
  have h1 := clause1_gen hVB hLB Γ h hv hcn K.b j
  simpa only [graphFactor_eq_gF] using h1

end All

/-- **The first part of l.fieldenergy.** -/
theorem f2AbsConvS_of_gauge {ε cW : ℝ} {CjW : ℕ → ℝ} {K : Construction N ε} (W0 W1 W2 : LocalAction N cW CjW)
    {T : Type} {TT : ℕ+ → Type} {G : GaugeCond N T TT} (hG : IsGaugeCond K.b G) {X : Lie N} (hX : ‖X‖ = 1)
    (H : HaarChart N) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) (nt : ℕ) :
    F2AbsConvS K W0 W1 W2 H X G.tgZ G.onZ G0 nt := by
  obtain ⟨δ, c, hδ, hc, C, htg, hGZ, -, -⟩ := hG
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exfalso
      have : X = 0 := YMFlow.Lib.SUChart.mat_injective (Matrix.ext fun i => i.elim0)
      rw [this, norm_zero] at hX
      exact zero_ne_one hX
    · exact h
  exact f2AbsConvS W1 W2 H (lt_of_lt_of_le (by norm_num) K.three_le_b) htg hGZ hN hc hδ hX hG0 nt

end YMFlow.M3.Proofs.FieldEnergyS
