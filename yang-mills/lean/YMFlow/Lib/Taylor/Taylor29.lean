module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor28

/-!
# YMFlow.Lib.Taylor.Taylor29

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Rep2`
- `YMFlow.M2.Proofs.BypartsP.PBound`
- `YMFlow.M2.Proofs.CovOps.SymK`
- `YMFlow.M2.Proofs.CriticalField.CutTaylor2`
- `YMFlow.M2.Proofs.BypartsP.RBound`
- `YMFlow.M2.Proofs.CriticalField.Lim2`
- `YMFlow.M2.Proofs.CriticalField.Lim`
- `YMFlow.M2.Proofs.Covariant.Circle`
- `YMFlow.M2.Proofs.CriticalField.Exact2`
- `YMFlow.M2.Proofs.CriticalField.Rho2`
- `YMFlow.M2.Proofs.CriticalField.Lq`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The second derivative of `Φ(·,V)` at `U = exp(a)`, `V = exp(tA)`.** -/
theorem rep2 (K : Construction N ε) (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) (t : ℝ)
    (A : Link ℤ → Lie N) (hV : ∀ f, V f = expSU (t • A f)) (a : Field ℤ (Lie N)) (hU : U = expMul a 1)
    {δ' : ℝ} (hJ : ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
        ContDiffAt ℝ 2 (Gc f S U₀) (0, a₀))
    (ha : ∀ q : Pt ℤ × Finset (Link ℤ), ‖rB q.2 q.1 a‖ < δ') (e e' : Link ℤ) (Y Y' : Lie N)
    (hρ : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (Rρ K f.2 (A f)) (t, (0, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a))) :
    dirDeriv (fun A' => PhiDiffZ K W0 V U (expMul A' U)) 0 ![e, e'] ![Y, Y'] =
      ∑' q : Pt ℤ × Finset (Link ℤ),
          phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0), (rv q.2 q.1 e' Y', 0)] (rB q.2 q.1 a) +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
          Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y')
            (t, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a) := by
  subst hU
  have hG : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (Gc (gρ K (expSU (t • A f)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1))
        (0, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a) := fun f hf =>
    (hρ f hf).comp _ ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
  have hc : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) (expMul a 1))) 0 := by
    intro f hf
    rw [hV f, chart_translate _ _ (dep_gρ K _ f.2)]
    have h := hG f hf
    have e2 : (fun w => Gc (gρ K (expSU (t • A f)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1)
        (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a)) =
        Gc (gρ K (expSU (t • A f)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1) ∘
          fun w => (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a) := rfl
    have h' : ContDiffAt ℝ 2 (Gc (gρ K (expSU (t • A f)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1))
        ((0 : YMFlow.Lib.Taylor.XB K → Lie N), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a) := h
    rw [e2]
    exact ContDiffAt.comp (g := Gc (gρ K (expSU (t • A f)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1))
      (f := fun w : YMFlow.Lib.Taylor.XB K → Lie N => (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a)) (0 : YMFlow.Lib.Taylor.XB K → Lie N) h'
      (contDiffAt_id.prodMk contDiffAt_const)
  rw [hess_eq K W0 V (expMul a 1) e e' Y Y' hc]
  congr 1
  · refine tsum_congr fun q => ?_
    exact hterm_eq_phiT _ _ (W0.dep q.2) q.1 a 1 e e' Y Y'
      (hJ q.2 (W0.a q.2) (W0.dep q.2) (W0.smooth q.2) (translate q.1 1) _ (ha q))
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [hV f]
    exact hterm_rho_eq K f.2 (A f) t (coarseZ K.b f.1) a e e' Y Y' (hρ f hf)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat ENNReal
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem abs_Ltc_le {F : E → ℝ} {r : ℝ} {nS : ℕ} {ι : G →L[ℝ] E} {Λ : ℝ} (h : Good F r nS ι Λ)
    (hr : 0 < r) (hΛ : 0 ≤ Λ) (k : ℕ) (hk : k ≤ nS) (P : E) (Z : G) :
    |Ltc F P ι k Z| ≤ Λ * (1 + ‖P‖) ^ k * ‖Z‖ := by
  cases k with
  | zero => simp only [Ltc, zero_apply, abs_zero]; positivity
  | succ k =>
    rw [Ltc_succ_apply]
    have h1 := h.slot 0 (by simpa using hr) k hk (fun _ => P) Z
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have hf : (k ! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos k))
    have hp : ‖P‖ ^ k ≤ (1 + ‖P‖) ^ (k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg P]) (by omega))
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (k ! : ℝ)⁻¹ * |iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))|
        ≤ 1 * (Λ * ‖P‖ ^ k * ‖Z‖) := mul_le_mul hf h1 (abs_nonneg _) zero_le_one
      _ ≤ Λ * (1 + ‖P‖) ^ (k + 1) * ‖Z‖ := by
          rw [one_mul]; gcongr

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ComplexOrder MatrixOrder
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A matrix of directions acting on each Lie component. -/
def blk (N : ℕ) (M : Matrix Dir Dir ℂ) : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ :=
  fun a a' => if a.2.2 = a'.2.2 then M a.2.1 a'.2.1 else 0

theorem hvec_eq (k : Dir → ℝ) (i : Dir) : hvec k i = Complex.exp ((k i : ℂ) * Complex.I) - 1 := by
  rw [hvec, mul_comm]

theorem hsq_eq (k : Dir → ℝ) : hsq k = M2.hSq k := by
  simp only [hsq, M2.hSq, hvec_eq]

theorem hcol_mul_hcolH (k : Dir → ℝ) : (hcol k : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ) * (hcol k).conjTranspose =
    blk N (Matrix.vecMulVec (hvec k) (star (hvec k))) := by
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [Matrix.conjTranspose_apply, hcol, Matrix.of_apply, blk, Matrix.vecMulVec_apply, Pi.star_apply, hvec_eq]
  rw [Fintype.sum_eq_single a.2.2 fun l hl => by rw [if_neg hl.symm, zero_mul], if_pos rfl]
  by_cases h : a.2.2 = a'.2.2
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero, mul_zero]

theorem blk_symbolK0 (k : Dir → ℝ) : blk N (symbolK0 k) =
    ((M2.hSq k : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ) - hcol k * (hcol k).conjTranspose := by
  rw [hcol_mul_hcolH]
  ext a a'
  simp only [blk, symbolK0, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsq_eq]
  by_cases h : a.2.2 = a'.2.2
  · have : a = a' ↔ a.2.1 = a'.2.1 :=
      ⟨fun h => by rw [h], fun h' => Prod.ext (Subsingleton.elim _ _) (Prod.ext h' h)⟩
    simp only [if_pos h, this]
  · have : a ≠ a' := fun h' => h (by rw [h'])
    simp [h, this]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The two directions of a second derivative in the chart of a term. -/
def β2 (S : Finset (Link ℤ)) (p : Pt ℤ) (e e' : Link ℤ) (Y Y' : Lie N) : Fin 2 → (S → Lie N) × (S → Lie N) :=
  ![(rv S p e Y, 0), (rv S p e' Y', 0)]

theorem prod_norm_β2 (S : Finset (Link ℤ)) (p : Pt ℤ) (e e' : Link ℤ) (Y Y' : Lie N) :
    ∏ j, ‖β2 S p e e' Y Y' j‖ = ‖rv S p e Y‖ * ‖rv S p e' Y'‖ := by
  simp [β2, Prod.norm_def, Fin.prod_univ_two]

/-- The weight of a W-term with the directions `rv e`, `rv e'`. -/
theorem rv2_weight_le (W : LocalTerms N c Cj) (q : Pt ℤ × Finset (Link ℤ)) (e e' : Link ℤ) (Y Y' : Lie N)
    (k m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) * ∏ j, ‖β2 q.2 q.1 e e' Y Y' j‖ ≤
      C * (‖Y‖ * ‖Y'‖) * wq W k m e q := by
  rw [prod_norm_β2]
  have h' := norm_rv_le q.2 q.1 e' Y'
  by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
  · have hwq : wq W k m e q = (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal := if_pos he
    rw [hwq]
    have h1 := norm_rv_le q.2 q.1 e Y
    have h2 : 0 ≤ (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal := by positivity
    have h3 : ‖rv q.2 q.1 e Y‖ * ‖rv q.2 q.1 e' Y'‖ ≤ ‖Y‖ * ‖Y'‖ :=
      mul_le_mul h1 h' (norm_nonneg _) (norm_nonneg _)
    calc C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) *
          (‖rv q.2 q.1 e Y‖ * ‖rv q.2 q.1 e' Y'‖)
        ≤ C * ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) * (‖Y‖ * ‖Y'‖) := by gcongr
      _ = _ := by ring
  · rw [rv_eq_zero q.2 q.1 e Y he, norm_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (wq_nonneg _ _ _ _ _)

/-- The second derivative of `Φ(·,V)` at `U_*(V)` along the curve `V = exp(tA)`. -/
def hessCurve (K : Construction N ε) (W0 : LocalAction N c Cj) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (A : Linf N) (e e' : Link ℤ) (Y Y' : Lie N) (t : ℝ) : ℝ :=
  dirDeriv (fun A' => PhiDiffZ K W0 (expField fun f => (t • A) f) (Ustar (expField fun f => (t • A) f))
    (expMul A' (Ustar (expField fun f => (t • A) f)))) 0 ![e, e'] ![Y, Y']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- The `j = 1` part of the norm `‖·‖_D` of the terms. -/
theorem remTerm_le_normD {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) {D' : ℝ} (hD' : 0 ≤ D') (A : Field ℤ (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D') (e : Link ℤ) (es : Fin 0 → Link ℤ) (a : LieIdx N) :
    (‖∑' i, dirDeriv (F.remTerm m hm q W i) A (Fin.cons e es) (fun _ => lieBasis N a)‖₊ : ℝ≥0∞) ≤
      F.remNormD m hm q W D' := by
  unfold Flow.remNormD normDOf
  refine le_iSup₂_of_le 0 (by simp) (le_iSup₂_of_le A hA (le_iSup_of_le e ?_))
  refine le_trans ?_ (ENNReal.le_tsum es)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (0 + 1) → Link ℤ) : ℝ)) ^ D') := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (tupleDiam (Fin.cons e es : Fin (0 + 1) → Link ℤ) : ℝ))]) hD')
  refine le_trans ?_ (le_mul_of_one_le_left bot_le h1)
  unfold coordDerivMax
  exact le_iSup_of_le (fun _ => a) le_rfl

/-- **The bound of `∂_{e'}𝓡`.** -/
theorem dR_bound {K : Construction N ε} (hPer : YMFlow.M2.Remainder.Periodisation N ε K)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) {u : ℝ}
    {CR : ℝ → ℝ → ℝ} (hDat : YMFlow.M2.DataOfOrderWith K q W u CR) {D' : ℝ} (hD' : 1 ≤ D') {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D') (e' : Link (Torus (F.side m))) (Z : Lie N) :
    |fderiv ℝ (fun Y => remainderR F m hm (W F m hm) (A + atLink e' Y)) 0 Z| ≤
      Fintype.card (LieIdx N) * (max (CR D' ε₁) 0 * F.βs m ^ (-u + ε₁)) * ‖Z‖ := by
  obtain ⟨hS, hP⟩ := hPer q c Cj F m hm (W F m hm) A
  set R := remainderR F m hm (W F m hm)
  have hRc : ContDiff ℝ 6 R := contDiff_of_smoothSlices hS
  set L := fderiv ℝ (fun Y => R (A + atLink e' Y)) 0 with hLd
  have hL : HasFDerivAt (fun Y => R (A + atLink e' Y)) L 0 :=
    (((hRc.of_le (by norm_num)).comp (contDiff_add_atLink A e')).differentiable (by norm_num) 0).hasFDerivAt
  have hdir : ∀ X, dirDeriv R A (fun _ : Fin 1 => e') (fun _ => X) = L X := fun X => by
    refine dirDeriv_one R A e' X ?_
    have h1 : HasDerivAt (fun t : ℝ => t • X) ((1 : ℝ) • X) 0 := (hasDerivAt_id 0).smul_const X
    have h2 : HasFDerivAt (fun Y => R (A + atLink e' Y)) L ((fun t : ℝ => t • X) 0) := by
      simpa using hL
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rw [one_smul] at h3
    have e : (fun t : ℝ => R (A + t • atLink e' X)) = (fun Y => R (A + atLink e' Y)) ∘ fun t : ℝ => t • X := by
      funext t
      simp only [Function.comp, atLink, Pi.single_smul]
    rw [e]
    exact h3
  set el : Link ℤ := (liftPt e'.1, e'.2)
  have hel : projLink (F.side m) el = e' := by
    have : proj (F.side m) (liftPt e'.1) = e'.1 := by funext k; simp [proj, liftPt]
    simp [projLink, el, this]
  have hβ : 0 ≤ F.βs m ^ (-u + ε₁) := Real.rpow_nonneg (by linarith [(F.adm m hm).three_le]) _
  set M := max (CR D' ε₁) 0 * F.βs m ^ (-u + ε₁) with hMd
  have hM0 : 0 ≤ M := mul_nonneg (le_max_right _ _) hβ
  have hb : ∀ a : LieIdx N, |L (lieBasis N a)| ≤ M := fun a => by
    obtain ⟨-, -, h0⟩ := hP 0 (by norm_num) el Fin.elim0 (fun _ => lieBasis N a)
    have hc1 : (Fin.cons (projLink (F.side m) el) (Fin.elim0 : Fin 0 → Link (Torus (F.side m))) :
        Fin (0 + 1) → Link (Torus (F.side m))) = fun _ => e' := by
      funext i; rw [Fin.fin_one_eq_zero i, hel]; rfl
    rw [hc1, hdir] at h0
    rw [h0, tsum_eq_single (Classical.arbitrary _) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    have hA' : ∀ e, ‖periodic (F.side m) A e‖ ≤ Real.log (F.βs m) ^ D' := fun e => hA _
    have h1 := remTerm_le_normD F m hm (W F m hm) (by linarith) (periodic (F.side m) A) hA' el
      (fun i => ((Classical.arbitrary ((i : Fin 0) → {f : Link ℤ // projLink (F.side m) f =
        (Fin.elim0 : Fin 0 → Link (Torus (F.side m))) i})) i).1) a
    have h2 := h1.trans ((hDat.2 D' hD' ε₁ hε₁ F m hm).2)
    have h3 : ENNReal.ofReal (CR D' ε₁ * F.βs m ^ (-u + ε₁)) ≤ ENNReal.ofReal M :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ)
    have h4 := h2.trans h3
    rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs] at h4
    exact (ENNReal.ofReal_le_ofReal_iff hM0).1 h4
  have hZ : Z = ∑ a, inner ℝ (lieBasis N a) Z • lieBasis N a := ((lieBasis N).sum_repr' Z).symm
  rw [hZ, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc |∑ a, inner ℝ (lieBasis N a) Z * L (lieBasis N a)|
      ≤ ∑ a, |inner ℝ (lieBasis N a) Z * L (lieBasis N a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : LieIdx N, ‖Z‖ * M := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        have h1 : |inner ℝ (lieBasis N a) Z| ≤ ‖Z‖ := by
          have := abs_real_inner_le_norm (lieBasis N a) Z
          rwa [(lieBasis N).orthonormal.1 a, one_mul] at this
        exact mul_le_mul h1 (hb a) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hZ]
        ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The bound of a jet polynomial of a weighted term**, for jets of polynomial growth. -/
theorem abs_polyJ_gen {W : LocalTerms N c Cj} {e : Link ℤ} {n k m : ℕ} {Cw Mt : ℝ} (hCw : 0 ≤ Cw)
    (hMt0 : 0 ≤ Mt) (φ : ∀ q : Pt ℤ × Finset (Link ℤ), (q.2 → Lie N) → ℝ)
    (hφ : ∀ q : Pt ℤ × Finset (Link ℤ), ∀ j ≤ n,
        ContDiffAt ℝ j (φ q) 0 ∧ ‖iteratedFDeriv ℝ j (φ q) 0‖ ≤ Cw * wq W k m e q)
    {cs : ℕ → Field ℤ (Lie N)} (h0 : cs 0 = 0)
    (hcs : ∀ k ≤ n, ∀ l : Link ℤ, ‖cs k l‖ ≤ Mt * (1 + (pdist l.1 0 : ℝ)) ^ k) (q : Pt ℤ × Finset (Link ℤ)) :
    |polyJ (φ q) (fun k => rB q.2 q.1 (cs k)) n| ≤
      Cw * ((n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n) ^ n * wq W k (m + n * n) e q := by
    have hw0 := wq_nonneg W k m e q
    have hpe : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
    have hdO : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
    by_cases hin : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
    · have hP1 : 1 ≤ (1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ)) := by nlinarith
      have hP0 : 0 ≤ Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n :=
        mul_nonneg hMt0 (by positivity)
      have hck : ∀ k ≤ n, ‖rB q.2 q.1 (cs k)‖ ≤
          Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n := by
        intro k hk
        refine norm_rB_le _ _ _ hP0 fun l hl => ?_
        have h2 : pdist (l.1 + q.1) e.1 ≤ dOrigin q.2 := by
          rw [YMFlow.Lib.LatticeSym.pdist_comm']
          exact YMFlow.Lib.Taylor.pdist_le_of_mem_CriticalField (p := q.1) (f := ((l.1 + q.1, l.2) : Link ℤ)) hin (by simpa using hl)
        have h3 := YMFlow.Lib.LatticeSym.pdist_triangle (l.1 + q.1) e.1 0
        have h3' : (pdist (l.1 + q.1) 0 : ℝ) ≤ pdist e.1 0 + dOrigin q.2 := by
          have : (pdist (l.1 + q.1) 0 : ℝ) ≤ (pdist (l.1 + q.1) e.1 : ℝ) + pdist e.1 0 := by
            exact_mod_cast h3
          have h2' : (pdist (l.1 + q.1) e.1 : ℝ) ≤ dOrigin q.2 := by exact_mod_cast h2
          linarith
        have h4 : 1 + (pdist (l.1 + q.1) 0 : ℝ) ≤ (1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ)) := by
          nlinarith
        refine (hcs k hk _).trans (mul_le_mul_of_nonneg_left ?_ hMt0)
        calc (1 + (pdist (l.1 + q.1) 0 : ℝ)) ^ k
            ≤ ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) h4 k
          _ ≤ _ := pow_le_pow_right₀ hP1 hk
      have h := abs_polyJ_le (c := fun k => rB q.2 q.1 (cs k))
        (hφ q n le_rfl).1 (by rw [h0, rB_zero]) (fun i hi => (hφ q i hi).2) hP0 hck
      refine h.trans ?_
      have hwq : wq W k (m + n * n) e q = wq W k m e q * (1 + (dOrigin q.2 : ℝ)) ^ (n * n) := by
        simp only [wq, if_pos hin, pow_add]; ring
      have hI : (n.factorial : ℝ) * (1 + Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n) ≤
          (n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n := by
        have hPn : 1 ≤ (1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n := by
          rw [← mul_pow]; exact one_le_pow₀ hP1
        have h5 : 1 + Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n ≤
            (1 + Mt) * ((1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n) := by
          rw [mul_pow]; nlinarith
        calc _ ≤ (n.factorial : ℝ) * ((1 + Mt) * ((1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n)) :=
              mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
          _ = _ := by ring
      have hA0 : 0 ≤ (n.factorial : ℝ) * (1 + Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      calc Cw * wq W k m e q *
            ((n.factorial : ℝ) * (1 + Mt * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n)) ^ n
          ≤ Cw * wq W k m e q *
            ((n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hI n) (by positivity)
        _ = _ := by rw [hwq, mul_pow _ ((1 + (dOrigin q.2 : ℝ)) ^ n), ← pow_mul]; ring
    · have hwq0 : wq W k m e q = 0 := if_neg hin
      have hM0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖rB q.2 q.1 (cs k)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h := abs_polyJ_le (c := fun k => rB q.2 q.1 (cs k))
        (hφ q n le_rfl).1 (by rw [h0, rB_zero]) (fun i hi => (hφ q i hi).2) hM0
        (fun k hk => Finset.single_le_sum (f := fun k => ‖rB q.2 q.1 (cs k)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
      rw [hwq0, mul_zero, zero_mul] at h
      refine h.trans ?_
      have := wq_nonneg W k (m + n * n) e q
      positivity

/-- **The bound of a W-term of a jet polynomial**, for jets of polynomial growth. -/
theorem abs_polyJ_W_le {W : LocalTerms N c Cj} {e : Link ℤ} {Y : Lie N} {n : ℕ} {Cw Mt : ℝ} (hCw : 0 ≤ Cw)
    (hMt0 : 0 ≤ Mt)
    (hφ : ∀ q : Pt ℤ × Finset (Link ℤ), ∀ j ≤ n,
        ContDiffAt ℝ j (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0 ∧
        ‖iteratedFDeriv ℝ j (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0‖ ≤
          Cw * ‖Y‖ * wq W (1 + n) (4 * (1 + n)) e q)
    {cs : ℕ → Field ℤ (Lie N)} (h0 : cs 0 = 0)
    (hcs : ∀ k ≤ n, ∀ l : Link ℤ, ‖cs k l‖ ≤ Mt * (1 + (pdist l.1 0 : ℝ)) ^ k) (q : Pt ℤ × Finset (Link ℤ)) :
    |polyJ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (fun k => rB q.2 q.1 (cs k)) n| ≤
      Cw * ‖Y‖ * ((n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n) ^ n *
        wq W (1 + n) (4 * (1 + n) + n * n) e q :=
  abs_polyJ_gen (mul_nonneg hCw (norm_nonneg Y)) hMt0 (fun q => phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) hφ h0 hcs q

/-- The derivative bounds of the W-terms with two directions at `0`. -/
theorem phi2_bound (n : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (W : LocalTerms N c Cj) (e e' : Link ℤ) (Y Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)), ∀ j ≤ n,
      ContDiffAt ℝ j (phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) 0 ∧
      ‖iteratedFDeriv ℝ j (phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) 0‖ ≤
        Cw * (‖Y‖ * ‖Y'‖) * wq W (2 + n) (4 * (2 + n)) e q := by
  obtain ⟨δ, Cw, hδ, hCw, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 2 n
  refine ⟨Cw, hCw, fun W e e' Y Y' q j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hW W q.2 1 (β2 q.2 q.1 e e' Y Y') 0 (by rw [norm_zero]; exact hδ) j hj
  exact ⟨h1, h2.trans (rv2_weight_le W q e e' Y Y' _ _ hCw)⟩

/-- The second derivative of `Φ(·,V)` at `U_*(V)` as a function of `B`, `V = exp(B)`. -/
def Hfun (K : Construction N ε) (W0 : LocalAction N c Cj) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (e e' : Link ℤ) (Y Y' : Lie N) (B : Field ℤ (Lie N)) : ℝ :=
  dirDeriv (fun A' => PhiDiffZ K W0 (expMul B 1) (Ustar (expMul B 1)) (expMul A' (Ustar (expMul B 1)))) 0
    ![e, e'] ![Y, Y']

theorem hessCurve_eq (K : Construction N ε) (W0 : LocalAction N c Cj) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (R : ℕ) (X : Lie N) (hX : ‖X‖ = 1) (e e' : Link ℤ) (Y Y' : Lie N) (s : ℝ) :
    hessCurve K W0 Ustar (cutL R X hX) e e' Y Y' s = Hfun K W0 Ustar e e' Y Y' (0 + s • cutF R (magA1 X)) := by
  have h : (expField fun f => (s • cutL R X hX) f) = expMul (0 + s • cutF R (magA1 X)) 1 := by
    funext f; simp [expField, expMul, cutL_apply]
  unfold hessCurve Hfun
  rw [h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {g : ℂ → ℂ} {U : Set ℂ} {c0 c1 : ℂ} {R0 R1 : ℝ}

/-- The circle of parameter `s` of the affine family. -/
def circ (c0 c1 : ℂ) (R0 R1 s : ℝ) : ℝ → ℂ := circleMap (c0 + (s : ℂ) * (c1 - c0)) (R0 + s * (R1 - R0))

theorem continuous_circ (c0 c1 : ℂ) (R0 R1 : ℝ) :
    Continuous fun p : ℝ × ℝ => circ c0 c1 R0 R1 p.1 p.2 := by
  unfold circ circleMap; fun_prop

theorem dist_circ (s s' θ : ℝ) :
    dist (circ c0 c1 R0 R1 s θ) (circ c0 c1 R0 R1 s' θ) ≤ |s - s'| * (‖c1 - c0‖ + |R1 - R0|) := by
  have e : circ c0 c1 R0 R1 s θ - circ c0 c1 R0 R1 s' θ =
      ((s - s' : ℝ) : ℂ) * ((c1 - c0) + ((R1 - R0 : ℝ) : ℂ) * exp (θ * I)) := by
    simp only [circ, circleMap]; push_cast; ring
  rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one]

theorem circ_periodic (s : ℝ) : Function.Periodic (circ c0 c1 R0 R1 s) (2 * Real.pi) :=
  periodic_circleMap _ _

/-- The circles of parameters in a compact interval form a compact set. -/
theorem circ_image_compact (a b : ℝ) :
    IsCompact ((fun p : ℝ × ℝ => circ c0 c1 R0 R1 p.1 p.2) '' (Icc a b ×ˢ Icc 0 (2 * Real.pi))) :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_circ c0 c1 R0 R1)

theorem circ_mem_image {a b s : ℝ} (hs : s ∈ Icc a b) (θ : ℝ) :
    circ c0 c1 R0 R1 s θ ∈ (fun p : ℝ × ℝ => circ c0 c1 R0 R1 p.1 p.2) '' (Icc a b ×ˢ Icc 0 (2 * Real.pi)) := by
  obtain ⟨θ', hθ', e⟩ := (circ_periodic (c0 := c0) (c1 := c1) (R0 := R0) (R1 := R1) s).exists_mem_Ico₀
    Real.two_pi_pos θ
  exact ⟨(s, θ'), ⟨hs, Ico_subset_Icc_self hθ'⟩, e.symm⟩

/-- The circles of parameters slightly outside `[0, 1]` still lie in `U`. -/
theorem circ_margin (hU : IsOpen U) (hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, circ c0 c1 R0 R1 s θ ∈ U) :
    ∃ ε > 0, ∀ s ∈ Ioo (-ε) (1 + ε), ∀ θ, circ c0 c1 R0 R1 s θ ∈ U := by
  set K := (fun p : ℝ × ℝ => circ c0 c1 R0 R1 p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
  have hKU : K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact hsub p.1 hp.1 p.2
  obtain ⟨δ, hδ, hth⟩ := (circ_image_compact 0 1).exists_thickening_subset_open hU hKU
  set L := ‖c1 - c0‖ + |R1 - R0| + 1
  have hL : 0 < L := by positivity
  refine ⟨δ / (2 * L), by positivity, fun s hs θ => hth ?_⟩
  have hη : 0 < δ / (2 * L) := by positivity
  obtain ⟨s', hs', hss⟩ : ∃ s' ∈ Icc (0 : ℝ) 1, |s - s'| < δ / (2 * L) := by
    rcases lt_or_ge s 0 with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [sub_zero, abs_of_neg h0]; linarith [hs.1]
    · rcases le_or_gt s 1 with h1 | h1
      · exact ⟨s, ⟨h0, h1⟩, by simpa using hη⟩
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith [hs.2]
  rw [Metric.mem_thickening_iff]
  refine ⟨_, circ_mem_image hs' θ, (dist_circ s s' θ).trans_lt ?_⟩
  calc |s - s'| * (‖c1 - c0‖ + |R1 - R0|) ≤ |s - s'| * L := by
        gcongr; linarith
    _ < δ / (2 * L) * L := by gcongr
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

theorem hasDerivAt_circ_s (s θ : ℝ) :
    HasDerivAt (fun s => circ c0 c1 R0 R1 s θ) ((c1 - c0) + circleMap 0 (R1 - R0) θ) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((R0 + s * (R1 - R0) : ℝ) : ℂ)) ((R1 - R0 : ℝ) : ℂ) s := by
    have := (((hasDerivAt_id s).mul_const (R1 - R0)).const_add R0).ofReal_comp
    simpa using this
  have e : (fun s => circ c0 c1 R0 R1 s θ) = fun s : ℝ =>
      (c0 + (s : ℂ) * (c1 - c0)) + ((R0 + s * (R1 - R0) : ℝ) : ℂ) * exp (θ * I) := by
    funext s; simp [circ, circleMap]
  rw [e, show (c1 - c0) + circleMap 0 (R1 - R0) θ = 1 * (c1 - c0) + ((R1 - R0 : ℝ) : ℂ) * exp (θ * I) by
    simp [circleMap]]
  exact ((h1.mul_const (c1 - c0)).const_add c0).add (h2.mul_const (exp (θ * I)))

theorem hasDerivAt_rad_s (s θ : ℝ) :
    HasDerivAt (fun s => circleMap 0 (R0 + s * (R1 - R0)) θ * I) (circleMap 0 (R1 - R0) θ * I) s := by
  have h2 : HasDerivAt (fun s : ℝ => ((R0 + s * (R1 - R0) : ℝ) : ℂ)) ((R1 - R0 : ℝ) : ℂ) s := by
    have := (((hasDerivAt_id s).mul_const (R1 - R0)).const_add R0).ofReal_comp
    simpa using this
  have e : (fun s => circleMap 0 (R0 + s * (R1 - R0)) θ * I) = fun s : ℝ =>
      ((R0 + s * (R1 - R0) : ℝ) : ℂ) * exp (θ * I) * I := by
    funext s; simp [circleMap]
  rw [e, show circleMap 0 (R1 - R0) θ * I = ((R1 - R0 : ℝ) : ℂ) * exp (θ * I) * I by simp [circleMap]]
  exact (h2.mul_const _).mul_const I

theorem circleIntegral_circ (s : ℝ) :
    (∮ z in C(c0 + (s : ℂ) * (c1 - c0), R0 + s * (R1 - R0)), g z) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 (R0 + s * (R1 - R0)) θ * I * g (circ c0 c1 R0 R1 s θ) := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, circ]

/-- The integral over the circles of an affine family is locally constant. -/
theorem circ_hasDerivAt (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) {a b s0 : ℝ} (hs0 : s0 ∈ Ioo a b)
    (hab : ∀ s ∈ Icc a b, ∀ θ, circ c0 c1 R0 R1 s θ ∈ U) :
    HasDerivAt (fun s : ℝ => ∮ z in C(c0 + (s : ℂ) * (c1 - c0), R0 + s * (R1 - R0)), g z) 0 s0 := by
  set K := (fun p : ℝ × ℝ => circ c0 c1 R0 R1 p.1 p.2) '' (Icc a b ×ˢ Icc 0 (2 * Real.pi))
  have hKU : K ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hab p.1 hp.1 p.2
  have hmem : ∀ s ∈ Icc a b, ∀ θ, circ c0 c1 R0 R1 s θ ∈ K := fun s hs θ => circ_mem_image hs θ
  have hgc : ContinuousOn g U := hg.continuousOn
  have hg'c : ContinuousOn (deriv g) U := (hg.analyticOnNhd hU).deriv.continuousOn
  obtain ⟨B1, hB1⟩ := (circ_image_compact a b).exists_bound_of_continuousOn (hgc.mono hKU)
  obtain ⟨B2, hB2⟩ := (circ_image_compact a b).exists_bound_of_continuousOn (hg'c.mono hKU)
  have hcθ : ∀ s, Continuous fun θ => circ c0 c1 R0 R1 s θ := fun s =>
    (continuous_circ c0 c1 R0 R1).comp (Continuous.prodMk_right s)
  set v : ℝ → ℂ := fun θ => (c1 - c0) + circleMap 0 (R1 - R0) θ
  set F' : ℝ → ℝ → ℂ := fun s θ => circleMap 0 (R1 - R0) θ * I * g (circ c0 c1 R0 R1 s θ) +
    circleMap 0 (R0 + s * (R1 - R0)) θ * I * (deriv g (circ c0 c1 R0 R1 s θ) * v θ)
  have hgs : ∀ s ∈ Icc a b, Continuous fun θ => g (circ c0 c1 R0 R1 s θ) := fun s hs =>
    hgc.comp_continuous (hcθ s) fun θ => hKU (hmem s hs θ)
  have hg's : ∀ s ∈ Icc a b, Continuous fun θ => deriv g (circ c0 c1 R0 R1 s θ) := fun s hs =>
    hg'c.comp_continuous (hcθ s) fun θ => hKU (hmem s hs θ)
  have hF'c : ∀ s ∈ Icc a b, Continuous (F' s) := fun s hs =>
    ((((continuous_circleMap 0 _).mul continuous_const).mul (hgs s hs)).add
      (((continuous_circleMap 0 _).mul continuous_const).mul ((hg's s hs).mul
        (continuous_const.add (continuous_circleMap 0 _)))))
  have hs0' : s0 ∈ Icc a b := Ioo_subset_Icc_self hs0
  have hderiv : ∀ θ, ∀ s ∈ Ioo a b, HasDerivAt (fun s => circleMap 0 (R0 + s * (R1 - R0)) θ * I *
      g (circ c0 c1 R0 R1 s θ)) (F' s θ) s := by
    intro θ s hs
    have hd := (hg.differentiableAt (hU.mem_nhds (hKU (hmem s (Ioo_subset_Icc_self hs) θ)))).hasDerivAt
    exact (hasDerivAt_rad_s s θ).mul (hd.comp s (hasDerivAt_circ_s s θ))
  have hbound : ∀ θ, ∀ s ∈ Ioo a b, ‖F' s θ‖ ≤
      |R1 - R0| * B1 + (|R0| + (|a| + |b|) * |R1 - R0|) * (B2 * (‖c1 - c0‖ + |R1 - R0|)) := by
    intro θ s hs
    have hsK := hmem s (Ioo_subset_Icc_self hs) θ
    have hsa : |s| ≤ |a| + |b| := by
      rcases le_total 0 s with h | h
      · rw [abs_of_nonneg h]; linarith [le_abs_self b, hs.2, abs_nonneg a]
      · rw [abs_of_nonpos h]; linarith [neg_abs_le a, hs.1, abs_nonneg b]
    have hR : |R0 + s * (R1 - R0)| ≤ |R0| + (|a| + |b|) * |R1 - R0| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; gcongr
    have hv : ‖v θ‖ ≤ ‖c1 - c0‖ + |R1 - R0| := by
      refine (norm_add_le _ _).trans ?_; rw [norm_circleMap_zero]
    have e1 := hB1 _ hsK
    have e2 := hB2 _ hsK
    have hB1' : 0 ≤ B1 := (norm_nonneg _).trans e1
    have hB2' : 0 ≤ B2 := (norm_nonneg _).trans e2
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_circleMap_zero, norm_I, mul_one]
    gcongr
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * Real.pi)
    (F := fun s θ => circleMap 0 (R0 + s * (R1 - R0)) θ * I * g (circ c0 c1 R0 R1 s θ)) (F' := F')
    (x₀ := s0)
    (bound := fun _ => |R1 - R0| * B1 + (|R0| + (|a| + |b|) * |R1 - R0|) * (B2 * (‖c1 - c0‖ + |R1 - R0|))) (Ioo_mem_nhds hs0.1 hs0.2)
    (by
      filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with s hs
      exact (((continuous_circleMap 0 _).mul continuous_const).mul
        (hgs s (Ioo_subset_Icc_self hs))).aestronglyMeasurable)
    ((((continuous_circleMap 0 _).mul continuous_const).mul (hgs s0 hs0')).intervalIntegrable _ _)
    (hF'c s0 hs0').aestronglyMeasurable
    (Eventually.of_forall fun θ _ s hs => hbound θ s hs) intervalIntegrable_const
    (Eventually.of_forall fun θ _ s hs => hderiv θ s hs)
  have hz : ∫ θ in (0 : ℝ)..2 * Real.pi, F' s0 θ = 0 := by
    have hG : ∀ θ, HasDerivAt (fun θ => v θ * g (circ c0 c1 R0 R1 s0 θ)) (F' s0 θ) θ := by
      intro θ
      have hd := (hg.differentiableAt (hU.mem_nhds (hKU (hmem s0 hs0' θ)))).hasDerivAt
      have hv : HasDerivAt v (circleMap 0 (R1 - R0) θ * I) θ :=
        (hasDerivAt_circleMap 0 (R1 - R0) θ).const_add (c1 - c0)
      exact (hv.mul (hd.comp θ (hasDerivAt_circleMap _ _ θ))).congr_deriv (by simp only [F', Function.comp_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG θ)
      ((hF'c s0 hs0').intervalIntegrable _ _)]
    have hp1 : v (2 * Real.pi) = v 0 := by
      simp only [v]; rw [show (2 * Real.pi) = 0 + 2 * Real.pi by ring, periodic_circleMap 0 _ 0]
    have hp2 : circ c0 c1 R0 R1 s0 (2 * Real.pi) = circ c0 c1 R0 R1 s0 0 := by
      rw [show (2 * Real.pi) = 0 + 2 * Real.pi by ring, circ_periodic s0 0]
    simp only [hp1, hp2, sub_self]
  rw [← hz]
  simpa only [circleIntegral_circ] using hmain.2

/-- **Cauchy's theorem for moving circles**: the integral of a holomorphic function over the circles of an affine
family that stays in the domain does not change. -/
theorem circleIntegral_homotopy (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, circ c0 c1 R0 R1 s θ ∈ U) :
    (∮ z in C(c0, R0), g z) = ∮ z in C(c1, R1), g z := by
  obtain ⟨ε, hε, hO⟩ := circ_margin hU hsub
  have hd : ∀ s ∈ Ioo (-ε) (1 + ε),
      HasDerivAt (fun s : ℝ => ∮ z in C(c0 + (s : ℂ) * (c1 - c0), R0 + s * (R1 - R0)), g z) 0 s := by
    intro s hs
    refine circ_hasDerivAt hU hg (a := (s - ε) / 2) (b := (s + 1 + ε) / 2) ⟨?_, ?_⟩ ?_
    · linarith [hs.1]
    · linarith [hs.2]
    · intro t ht θ
      exact hO t ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩ θ
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
    (show (0 : ℝ) ∈ Ioo (-ε) (1 + ε) from ⟨by linarith, by linarith⟩)
    (show (1 : ℝ) ∈ Ioo (-ε) (1 + ε) from ⟨by linarith, by linarith⟩)
  simpa using this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polyJ_line' {Ψ : E → ℝ} (n : ℕ) (w : E) :
    taylorCoeff n (fun t => Ψ (t • w)) = polyJ Ψ (fun k => if k = 1 then w else 0) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyJ, jpoly, taylorCoeff]
  · exact polyJ_line hn w

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The W-part along `Ũ^{(t)}`**: `Σ_q [tⁿ] φ_q(t rB_q Ã) = [tⁿ] 𝒦̃`-entry. -/
theorem exact_W2 (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalAction N c Cj)
    (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    ∑' q : Pt ℤ × Finset (Link ℤ), taylorCoeff n (fun t =>
      phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (t • rB q.2 q.1 (aT K.b X))) =
      taylorCoeff n (fun t => actionHess W.toLocalTerms (magTilde K.b X t) e e' Y Y') := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 2 n
  obtain ⟨δ', C', hδ', -, hJ⟩ := jet_bound (N := N) 2
  have key : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      (fun t => hterm (W.a q.2) q.1 (magTilde K.b X t) e e' Y Y') =ᶠ[𝓝 t₀]
        fun t => phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) (β2 q.2 q.1 e e' Y Y')
          ((t - t₀) • rB q.2 q.1 (aT K.b X)) := by
    intro q t₀
    have hcn : Continuous fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖ := by fun_prop
    have hc : Tendsto (fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖) (𝓝 t₀) (𝓝 0) := by
      simpa using hcn.tendsto t₀
    filter_upwards [hc.eventually (gt_mem_nhds hδ')] with t ht
    have hD := (hJ q.2 (W.a q.2) (W.dep q.2) (W.smooth q.2) (translate q.1 (magTilde K.b X t₀))
      (rB q.2 q.1 ((t - t₀) • aT K.b X)) (by rw [rB_smul]; exact ht)).1
    rw [magTilde_shift K.b X t t₀, hterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ _ _ hD, rB_smul]
    rfl
  have hcd : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      ContDiffAt ℝ n (phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) (β2 q.2 q.1 e e' Y Y')) 0 :=
    fun q t₀ => (hW W.toLocalTerms q.2 _ _ 0 (by rw [norm_zero]; exact hδ) n le_rfl).1
  have hpe : (0 : ℝ) ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  have hu : ∀ i ≤ n, Summable (fun q => C * (‖Y‖ * ‖Y'‖) * (3 * (pdist e.1 0 : ℝ) + 3) ^ i *
      wq W.toLocalTerms (2 + n) (4 * (2 + n) + i) e q) := fun i _ =>
    (summable_wq W.toLocalTerms (2 + n) (4 * (2 + n) + i) e).mul_left _
  have hbd : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t₀ : ℝ,
      |iteratedDeriv i (fun t => hterm (W.a q.2) q.1 (magTilde K.b X t) e e' Y Y') t₀| ≤
        C * (‖Y‖ * ‖Y'‖) * (3 * (pdist e.1 0 : ℝ) + 3) ^ i *
          wq W.toLocalTerms (2 + n) (4 * (2 + n) + i) e q := by
    intro i hi q t₀
    rw [(key q t₀).iteratedDeriv_eq i]
    refine (abs_iteratedDeriv_line_le (hcd q t₀) _ t₀ hi).trans ?_
    have h2 := (hW W.toLocalTerms q.2 (translate q.1 (magTilde K.b X t₀)) (β2 q.2 q.1 e e' Y Y') 0
      (by rw [norm_zero]; exact hδ) i hi).2
    rw [prod_norm_β2] at h2
    have hd0 : (0 : ℝ) ≤ (dOrigin q.2 : ℝ) := Nat.cast_nonneg _
    have hcn : 0 ≤ (cNorm (W.a q.2) q.2 (2 + n)).toReal := ENNReal.toReal_nonneg
    by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
    · have hw := norm_rB_aT_le K.b hb X hX q.2 q.1 e he
      have hrv : ‖rv q.2 q.1 e Y‖ * ‖rv q.2 q.1 e' Y'‖ ≤ ‖Y‖ * ‖Y'‖ :=
        mul_le_mul (norm_rv_le _ _ _ _) (norm_rv_le _ _ _ _) (norm_nonneg _) (norm_nonneg _)
      have hwq : wq W.toLocalTerms (2 + n) (4 * (2 + n) + i) e q =
          (1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n) + i) * (cNorm (W.a q.2) q.2 (2 + n)).toReal := if_pos he
      have hD := h2.trans (mul_le_mul_of_nonneg_left hrv (by positivity))
      have hwi := pow_le_pow_left₀ (norm_nonneg _) hw i
      rw [hwq]
      have hA : 0 ≤ C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n)) * (cNorm (W.a q.2) q.2 (2 + n)).toReal) *
          (‖Y‖ * ‖Y'‖) := by positivity
      have hM := mul_le_mul hD hwi (pow_nonneg (norm_nonneg _) i) hA
      refine hM.trans (le_of_eq ?_)
      rw [mul_pow, pow_add]; ring
    · have h0 : rv q.2 q.1 e Y = 0 := rv_eq_zero q.2 q.1 e Y he
      have hn0 : ‖rv q.2 q.1 e Y‖ = 0 := by rw [h0, norm_zero]
      rw [hn0, zero_mul, mul_zero] at h2
      have h3 := le_antisymm h2 (norm_nonneg _)
      rw [h3, zero_mul]
      exact mul_nonneg (by positivity) (wq_nonneg _ _ _ _ _)
  have hcont : ∀ q : Pt ℤ × Finset (Link ℤ),
      ContDiffOn ℝ n (fun t => hterm (W.a q.2) q.1 (magTilde K.b X t) e e' Y Y') (Ioo (-1) 1) :=
    fun q t₀ _ => ((contDiffAt_line (hcd q t₀) _ t₀).congr_of_eventuallyEq (key q t₀)).contDiffWithinAt
  have hT := taylorCoeff_tsum (by norm_num : (-1 : ℝ) < 0) one_pos hcont _ hu fun i hi q t₀ _ => hbd i hi q t₀
  have hA : (fun t => actionHess W.toLocalTerms (magTilde K.b X t) e e' Y Y') =
      fun t => ∑' q : Pt ℤ × Finset (Link ℤ), hterm (W.a q.2) q.1 (magTilde K.b X t) e e' Y Y' := rfl
  rw [hA, hT]
  refine tsum_congr fun q => YMFlow.Lib.Misc.taylorCoeff_congr ?_ n
  have h1 : (fun t : ℝ => phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (t • rB q.2 q.1 (aT K.b X))) =
      fun t => phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X 0)) (β2 q.2 q.1 e e' Y Y')
        ((t - 0) • rB q.2 q.1 (aT K.b X)) := by
    funext t; simp only [sub_zero, magTilde_zero]; rfl
  rw [h1]
  exact (key q 0).symm

/-- **The coarse terms along `(U^{(t)}, Ũ^{(t)})`.** -/
theorem exact_rho2 (K : Construction N ε) (X : Lie N) (e e' : Link ℤ) (Y Y' : Lie N) (f : Link ℤ) (n : ℕ) :
    polyJ (Ψρ2 K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) n =
      taylorCoeff n (fun t => hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t)
        e e' Y Y') := by
  set w : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) := (1, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))
  have hc : (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) =
      fun k => if k = 1 then w else 0 := by
    funext k; rw [rB_bJ]; split_ifs <;> rfl
  rw [hc, ← polyJ_line']
  refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ n
  have hR := (contDiffAt_Rρ K f.2 (magA1 X f) 2).eventually (by simp)
  have hcurve : Tendsto (fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) (𝓝 0) (𝓝 0) := by
    have hcn : Continuous fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) :
        ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by fun_prop
    have h0 : ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N), (0 : ℝ) • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) =
        (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by rw [zero_smul]; rfl
    have := hcn.tendsto 0
    rwa [h0] at this
  filter_upwards [hcurve.eventually hR] with t ht
  have hD : ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f)) (t, (0, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (t • aT K.b X))) := by
    rw [rB_smul]; exact ht
  rw [magTilde_eq, show magField X t f = expSU (t • magA1 X f) from magField_eq_expMul X t f,
    hterm_rho_eq K f.2 (magA1 X f) t (coarseZ K.b f.1) (t • aT K.b X) e e' Y Y' hD, rB_smul]
  simp only [w, Prod.smul_mk, smul_eq_mul, mul_one]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ}

/-- `ρ ∘ exp`. -/
def phiE (X : Lie N) : ℝ := YMFlow.rho (expSU X)

/-- `M ↦ -Re tr M / N`. -/
def trN (N : ℕ) : YMFlow.Lib.SUChart.Mat N →L[ℝ] ℝ :=
  (-(N : ℝ)⁻¹) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap)

theorem trN_apply (M : YMFlow.Lib.SUChart.Mat N) : trN N M = -(M.trace.re / N) := by
  simp [trN, Matrix.traceLinearMap, div_eq_inv_mul]

theorem phiE_eq : (phiE : Lie N → ℝ) = (fun _ => (1 : ℝ)) + (trN N ∘ NormedSpace.exp) ∘ YMFlow.Lib.SUChart.iota N := by
  funext X
  simp only [phiE, YMFlow.rho, Pi.add_apply, Function.comp_apply, trN_apply, YMFlow.Lib.SUChart.iota_apply]
  rw [sub_eq_add_neg]
  rfl

theorem contDiff_trN_exp : ContDiff ℝ ⊤ ((trN N ∘ NormedSpace.exp) ∘ YMFlow.Lib.SUChart.iota N) :=
  ((trN N).contDiff.comp YMFlow.Lib.SUChart.contDiff_exp_mat).comp (YMFlow.Lib.SUChart.iota N).contDiff

theorem contDiff_phiE {k : WithTop ℕ∞} : ContDiff ℝ k (phiE : Lie N → ℝ) := by
  rw [phiE_eq]
  exact contDiff_const.add (contDiff_trN_exp.of_le le_top)

theorem iteratedFDeriv_exp_two (A B : YMFlow.Lib.SUChart.Mat N) :
    iteratedFDeriv ℝ 2 (NormedSpace.exp : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) 0 ![A, B] = (2 : ℝ)⁻¹ • (A * B + B * A) := by
  have h := (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := YMFlow.Lib.SUChart.Mat N)).iteratedFDeriv_eq_sum_of_completeSpace
    (n := 2) ![A, B]
  refine h.trans ?_
  have hP : ∀ σ : Equiv.Perm (Fin 2), (σ = 1) ∨ (σ = Equiv.swap 0 1) := by decide
  rw [Fintype.sum_eq_add (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) (by decide)]
  · simp [NormedSpace.expSeries, smul_add]
  · intro σ hσ
    rcases hP σ with h | h <;> simp_all

theorem trN_mat_eq_zero (X : Lie N) : trN N X.mat = 0 := by
  have h : X.mat.trace = 0 := X.2.2
  rw [trN_apply, h]; simp

theorem iteratedFDeriv_phiE_two (X X' : Lie N) : iteratedFDeriv ℝ 2 phiE (0 : Lie N) ![X, X'] = inner ℝ X X' := by
  rw [phiE_eq, iteratedFDeriv_add_apply contDiff_const.contDiffAt (contDiff_trN_exp.of_le le_top).contDiffAt,
    iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_add]
  have h1 := iteratedFDeriv_comp_right_at (YMFlow.Lib.SUChart.iota N) (f := trN N ∘ NormedSpace.exp) (n := 2) (x := (0 : Lie N))
    (((trN N).contDiff.comp YMFlow.Lib.SUChart.contDiff_exp_mat).contDiffAt) le_rfl
  refine (congrArg (fun F => F ![X, X']) h1).trans ?_
  have h3 := (trN N).iteratedFDeriv_comp_left (f := NormedSpace.exp) (x := (0 : YMFlow.Lib.SUChart.Mat N))
    (YMFlow.Lib.SUChart.contDiff_exp_mat (n := 2)).contDiffAt le_rfl
  have h2 : (fun i => YMFlow.Lib.SUChart.iota N (![X, X'] i)) = ![X.mat, X'.mat] := by
    funext i; fin_cases i <;> rfl
  erw [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, h3, h2]
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, iteratedFDeriv_exp_two,
    map_smul, map_add]
  erw [trN_apply, trN_apply]
  rw [Matrix.trace_mul_comm X'.mat X.mat]
  show _ = -(X.mat * X'.mat).trace.re / N
  simp only [smul_eq_mul]
  ring

theorem fderiv_phiE_zero : fderiv ℝ (phiE : Lie N → ℝ) 0 = 0 := by
  have he : HasFDerivAt (NormedSpace.exp : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) (ContinuousLinearMap.id ℝ (YMFlow.Lib.SUChart.Mat N)) (YMFlow.Lib.SUChart.iota N 0) := by
    rw [map_zero]; exact YMFlow.Lib.SUChart.hasStrictFDerivAt_exp_mat.hasFDerivAt
  have h := (hasFDerivAt_const (1 : ℝ) (0 : Lie N)).add
    (((trN N).hasFDerivAt.comp _ he).comp (0 : Lie N) (YMFlow.Lib.SUChart.iota N).hasFDerivAt)
  have h' : fderiv ℝ (phiE : Lie N → ℝ) 0 = 0 + ((trN N).comp (ContinuousLinearMap.id ℝ (YMFlow.Lib.SUChart.Mat N))).comp (YMFlow.Lib.SUChart.iota N) := by
    rw [phiE_eq]; exact h.fderiv
  rw [h']
  ext X
  simp [YMFlow.Lib.SUChart.iota_apply, trN_mat_eq_zero]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- The fine field `exp(b) exp(v)` on the links of `SB`. -/
def Gq (K : Construction N ε) (x : (YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) : Field ℤ (SU N) :=
  expMul (extendZero (YMFlow.Lib.Taylor.XB K) x.1) (expMul (extendZero (YMFlow.Lib.Taylor.XB K) x.2) 1)

/-- `log(Q_i(exp(b) exp(v)) exp(tA)⁻¹)` for `x = (t, b, v)`. -/
def Lq (K : Construction N ε) (i : Dir) (A : Lie N) (x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) : Lie N :=
  logSU (K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹)

theorem Rρ_eq_rho (K : Construction N ε) (i : Dir) (A : Lie N) (x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) :
    Rρ K i A x = YMFlow.rho (expSU (x.1 • A) * (K.q i (Gq K x.2))⁻¹) := rfl

/-- The identity from entry functions to matrices. -/
def toMat (N : ℕ) : (Fin N → Fin N → ℂ) →L[ℝ] YMFlow.Lib.SUChart.Mat N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Matrix.of w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The matrix of `Q_i(exp(μ(b, v))) exp(tA)⁻¹`. -/
def Mq (K : Construction N ε) (i : Dir) (A : Lie N) (L : YMFlow.Lib.SUChart.Mat N → Lie N)
    (x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) : YMFlow.Lib.SUChart.Mat N :=
  toMat N (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 (muL L (YMFlow.Lib.Taylor.XB K) x.2)) * NormedSpace.exp ((-x.1) • A.mat)

theorem expMul_extendZero_zero (S : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    expMul (extendZero S (0 : S → Lie N)) U = U := by
  funext l
  simp only [expMul, extendZero]
  split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']

theorem Mq_zero (K : Construction N ε) (i : Dir) (A : Lie N) {L : YMFlow.Lib.SUChart.Mat N → Lie N}
    (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (hq1 : K.q i 1 = 1) : Mq K i A L 0 = 1 := by
  unfold Mq
  rw [show (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).2 = 0 from rfl, muL_zero hL,
    show (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).1 = 0 from rfl, neg_zero, zero_smul,
    NormedSpace.exp_zero, mul_one]
  have : chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 0 = fun s t => ((K.q i 1 : SU N) : YMFlow.Lib.SUChart.Mat N) s t := by
    unfold chartSU; rw [expMul_extendZero_zero]
  rw [this, hq1]
  rfl

theorem contDiffAt_Mq (K : Construction N ε) (i : Dir) (A : Lie N) {L : YMFlow.Lib.SUChart.Mat N → Lie N} {k : ℕ}
    (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (hLc : ContDiff ℝ k L) : ContDiffAt ℝ k (Mq K i A L) 0 := by
  have hq : ContDiffAt ℝ k (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1)
      (muL L (YMFlow.Lib.Taylor.XB K) (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).2) := by
    rw [show (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).2 = 0 from rfl, muL_zero hL]
    exact (YMFlow.Lib.Taylor.contDiffAt_qchart K i).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 (muL L (YMFlow.Lib.Taylor.XB K) x.2)) 0 :=
    ContDiffAt.comp (f := fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) => muL L (YMFlow.Lib.Taylor.XB K) x.2) 0 hq
      ((contDiff_muL hLc (YMFlow.Lib.Taylor.XB K)).comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ k (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      NormedSpace.exp ((-x.1) • A.mat)) 0 :=
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.neg.smul contDiff_const)).contDiffAt
  exact ((toMat N).contDiff.contDiffAt.comp 0 h2).mul h3

/-- **The matrix near `0`.** -/
theorem q_near (K : Construction N ε) (i : Dir) (A : Lie N) {L : YMFlow.Lib.SUChart.Mat N → Lie N}
    (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))),
      ((K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) = Mq K i A L x := by
  obtain ⟨δ, hδ, hnear⟩ := gc_eq_near hL
  have hm : ∀ᶠ x in 𝓝 (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))), ‖x.2‖ < δ := by
    have : Tendsto (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) => ‖x.2‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_snd.norm.tendsto (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hm] with x hx
  have h1 := hnear (YMFlow.Lib.Taylor.XB K) (K.q i) (dep_q K i) 1 x.2 hx
  unfold Gq
  rw [h1, YMFlow.Lib.SUChart.expSU_inv]
  rfl

theorem logSU_eq_lg_near :
    ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), ∀ W : SU N, (W : YMFlow.Lib.SUChart.Mat N) = M → logSU W = YMFlow.Lib.SUChart.lg N M := by
  filter_upwards [YMFlow.Lib.SUChart.eventually_logSeries_eq_lmat] with M h W hW
  show skewPart (logSeries (W : YMFlow.Lib.SUChart.Mat N)) = YMFlow.Lib.SUChart.skewL N (YMFlow.Lib.SUChart.lmat N M)
  rw [hW, h]; rfl

end YMFlow.Lib.Taylor
