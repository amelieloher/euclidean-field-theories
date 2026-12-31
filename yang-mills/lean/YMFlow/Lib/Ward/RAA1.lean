module

public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Paper.Defs.S11
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.M3.Statements.Joint
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.InnerProductSpace.Trace
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Ward.PK2
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.PK3
public import YMFlow.Lib.Ward.Ward11
public import YMFlow.Lib.Ward.RU1
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.RV6
public import YMFlow.Lib.Ward.RM1
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Ward.Ward08

/-!
# YMFlow.Lib.Ward.RAA1

Library subject `Ward`: declarations used by other proofs
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.JW`
- `YMFlow.M3.Proofs.Ward.JS`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Ward.JW`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

/-! ## The Haar densities -/

/-- The Haar densities of both fields. -/
def HHj (H : HaarChart N) (b : ℕ) (X : Lie N) (t : ℝ) (A : JLink → Lie N) : ℝ :=
  negLogHaar H (fineX b X) t (jFine A) + negLogHaar H X t (jCoarse A)

theorem negLogHaar_sum (H : HaarChart N) (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (hA : ∀ e ∉ S, A e = 0) : negLogHaar H X t A = ∑ e ∈ S, YMFlow.Lib.Ward.hL H X e t (A e) := by
  unfold negLogHaar
  refine tsum_eq_sum fun e he => ?_
  rw [hA e he, YMFlow.Lib.Misc.matAct_zero, YMFlow.Lib.Ward.logUpsilonNeg_zero]

theorem HHj_sum (H : HaarChart N) (b : ℕ) (X : Lie N) (t : ℝ) (A : JLink → Lie N) (S : Finset JLink)
    (hA : ∀ e ∉ S, A e = 0) : HHj H b X t A = ∑ e ∈ S, YMFlow.Lib.Ward.hJ H b X e t (A e) := by
  classical
  unfold HHj
  rw [negLogHaar_sum H _ t (jFine A) S.toLeft fun e he => hA _ fun q => he (Finset.mem_toLeft.2 q),
    negLogHaar_sum H _ t (jCoarse A) S.toRight fun e he => hA _ fun q => he (Finset.mem_toRight.2 q)]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.sum_disjSum]
  rfl

theorem HHj_SmL (H : HaarChart N) (b : ℕ) (X : Lie N) (t : ℝ) (n : ℕ) (l : List (JLink × Lie N)) : YMFlow.Lib.Taylor.SmL n (HHj H b X t) 0 l := by
  classical
  have h := YMFlow.Lib.Taylor.SmL_sum (l.map Prod.fst).toFinset (n := n) (l := l) (B := 0)
    (F := fun e (A : JLink → Lie N) => YMFlow.Lib.Ward.hJ H b X e t (A e)) fun e _ => YMFlow.Lib.Ward.SmL_link ((YMFlow.Lib.Ward.gaugeV_joint H b X).hsm e t n) e l
  unfold YMFlow.Lib.Taylor.SmL at h ⊢
  rw [YMFlow.Lib.Ward.slice_congr_supp l fun A hA => HHj_sum H b X t A (l.map Prod.fst).toFinset fun e he =>
    hA e fun q => he (List.mem_toFinset.2 q)]
  exact h

theorem HHj_one (H : HaarChart N) (b : ℕ) (X : Lie N) (t : ℝ) (i : JLab N) : YMFlow.Lib.Taylor.dD (HHj H b X t) 0 [YMFlow.Lib.Ward.dL i] = 0 := by
  have g := YMFlow.Lib.Ward.gaugeV_joint H b X
  rw [YMFlow.Lib.Ward.dD_congr_supp (G := fun A => YMFlow.Lib.Ward.hJ H b X i.1 t (A i.1)) [YMFlow.Lib.Ward.dL i] fun A hA => ?_, YMFlow.Lib.Ward.dD_link_one i.1 _ (g.hsm i.1 t 1)]
  · rw [g.hD]; simp
  · rw [HHj_sum H b X t A {i.1} fun e he => hA e (by simpa [YMFlow.Lib.Ward.dL] using he), Finset.sum_singleton]

theorem HHj_two (H : HaarChart N) (b : ℕ) (X : Lie N) (t : ℝ) (i j : JLab N) :
    YMFlow.Lib.Taylor.dD (HHj H b X t) 0 [YMFlow.Lib.Ward.dL i, YMFlow.Lib.Ward.dL j] = YMFlow.Lib.Ward.vH2 (YMFlow.Lib.Ward.hJ H b X) i j t :=
  YMFlow.Lib.Ward.dD_haar (YMFlow.Lib.Ward.hJ H b X) t (fun e => (YMFlow.Lib.Ward.gaugeV_joint H b X).hsm e t 2) i j fun A hA =>
    HHj_sum H b X t A _ fun e he => hA e fun q => he (by simpa using q)

section W

variable {ε : ℝ} (K : Construction N ε) {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N)

theorem w_joint (t : ℝ) {m : ℕ} (hm : m ≠ 0) (is : Fin m → JLab N) :
    labDeriv (fun A => W1.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) +
      negLogHaar H (fineX K.b X) t (jFine A) + negLogHaar H X t (jCoarse A)) is =
    YMFlow.Lib.Ward.emb (YMFlow.Lib.Ward.PhL W1.toLocalTerms (fineX K.b X)) (List.ofFn is) t + YMFlow.Lib.Taylor.dD (HHj H K.b X t) 0 ((List.ofFn is).map YMFlow.Lib.Ward.dL) := by
  have hl : List.ofFn is ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; exact hm
  have e : (fun A : JLink → Lie N => W1.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) +
      negLogHaar H (fineX K.b X) t (jFine A) + negLogHaar H X t (jCoarse A)) = fun A =>
      W1.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) + HHj H K.b X t A :=
    funext fun A => add_assoc _ _ _
  rw [YMFlow.Lib.Ward.labDeriv_eq, e, YMFlow.Lib.Ward.dD_add (YMFlow.Lib.Ward.SmL_fineDiff _ _ t _ _) (HHj_SmL H K.b X t _ _), YMFlow.Lib.Ward.dD_fineDiff _ _ t hl]

theorem w1_joint (i : JLab N) : YMFlow.Lib.Ward.T3.mk (jointWVert K W1 H X ![i]) = YMFlow.Lib.Ward.tT (YMFlow.Lib.Ward.emb (YMFlow.Lib.Ward.PhL W1.toLocalTerms (fineX K.b X)) [i]) := by
  refine YMFlow.Lib.Ward.T3.ext fun n => ?_
  rw [YMFlow.Lib.Ward.tT_apply]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  refine (w_joint K W1 H X t one_ne_zero ![i]).trans ?_
  have := HHj_one H K.b X t i
  exact (congrArg (_ + ·) this).trans (add_zero _)

theorem w2_joint (i j : JLab N) : YMFlow.Lib.Ward.T3.mk (jointWVert K W1 H X ![i, j]) =
    YMFlow.Lib.Ward.tT fun t => YMFlow.Lib.Ward.emb (YMFlow.Lib.Ward.PhL W1.toLocalTerms (fineX K.b X)) [i, j] t + YMFlow.Lib.Ward.vH2 (YMFlow.Lib.Ward.hJ H K.b X) i j t := by
  refine YMFlow.Lib.Ward.T3.ext fun n => ?_
  rw [YMFlow.Lib.Ward.tT_apply]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  refine (w_joint K W1 H X t two_ne_zero ![i, j]).trans ?_
  exact congrArg (_ + ·) (HHj_two H K.b X t i j)

end W

/-! ## `𝒟` -/

theorem dV_joint {b : ℕ} (hb : 0 < b) (X : Lie N) {m : ℕ} (is : Fin m → JLab N) (k : JLab N) (φ : GLab N) :
    YMFlow.Lib.Ward.T3.mk (fun n => jointDker b X is n k.1 φ.1 k.2 φ.2) = YMFlow.Lib.Ward.tT fun t =>
      YMFlow.Lib.Taylor.dD (fun A : JLink → Lie N => inner ℝ (lieBasis N k.2) (YMFlow.Lib.Ward.vJ b X k.1 φ t (A k.1))) 0 ((List.ofFn is).map YMFlow.Lib.Ward.dL) := by
  refine YMFlow.Lib.Ward.T3.ext fun n => ?_
  rw [YMFlow.Lib.Ward.tT_apply]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  rw [YMFlow.Lib.Ward.labDeriv_eq]
  exact YMFlow.Lib.Ward.dD_congr (YMFlow.Lib.Ward.sliceNhd_coord k.1 (YMFlow.Lib.Ward.eventually_jointDA hb X t k.1 φ)) (fun A hA => by rw [hA A rfl]) _

end YMFlow.Lib.Ward

end

-- from `YMFlow.M3.Proofs.Ward.JS`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

/-! ## The weights and the cells -/

theorem ptR_scale {b : ℕ} (hb : 0 < b) (y : Dir → ℝ) : enorm4 y = (b : ℝ) * enorm4 ((b : ℝ)⁻¹ • y) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : esq y = (b : ℝ) ^ 2 * esq ((b : ℝ)⁻¹ • y) := by
    unfold esq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  unfold enorm4
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hb'.le]

theorem isWt_joint {b : ℕ} (hb : 0 < b) : YMFlow.Lib.Ward.IsWt (YMFlow.Lib.Ward.wS (N := N) (jointLinkSites b)) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine YMFlow.Lib.Ward.isWt_of (T := Bool × Dir) (fun e : JLink => Sum.elim Prod.fst Prod.fst e)
    (fun e => Sum.elim (fun e => (true, e.2)) (fun e => (false, e.2)) e) (fun a a' h => ?_) (C := 2 * b) fun e => ?_
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases a with a | a <;> rcases a' with a' | a' <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h1 h2
    · exact congrArg Sum.inl (Prod.ext h1 h2.2)
    · exact absurd h2.1 (by simp)
    · exact absurd h2.1 (by simp)
    · exact congrArg Sum.inr (Prod.ext h1 h2.2)
  · cases e with
    | inl e =>
      show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • midpt e))
      have h1 := YMFlow.Lib.Ward.ptR_le_midpt e
      have h2 := ptR_scale hb (midpt e)
      have h3 := YMFlow.Lib.Misc.enorm4_nonneg ((b : ℝ)⁻¹ • midpt e)
      nlinarith
    | inr e =>
      show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 (midpt e))
      have h1 := YMFlow.Lib.Ward.ptR_le_midpt e
      have h3 := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
      nlinarith

/-- The points of the coarse cell at the origin. -/
def cpt (b : ℕ) (p : Dir → Fin b) : Pt ℤ := fun k => ((p k : ℕ) : ℤ)

theorem cpt_bij {b : ℕ} (hb : 0 < b) : Function.Bijective fun p : Pt ℤ × (Dir → Fin b) => cpt b p.2 + coarseZ b p.1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hd : ∀ p : Pt ℤ × (Dir → Fin b), YMFlow.Lib.Misc.cellOf b (cpt b p.2 + coarseZ b p.1) = p.1 := fun p => by
    rw [YMFlow.Lib.Ward.cellOf_add_coarse hb]
    have : YMFlow.Lib.Misc.cellOf b (cpt b p.2) = 0 := funext fun k => by
      have h1 : cpt b p.2 k < (b : ℤ) := by unfold cpt; exact_mod_cast (p.2 k).2
      exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h1
    rw [this, zero_add]
  refine ⟨fun p q h => ?_, fun x => ?_⟩
  · have h1 : p.1 = q.1 := by rw [← hd p, ← hd q]; exact congrArg _ h
    have h2 : cpt b p.2 = cpt b q.2 := by
      have h' : cpt b p.2 + coarseZ b p.1 = cpt b q.2 + coarseZ b q.1 := h
      rw [h1] at h'; exact add_right_cancel h'
    refine Prod.ext h1 (funext fun k => Fin.ext ?_)
    have := congrFun h2 k
    simp only [cpt] at this
    exact_mod_cast this
  · refine ⟨(YMFlow.Lib.Misc.cellOf b x, fun k => ⟨(x k % b).toNat, ?_⟩), funext fun k => ?_⟩
    · have h1 := Int.emod_lt_of_pos (x k) hb'
      have h2 := Int.emod_nonneg (x k) hb'.ne'
      omega
    · show (((x k % b).toNat : ℕ) : ℤ) + (b : ℤ) * (x k / b) = x k
      rw [Int.toNat_of_nonneg (Int.emod_nonneg (x k) hb'.ne')]
      exact Int.emod_add_mul_ediv (x k) b

/-- The joint links of the coarse cell at the origin. -/
def c0J (b : ℕ) : (Dir → Fin b) × Dir ⊕ Dir → JLink := Sum.elim (fun p => .inl (cpt b p.1, p.2)) fun i => .inr (0, i)

theorem cell_joint {b : ℕ} (hb : 0 < b) : YMFlow.Lib.Ward.IsCell ((Dir → Fin b) × Dir ⊕ Dir) (jointLinkSites b).shift (jointCell (N := N) b)
    (c0J b) (Equiv.refl _) where
  cell_eq c := by rcases c with ⟨p | i, α⟩ <;> rfl
  bij := by
    have hp := cpt_bij hb
    refine ⟨?_, ?_⟩
    · rintro ⟨u, p | i⟩ ⟨u', p' | i'⟩ h
      · have h' : ((cpt b p.1 + coarseZ b u, p.2) : Link ℤ) = (cpt b p'.1 + coarseZ b u', p'.2) := Sum.inl.inj h
        have h1 := hp.1 (a₁ := (u, p.1)) (a₂ := (u', p'.1)) (congrArg Prod.fst h')
        have h2 : p.2 = p'.2 := (Prod.ext_iff.1 h').2
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
        exact Prod.ext h3 (congrArg Sum.inl (Prod.ext h4 h2))
      · exact absurd (show (Sum.inl _ : JLink) = Sum.inr _ from h) (by simp)
      · exact absurd (show (Sum.inr _ : JLink) = Sum.inl _ from h) (by simp)
      · have h' : (((0 : Pt ℤ) + u, i) : Link ℤ) = ((0 : Pt ℤ) + u', i') := Sum.inr.inj h
        have h1 : (0 : Pt ℤ) + u = 0 + u' := congrArg Prod.fst h'
        rw [zero_add, zero_add] at h1
        have h2 : i = i' := congrArg Prod.snd h'
        rw [h1, h2]
    · rintro (e | e)
      · obtain ⟨⟨u, p⟩, h⟩ := hp.2 e.1
        exact ⟨(u, .inl (p, e.2)), congrArg Sum.inl (Prod.ext h rfl)⟩
      · exact ⟨(e.1, .inr e.2), congrArg Sum.inr (Prod.ext (zero_add _) rfl)⟩

theorem gcell_joint {b : ℕ} (hb : 0 < b) : YMFlow.Lib.Ward.IsCell (Dir → Fin b) (finePtSites b).shift (jointGCell (N := N) b) (cpt b)
    (Equiv.refl _) where
  cell_eq _ := rfl
  bij := cpt_bij hb

/-! ## The data -/

section Data

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

theorem ofS_joint {τ : ℝ} (hτ : YMFlow.Lib.Ward.CpTau K X τ) :
    YMFlow.Lib.Ward.VD.ofS (jointSpace K W0 X W1 H) (YMFlow.Lib.Ward.wS (jointLinkSites K.b)) (YMFlow.Lib.Ward.wS (finePtSites K.b)) (fun φ => YMFlow.Lib.Ward.sJ K.b φ.1 ×ˢ Finset.univ) YMFlow.Lib.Ward.cCC =
      YMFlow.Lib.Ward.mkVD (YMFlow.Lib.Ward.wS (jointLinkSites K.b)) (YMFlow.Lib.Ward.wS (finePtSites K.b)) (YMFlow.Lib.Ward.sJ K.b) (YMFlow.Lib.Ward.vJ K.b X) (YMFlow.Lib.Ward.hJ H K.b X) (YMFlow.Lib.Ward.PhJ K X W0 τ)
        (YMFlow.Lib.Ward.emb (YMFlow.Lib.Ward.PhL W1.toLocalTerms (fineX K.b X))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have g := YMFlow.Lib.Ward.gaugeV_joint H K.b X
  exact YMFlow.Lib.Ward.ofS_mk (fun i j => YMFlow.Lib.Ward.phiV_joint K X W0 hτ two_ne_zero ![i, j])
    (fun i j k => YMFlow.Lib.Ward.phiV_joint K X W0 hτ three_ne_zero ![i, j, k])
    (fun i j k l => YMFlow.Lib.Ward.phiV_joint K X W0 hτ four_ne_zero ![i, j, k, l])
    (fun k φ => (dV_joint hb X ![] k φ).trans (congrArg YMFlow.Lib.Ward.tT (funext fun t => g.dD0 k φ t)))
    (fun i k φ => (dV_joint hb X ![i] k φ).trans (congrArg YMFlow.Lib.Ward.tT (funext fun t => g.dD1 i k φ t)))
    (fun i j k φ => (dV_joint hb X ![i, j] k φ).trans (congrArg YMFlow.Lib.Ward.tT (funext fun t => g.dD2 i j k φ t)))
    (fun i => w1_joint K W1 H X i) fun i j => w2_joint K W1 H X i j

theorem statEv_fine {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hst : ∀ t, |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0) :
    YMFlow.Lib.Ward.StatEv W (fineX K.b X) := by
  refine YMFlow.Lib.Ward.statEv_of ht₀ fun t ht e Y => ?_
  rw [YMFlow.Lib.Ward.magField_fine]
  refine hst _ (le_trans ?_ ht) e Y
  have h1 : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast YMFlow.Lib.Misc.K_b_pos K)
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (K.b : ℝ) ^ 2)]
  exact div_le_self (abs_nonneg t) h1

end Data

end YMFlow.Lib.Ward

end
