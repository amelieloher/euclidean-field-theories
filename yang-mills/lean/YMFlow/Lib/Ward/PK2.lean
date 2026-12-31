module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.Ward11

/-!
# YMFlow.Lib.Ward.PK2

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Cpl`
- `YMFlow.M3.Proofs.Ward.CplS`
- `YMFlow.M3.Proofs.Ward.Emb`
- `YMFlow.M3.Proofs.Ward.Exc`
- `YMFlow.M3.Proofs.Ward.FRa`
- `YMFlow.M3.Proofs.Ward.Flt`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The coupling at the coarse link `f` in the coordinates of the joint space. -/
def cpT (f : Link ℤ) (t : ℝ) (A : JLink → Lie N) : ℝ :=
  rho (transField X t (jCoarse A) f * (coarseQ K (transField (fineX K.b X) t (jFine A)) f)⁻¹)

/-- The range of `t`. -/
structure CpTau (τ : ℝ) : Prop where
  pos : 0 < τ
  fl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2
  im : ∀ t, |t| < τ → ∀ f, coarseQ K (magField (fineX K.b X) t) f = magField X t f

theorem transField_zero (Y : Lie N) (t : ℝ) : transField Y t 0 = magField Y t := by
  funext e; exact YMFlow.Lib.Misc.transField_zero_at Y t rfl

theorem cpT_zero {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) : cpT K X f t 0 = 0 := by
  unfold cpT
  have h1 : jFine (0 : JLink → Lie N) = 0 := rfl
  have h2 : jCoarse (0 : JLink → Lie N) = 0 := rfl
  rw [h1, h2, transField_zero, transField_zero, hτ.im t ht f, mul_inv_cancel, YMFlow.Lib.Misc.rho_one (YMFlow.Lib.Misc.K_N_pos K)]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology Matrix.Norms.Frobenius
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem rho_mul_inv (V W : SU N) : rho (V * W⁻¹) = 1 - (∑ a, ∑ b, (V.1 a b * star (W.1 a b)).re) / N := by
  have h : (V * W⁻¹ : SU N).1 = V.1 * star W.1 := rfl
  unfold rho
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]

theorem contDiff_extK {Ix : Type} [DecidableEq Ix] (F : Finset Ix) (i : Ix) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × (F → Lie N) => YMFlow.Lib.Taylor.extK F q.2 i := by
  unfold YMFlow.Lib.Taylor.extK
  split_ifs with h
  · exact (contDiff_apply ℝ (Lie N) (⟨i, h⟩ : F)).comp contDiff_snd
  · exact contDiff_const

theorem contDiff_trAq {Ix : Type} [DecidableEq Ix] (F : Finset Ix) (i : Ix) (Y : Lie N) (x y : Dir → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × (F → Lie N) => matAct (Upsilon Y q.1 x y) (YMFlow.Lib.Taylor.extK F q.2 i) := by
  have h2 : ContDiff ℝ n fun q : ℝ × (F → Lie N) => (q.1, YMFlow.Lib.Taylor.extK F q.2 i) := contDiff_fst.prodMk (contDiff_extK F i)
  have h1 : ContDiff ℝ n fun q : ℝ × Lie N => matAct (Upsilon Y q.1 x y) q.2 := contDiff_matAct_Upsilon Y x y
  generalize hg : (fun q : ℝ × Lie N => matAct (Upsilon Y q.1 x y) q.2) = g at h1
  have e : (fun q : ℝ × (F → Lie N) => matAct (Upsilon Y q.1 x y) (YMFlow.Lib.Taylor.extK F q.2 i)) = g ∘ fun q => (q.1, YMFlow.Lib.Taylor.extK F q.2 i) := by
    rw [← hg]; rfl
  rw [e]
  exact h1.comp h2

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The derivative vanishes if the function does not depend on one of the coordinates. -/
theorem dD_indep {Ix : Type} [DecidableEq Ix] {F : (Ix → Lie N) → ℝ} (l : List (Ix × Lie N)) {a : Ix × Lie N} (ha : a ∈ l)
    (hF : ∀ (A : Ix → Lie N) (r : ℝ), F (A + r • YMFlow.Lib.Taylor.atI a.1 a.2) = F A) (hs : YMFlow.Lib.Taylor.SmL l.length F 0 l) : YMFlow.Lib.Taylor.dD F 0 l = 0 := by
  obtain ⟨j, hj⟩ := List.get_of_mem ha
  let L : (Fin l.length → ℝ) →L[ℝ] (Fin l.length → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj i
  have hL : ∀ y i, L y i = if i = j then 0 else y i := fun y i => by
    show (if i = j then (0 : (Fin l.length → ℝ) →L[ℝ] ℝ) else ContinuousLinearMap.proj i) y = _
    split_ifs <;> rfl
  have e : YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l) = fun y => YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l) (0 + L y) := by
    funext y
    unfold YMFlow.Lib.Taylor.sliceX
    have : (0 : Ix → Lie N) + ∑ i, y i • YMFlow.Lib.Taylor.fieldsL l i = (0 + ∑ i, (0 + L y) i • YMFlow.Lib.Taylor.fieldsL l i) + y j • YMFlow.Lib.Taylor.atI a.1 a.2 := by
      rw [add_assoc]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun i => (0 + L y) i • _) (Finset.mem_univ j)]
      have h1 : (0 + L y) j = 0 := by rw [zero_add, hL, if_pos rfl]
      have h2 : YMFlow.Lib.Taylor.fieldsL l j = YMFlow.Lib.Taylor.atI a.1 a.2 := by unfold YMFlow.Lib.Taylor.fieldsL; rw [hj]
      rw [h1, zero_smul, zero_add, add_comm, h2]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [zero_add, hL, if_neg (Finset.ne_of_mem_erase hi)]
    rw [this, hF]
  unfold YMFlow.Lib.Taylor.dD
  have hs' : ContDiffAt ℝ l.length (YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l)) (0 + L 0) := by rw [map_zero, add_zero]; exact hs
  rw [e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine L hs', ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ j ?_
  funext i
  rw [hL]
  split_ifs with q
  · rfl
  · exact Pi.single_eq_of_ne q _

/-- The fine label as a joint label. -/
abbrev inL (i : FLab N) : JLab N := (.inl i.1, i.2)

/-- The label of the link, fine or coarse. -/
def toF (i : JLab N) : FLab N := (Sum.elim id id i.1, i.2)

/-- The fine labels. -/
def AllL (l : List (JLab N)) : Prop := ∀ i ∈ l, i.1.isLeft = true

instance  instDecidableAllL (l : List (JLab N)) : Decidable (AllL l) := inferInstanceAs (Decidable (∀ i ∈ l, _))

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.AllL

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem eq {l : List (JLab N)} (h : AllL l) : l = (l.map toF).map inL := by
  rw [List.map_map]
  refine (List.map_id l).symm.trans (List.map_congr_left fun i hi => ?_)
  obtain ⟨i, a⟩ := i
  cases i with
  | inl e => rfl
  | inr e => have := h _ hi; simp at this

end YMFlow.Lib.Ward.AllL

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The derivatives of a function of the fine field. -/
def emb (Φ : List (FLab N) → ℝ → ℝ) (l : List (JLab N)) (t : ℝ) : ℝ := if AllL l then Φ (l.map toF) t else 0

theorem emb_not {Φ : List (FLab N) → ℝ → ℝ} {l : List (JLab N)} (h : ¬AllL l) (t : ℝ) : emb Φ l t = 0 := if_neg h

/-- A function of the fine field along fine labels. -/
theorem dD_fine (F : Field ℤ (Lie N) → ℝ) (l : List (Link ℤ × Lie N)) :
    YMFlow.Lib.Taylor.dD (fun A : JLink → Lie N => F (jFine A)) 0 (l.map fun a => ((.inl a.1 : JLink), a.2)) = YMFlow.Lib.Taylor.dD F 0 l := by
  have e : l = List.ofFn fun i => (l.get i) := (List.ofFn_get l).symm
  rw [e, List.map_ofFn]
  have h1 := YMFlow.Lib.Taylor.dD_ofFn (fun A : JLink → Lie N => F (jFine A)) 0 (fun i : Fin l.length => (.inl (l.get i).1 : JLink))
    fun i => (l.get i).2
  have h2 := YMFlow.Lib.Taylor.dD_ofFn F 0 (fun i : Fin l.length => (l.get i).1) fun i => (l.get i).2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have : YMFlow.Lib.Taylor.sliceX (fun A : JLink → Lie N => F (jFine A)) 0 (fun i : Fin l.length => YMFlow.Lib.Taylor.atI (.inl (l.get i).1 : JLink) (l.get i).2) =
      YMFlow.Lib.Taylor.sliceX F 0 fun i => YMFlow.Lib.Taylor.atI (l.get i).1 (l.get i).2 := by
    funext y
    unfold YMFlow.Lib.Taylor.sliceX
    show F _ = F _
    congr 1
    funext k
    simp only [jFine, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, YMFlow.Lib.Taylor.atI, Pi.single_apply, Sum.inl.injEq]
  rw [this]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The bounds of `L` near `0`. -/
theorem Lg_near (n : ℕ) : ∃ ρ > 0, ∀ q : Lie N × Lie N, ‖q‖ < ρ → ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N)) q ∧
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.Lg (N := N)) q‖ ≤ YMFlow.Lib.Taylor.MLg N n + 1) ∧ expSU (YMFlow.Lib.Taylor.Lg q) = expSU q.1 * expSU q.2 := by
  have h0 : ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N)) 0 := YMFlow.Lib.Taylor.contDiffAt_Lg.of_le (by exact_mod_cast le_top)
  have h1 := h0.eventually (by simp)
  have h2 : ∀ i ∈ Finset.range (n + 1), ∀ᶠ q in 𝓝 (0 : Lie N × Lie N), ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.Lg (N := N)) q‖ < YMFlow.Lib.Taylor.MLg N n + 1 :=
    fun i hi => by
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hc := (h0.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast hi')).norm
      exact hc.eventually (gt_mem_nhds (lt_of_le_of_lt (YMFlow.Lib.Taylor.norm_iteratedFDeriv_Lg_le hi') (by linarith)))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
    (h1.and (((Finset.range (n + 1)).eventually_all.2 h2).and YMFlow.Lib.Taylor.eventually_expSU_Lg))
  refine ⟨ρ, hρ, fun q hq => ?_⟩
  obtain ⟨a, b, d⟩ := h (y := q) (by rwa [dist_zero_right])
  exact ⟨a, fun i hi => (b i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))).le, d⟩

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {m : ℕ} (F : Fin m → Field ℤ (Lie N))

/-- The transported coordinate at `e` along the slice. -/
def Bsl (e : Link ℤ) : (Fin m → ℝ) →L[ℝ] Lie N := YMFlow.Lib.Misc.sliceL fun i => YMFlow.Lib.Taylor.trA X t (F i) e

theorem Bsl_apply (e : Link ℤ) (y : Fin m → ℝ) : Bsl X t F e y = YMFlow.Lib.Taylor.trA X t (∑ i, y i • F i) e := by
  unfold Bsl YMFlow.Lib.Taylor.trA
  rw [YMFlow.Lib.Misc.sliceL_apply, Finset.sum_apply, ← YMFlow.Lib.SUChart.matActL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, map_smul]; rfl

/-- The term along the slice. -/
def gsl (p : Pt ℤ × Finset (Link ℤ)) (y : Fin m → ℝ) : ℝ := YMFlow.Lib.Taylor.tTerm W X t p (∑ i, y i • F i)

/-- The inner map at the base point `y₀`. -/
def Lsl (Y : Finset (Link ℤ)) (y₀ y : Fin m → ℝ) : Y → Lie N := fun e => YMFlow.Lib.Taylor.Lg (Bsl X t F e.1 y, -Bsl X t F e.1 y₀)

theorem Lg_self (Y : Lie N) : YMFlow.Lib.Taylor.Lg (Y, -Y) = 0 := by
  have h : expSU Y * expSU (-Y) = 1 := by rw [YMFlow.Lib.SUChart.expSU_neg, mul_inv_cancel]
  have h' : NormedSpace.exp Y.mat * NormedSpace.exp (-Y).mat = 1 := congrArg Subtype.val h
  simp only [YMFlow.Lib.Taylor.Lg, h', YMFlow.Lib.SUChart.lg_one]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {m : ℕ} (F : Fin m → Field ℤ (Lie N))
variable {X t F} {r ρ : ℝ} (hr : 0 ≤ r) (hB : ∀ e, ‖Bsl X t F e‖ ≤ r)
include hr hB

theorem Bsl_small {y : Fin m → ℝ} (hy : ‖y‖ < ρ / (r + 1)) (e : Link ℤ) : ‖Bsl X t F e y‖ < ρ := by
  have h1 := (Bsl X t F e).le_of_opNorm_le (hB e) y
  rw [lt_div_iff₀ (by linarith)] at hy
  nlinarith [norm_nonneg y]

theorem gsl_eventually {n : ℕ} (hρ : ∀ q : Lie N × Lie N, ‖q‖ < ρ → ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N)) q ∧
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.Lg (N := N)) q‖ ≤ YMFlow.Lib.Taylor.MLg N n + 1) ∧ expSU (YMFlow.Lib.Taylor.Lg q) = expSU q.1 * expSU q.2)
    (p : Pt ℤ × Finset (Link ℤ)) {y₀ : Fin m → ℝ} (hy₀ : ‖y₀‖ < ρ / (r + 1)) :
    gsl W X t F p =ᶠ[𝓝 y₀] chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (transField X t (∑ i, y₀ i • F i)) ∘
      Lsl X t F (shiftLinks p.1 p.2) y₀ := by
  have hev : ∀ᶠ y in 𝓝 y₀, ‖y‖ < ρ / (r + 1) := continuous_norm.continuousAt.eventually (gt_mem_nhds hy₀)
  filter_upwards [hev] with y hy
  unfold gsl YMFlow.Lib.Taylor.tTerm
  simp only [Function.comp_apply, chart, YMFlow.Lib.Series.fT]
  refine YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1 _ _ fun e he => ?_
  have he' : e ∈ shiftLinks p.1 p.2 := Finset.mem_coe.1 he
  simp only [expMul, extendZero, he', dite_true, Lsl]
  have hq : ‖((Bsl X t F e y, -Bsl X t F e y₀) : Lie N × Lie N)‖ < ρ := by
    rw [Prod.norm_def, norm_neg]
    exact max_lt (Bsl_small hr hB hy e) (Bsl_small hr hB hy₀ e)
  rw [(hρ _ hq).2.2]
  simp only
  rw [YMFlow.Lib.Taylor.transField_eq, YMFlow.Lib.Taylor.transField_eq]
  simp only [expMul]
  rw [← Bsl_apply, ← Bsl_apply, YMFlow.Lib.SUChart.expSU_neg, ← mul_assoc, inv_mul_cancel_right]

theorem Lsl_bound {n : ℕ} (hρ : ∀ q : Lie N × Lie N, ‖q‖ < ρ → ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N)) q ∧
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.Lg (N := N)) q‖ ≤ YMFlow.Lib.Taylor.MLg N n + 1) ∧ expSU (YMFlow.Lib.Taylor.Lg q) = expSU q.1 * expSU q.2)
    (Y : Finset (Link ℤ)) {y₀ : Fin m → ℝ} (hy₀ : ‖y₀‖ < ρ / (r + 1)) : ContDiffAt ℝ n (Lsl X t F Y y₀) y₀ ∧
      ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (Lsl X t F Y y₀) y₀‖ ≤ ((YMFlow.Lib.Taylor.MLg N n + 1) * (r + 1)) ^ i := by
  have hM := YMFlow.Lib.Taylor.one_le_MLg N n
  have key : ∀ e : Link ℤ, ContDiffAt ℝ n (fun y => YMFlow.Lib.Taylor.Lg (Bsl X t F e y, -Bsl X t F e y₀)) y₀ ∧
      ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun y => YMFlow.Lib.Taylor.Lg (Bsl X t F e y, -Bsl X t F e y₀)) y₀‖ ≤
        ((YMFlow.Lib.Taylor.MLg N n + 1) * (r + 1)) ^ i := by
    intro e
    let L : (Fin m → ℝ) →L[ℝ] Lie N × Lie N := (ContinuousLinearMap.inl ℝ (Lie N) (Lie N)).comp (Bsl X t F e)
    have hf : (fun y => YMFlow.Lib.Taylor.Lg (Bsl X t F e y, -Bsl X t F e y₀)) = fun y => YMFlow.Lib.Taylor.Lg ((0, -Bsl X t F e y₀) + L y) := by
      funext y; congr 1; ext <;> simp [L]
    have hq : ‖((0, -Bsl X t F e y₀) : Lie N × Lie N) + L y₀‖ < ρ := by
      have : ((0, -Bsl X t F e y₀) : Lie N × Lie N) + L y₀ = (Bsl X t F e y₀, -Bsl X t F e y₀) := by ext <;> simp [L]
      rw [this, Prod.norm_def, norm_neg]
      exact max_lt (Bsl_small hr hB hy₀ e) (Bsl_small hr hB hy₀ e)
    have hL : ‖L‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr fun y => by
      have : ‖L y‖ = ‖Bsl X t F e y‖ := by simp [L, Prod.norm_def]
      rw [this]; exact (Bsl X t F e).le_of_opNorm_le (hB e) y
    obtain ⟨h1, h2, -⟩ := hρ _ hq
    rw [hf]
    have ha : ContDiffAt ℝ n (fun y => ((0, -Bsl X t F e y₀) : Lie N × Lie N) + L y) y₀ :=
      contDiffAt_const.add L.contDiff.contDiffAt
    have hcp : ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N) ∘ fun y => ((0, -Bsl X t F e y₀) : Lie N × Lie N) + L y) y₀ :=
      ContDiffAt.comp y₀ (g := YMFlow.Lib.Taylor.Lg (N := N)) h1 ha
    refine ⟨hcp, fun i hi1 hi => ?_⟩
    refine (YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_affine_le L (h1.of_le (by exact_mod_cast hi))).trans ?_
    rw [mul_pow]
    refine mul_le_mul ((h2 i hi).trans ?_) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i) (by positivity) (by positivity)
    calc YMFlow.Lib.Taylor.MLg N n + 1 = (YMFlow.Lib.Taylor.MLg N n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (YMFlow.Lib.Taylor.MLg N n + 1) ^ i := pow_le_pow_right₀ (by linarith) hi1
  have hc : ContDiffAt ℝ n (Lsl X t F Y y₀) y₀ := contDiffAt_pi.2 fun e => (key e.1).1
  exact ⟨hc, fun i h1 hi => YMFlow.Lib.Taylor.norm_iteratedFDeriv_pi_le_Ward hc hi (by positivity) fun e => (key e.1).2 i h1 hi⟩

theorem gsl_bound {n : ℕ} (hρ : ∀ q : Lie N × Lie N, ‖q‖ < ρ → ContDiffAt ℝ n (YMFlow.Lib.Taylor.Lg (N := N)) q ∧
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.Lg (N := N)) q‖ ≤ YMFlow.Lib.Taylor.MLg N n + 1) ∧ expSU (YMFlow.Lib.Taylor.Lg q) = expSU q.1 * expSU q.2)
    (p : Pt ℤ × Finset (Link ℤ)) {y₀ : Fin m → ℝ} (hy₀ : ‖y₀‖ < ρ / (r + 1)) : ContDiffAt ℝ n (gsl W X t F p) y₀ ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (gsl W X t F p) y₀‖ ≤
        (k.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * ((YMFlow.Lib.Taylor.MLg N n + 1) * (r + 1)) ^ k := by
  have he := gsl_eventually W hr hB hρ p hy₀
  obtain ⟨h1, h2⟩ := Lsl_bound hr hB hρ (shiftLinks p.1 p.2) hy₀
  have h0 : Lsl X t F (shiftLinks p.1 p.2) y₀ y₀ = 0 := by funext e; exact Lg_self _
  have hg : ContDiffAt ℝ n (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) (transField X t (∑ i, y₀ i • F i)))
      (Lsl X t F (shiftLinks p.1 p.2) y₀ y₀) := by rw [h0]; exact YMFlow.Lib.Taylor.contDiffAt_chart_fT W p _
  refine ⟨(hg.comp y₀ h1).congr_of_eventuallyEq he, fun k hk => ?_⟩
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he k).self_of_nhds]
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Ward (hg.of_le hk') (h1.of_le hk') (fun i hi => ?_) fun i hi1 hi => h2 i hi1 (hi.trans hk)
  rw [h0]
  exact YMFlow.Lib.SUChart.norm_chart_fT_le W p _ (hi.trans hk)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {m : ℕ} (F : Fin m → Field ℤ (Lie N))
variable {X t F} {r ρ : ℝ} (hr : 0 ≤ r) (hB : ∀ e, ‖Bsl X t F e‖ ≤ r)
include hr hB
omit hr hB

/-- The majorant. -/
def uB (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (n : ℕ) (D : ℝ) (k : ℕ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  ∑ e ∈ S, if e ∈ shiftLinks p.1 p.2 then 2 * (k.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * D ^ k else 0

theorem summable_uB (S : Finset (Link ℤ)) (n : ℕ) (D : ℝ) (k : ℕ) : Summable (uB W S n D k) := by
  unfold uB
  refine summable_sum fun e _ => ?_
  refine ((YMFlow.Lib.Series.summable_mem_cNorm W e n).mul_left (2 * (k.factorial : ℝ) * D ^ k)).congr fun p => ?_
  split_ifs <;> ring

theorem uB_nonneg (S : Finset (Link ℤ)) (n : ℕ) {D : ℝ} (hD : 0 ≤ D) (k : ℕ) (p : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ uB W S n D k p := Finset.sum_nonneg fun e _ => by
  split_ifs
  · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 n); positivity
  · exact le_rfl

theorem le_uB {S : Finset (Link ℤ)} (n : ℕ) {D : ℝ} (hD : 0 ≤ D) (k : ℕ) (p : Pt ℤ × Finset (Link ℤ)) {e : Link ℤ}
    (he : e ∈ S) (hp : e ∈ shiftLinks p.1 p.2) :
    2 * (k.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * D ^ k ≤ uB W S n D k p := by
  unfold uB
  have h0 : ∀ f ∈ S, 0 ≤ (if f ∈ shiftLinks p.1 p.2 then
      2 * (k.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * D ^ k else 0) := by
    intro f _
    split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 n); positivity
    · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum h0 he)
  rw [if_pos hp]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {m : ℕ} (F : Fin m → Field ℤ (Lie N))
variable {X t F} {r ρ : ℝ} (hr : 0 ≤ r) (hB : ∀ e, ‖Bsl X t F e‖ ≤ r)
include hr hB
omit hr hB
variable (X t F)

/-- The difference of the terms. -/
def fsl (p : Pt ℤ × Finset (Link ℤ)) (y : Fin m → ℝ) : ℝ := gsl W X t F p y - YMFlow.Lib.Series.fT W p (magField X t)

theorem fsl_off {S : Finset (Link ℤ)} (hF : ∀ i, ∀ e ∉ S, F i e = 0) (p : Pt ℤ × Finset (Link ℤ))
    (hp : ∀ e ∈ S, e ∉ shiftLinks p.1 p.2) : fsl W X t F p = fun _ => 0 := by
  funext y
  unfold fsl gsl YMFlow.Lib.Taylor.tTerm YMFlow.Lib.Series.fT
  rw [sub_eq_zero]
  refine YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1 _ _ fun e he => ?_
  have hs : e ∉ S := fun q => hp e q (Finset.mem_coe.1 he)
  refine YMFlow.Lib.Misc.transField_zero_at X t ?_
  simp [Finset.sum_apply, hF _ e hs]

theorem fsl_bound {S : Finset (Link ℤ)} (hF : ∀ i, ∀ e ∉ S, F i e = 0) (n : ℕ) : ∃ δ > 0, ∃ D, 0 ≤ D ∧
    ∀ p, ∀ y ∈ Metric.ball (0 : Fin m → ℝ) δ, ContDiffAt ℝ n (fsl W X t F p) y ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fsl W X t F p) y‖ ≤ uB W S n D k p := by
  obtain ⟨ρ, hρ0, hρ⟩ := Lg_near (N := N) n
  let r := ∑ e ∈ S, ‖Bsl X t F e‖
  have hr : 0 ≤ r := Finset.sum_nonneg fun e _ => norm_nonneg (Bsl X t F e)
  have hB : ∀ e, ‖Bsl X t F e‖ ≤ r := fun e => by
    by_cases he : e ∈ S
    · exact Finset.single_le_sum (f := fun e => ‖Bsl X t F e‖) (fun e _ => norm_nonneg (Bsl X t F e)) he
    · have : Bsl X t F e = 0 := by
        ext1 y; rw [Bsl_apply]; unfold YMFlow.Lib.Taylor.trA
        simp [Finset.sum_apply, hF _ e he, YMFlow.Lib.Misc.matAct_zero]
      rw [this]; exact le_of_eq_of_le ContinuousLinearMap.opNorm_zero hr
  have hD : 0 ≤ (YMFlow.Lib.Taylor.MLg N n + 1) * (r + 1) := by have := YMFlow.Lib.Taylor.one_le_MLg N n; positivity
  refine ⟨ρ / (r + 1), by positivity, _, hD, fun p y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  by_cases hp : ∀ e ∈ S, e ∉ shiftLinks p.1 p.2
  · rw [fsl_off W X t F hF p hp]
    refine ⟨contDiffAt_const, fun k _ => ?_⟩
    have : iteratedFDeriv ℝ k (fun _ : Fin m → ℝ => (0 : ℝ)) y = 0 := by
      rw [show (fun _ : Fin m → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]; rfl
    rw [this, norm_zero]; exact uB_nonneg W S n hD k p
  · push Not at hp
    obtain ⟨e, he, hep⟩ := hp
    obtain ⟨h1, h2⟩ := gsl_bound W hr hB hρ p hy
    refine ⟨h1.sub contDiffAt_const, fun k hk => le_trans ?_ (le_uB W n hD k p he hep)⟩
    have hc := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 n)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero]
      have a1 := YMFlow.Lib.SUChart.abs_fT_le W p (transField X t (∑ i, y i • F i)) n
      have a2 := YMFlow.Lib.SUChart.abs_fT_le W p (magField X t) n
      have : ‖fsl W X t F p y‖ ≤ |YMFlow.Lib.Series.fT W p (transField X t (∑ i, y i • F i))| + |YMFlow.Lib.Series.fT W p (magField X t)| := abs_sub _ _
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
      linarith
    · have e1 : iteratedFDeriv ℝ k (fsl W X t F p) y = iteratedFDeriv ℝ k (gsl W X t F p) y := by
        have : fsl W X t F p = gsl W X t F p - fun _ => YMFlow.Lib.Series.fT W p (magField X t) := rfl
        rw [this, iteratedFDeriv_sub_apply (h1.of_le (by exact_mod_cast hk)) contDiffAt_const,
          iteratedFDeriv_const_of_ne hk0.ne' _]
        simp
      rw [e1]
      refine (h2 k hk).trans ?_
      have : 0 ≤ (k.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * ((YMFlow.Lib.Taylor.MLg N n + 1) * (r + 1)) ^ k := by positivity
      linarith

/-- The difference is smooth along every slice of fields of finite support. -/
theorem diff_smooth (F : Fin m → Field ℤ (Lie N)) {S : Finset (Link ℤ)} (hF : ∀ i, ∀ e ∉ S, F i e = 0) (n : ℕ) :
    ContDiffAt ℝ n (fun y : Fin m → ℝ => W.diff (magField X t) (transField X t (∑ i, y i • F i))) 0 := by
  obtain ⟨δ, hδ, D, hD, hb⟩ := fsl_bound W X t F hF n
  have hball := Metric.mem_ball_self (x := (0 : Fin m → ℝ)) hδ
  have hsm := YMFlow.Lib.Series.contDiffOn_tsum_local Metric.isOpen_ball (convex_ball _ _).isPreconnected hball
    (fun p y hy => (hb p y hy).1) (u := fun k => uB W S n D k) (fun k _ => summable_uB W S _ D k)
    fun k hk p y hy => (hb p y hy).2 k hk
  exact hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hball)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) {m : ℕ} (F : Fin m → Field ℤ (Lie N))
variable {X t F} {r ρ : ℝ} (hr : 0 ≤ r) (hB : ∀ e, ‖Bsl X t F e‖ ≤ r)
include hr hB
omit hr hB
variable (X t F)
variable {F}

/-- **The exchange**: the derivatives of `W(V) - W(U^{(t)})` at `V = U^{(t)}` are the sums of the derivatives of the terms. -/
theorem exchange (l : List (Link ℤ × Lie N)) (n : ℕ) :
    YMFlow.Lib.Taylor.SmL n (fun A => W.diff (magField X t) (transField X t A)) 0 l ∧
    (l ≠ [] → YMFlow.Lib.Taylor.dD (fun A => W.diff (magField X t) (transField X t A)) 0 l = ∑' p, YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 l) := by
  classical
  let S : Finset (Link ℤ) := Finset.univ.image fun i : Fin l.length => (l.get i).1
  have hF : ∀ i, ∀ e ∉ S, YMFlow.Lib.Taylor.fieldsL l i e = 0 := fun i e he =>
    Pi.single_eq_of_ne (fun q => he (Finset.mem_image.2 ⟨i, Finset.mem_univ _, q.symm⟩)) _
  obtain ⟨δ, hδ, D, hD, hb⟩ := fsl_bound W X t (YMFlow.Lib.Taylor.fieldsL l) hF (max n l.length)
  have hball := Metric.mem_ball_self (x := (0 : Fin l.length → ℝ)) hδ
  have hpre : IsPreconnected (Metric.ball (0 : Fin l.length → ℝ) δ) := (convex_ball _ _).isPreconnected
  have e0 : YMFlow.Lib.Taylor.sliceX (fun A => W.diff (magField X t) (transField X t A)) 0 (YMFlow.Lib.Taylor.fieldsL l) =
      fun y => ∑' p, fsl W X t (YMFlow.Lib.Taylor.fieldsL l) p y := by
    funext y
    show W.diff _ (transField X t (0 + _)) = _
    rw [zero_add]; rfl
  have hsm := YMFlow.Lib.Series.contDiffOn_tsum_local Metric.isOpen_ball hpre hball (fun p y hy => (hb p y hy).1)
    (u := fun k => uB W S (max n l.length) D k) (fun k _ => summable_uB W S _ D k) fun k hk p y hy => (hb p y hy).2 k hk
  have hit := YMFlow.Lib.Series.iteratedFDeriv_tsum_local Metric.isOpen_ball hpre hball (fun p y hy => (hb p y hy).1)
    (u := fun k => uB W S (max n l.length) D k) (fun k _ => summable_uB W S _ D k) (fun k hk p y hy => (hb p y hy).2 k hk)
    l.length (le_max_right _ _) 0 hball
  refine ⟨?_, fun hl => ?_⟩
  · unfold YMFlow.Lib.Taylor.SmL
    rw [e0]
    exact (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hball)).of_le (by exact_mod_cast le_max_left _ _)
  · have hl0 : l.length ≠ 0 := by simpa using hl
    have hs : Summable fun p => iteratedFDeriv ℝ l.length (fsl W X t (YMFlow.Lib.Taylor.fieldsL l) p) 0 :=
      .of_norm_bounded (summable_uB W S _ D l.length) fun p => (hb p 0 hball).2 _ (le_max_right _ _)
    rw [YMFlow.Lib.Taylor.dD_eq, e0, hit, ContinuousMultilinearMap.tsum_eval hs]
    refine tsum_congr fun p => ?_
    have e1 : YMFlow.Lib.Taylor.sliceX (YMFlow.Lib.Taylor.tTerm W X t p) 0 (YMFlow.Lib.Taylor.fieldsL l) = gsl W X t (YMFlow.Lib.Taylor.fieldsL l) p := by
      funext y; show YMFlow.Lib.Taylor.tTerm W X t p (0 + _) = _; rw [zero_add]; rfl
    have hc : ContDiffAt ℝ l.length (gsl W X t (YMFlow.Lib.Taylor.fieldsL l) p) 0 := by
      have := (hb p 0 hball).1.add (contDiffAt_const (c := YMFlow.Lib.Series.fT W p (magField X t)))
      refine (this.of_le (by exact_mod_cast le_max_right _ _)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [fsl]
    rw [YMFlow.Lib.Taylor.dD_eq, e1]
    have : fsl W X t (YMFlow.Lib.Taylor.fieldsL l) p = gsl W X t (YMFlow.Lib.Taylor.fieldsL l) p - fun _ => YMFlow.Lib.Series.fT W p (magField X t) := rfl
    rw [this, iteratedFDeriv_sub_apply hc contDiffAt_const, iteratedFDeriv_const_of_ne hl0 _]
    simp

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix P : Type} [DecidableEq Ix]

/-- The restriction to a finite set. -/
def rsK (K : Finset Ix) (A : Ix → Lie N) : K → Lie N := fun k => A k.1

/-- The data of an action of finite range. -/
structure FRA (X : Lie N) (dF : SiteData Ix) (supp : Pt ℤ → Finset Ix) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (K : P → Finset Ix) (T : P → ℝ → (Ix → Lie N) → ℝ) (τ : ℝ) (sh : Pt ℤ → P → P) : Prop where
  pos : 0 < τ
  dep : ∀ p t A A', (∀ i ∈ K p, A i = A' i) → T p t A = T p t A'
  fin : ∀ i, {p | i ∈ K p}.Finite
  sm : ∀ p t, |t| < τ → ∀ n : ℕ, ContDiffAt ℝ n (fun q : ℝ × (K p → Lie N) => T p q.1 (YMFlow.Lib.Taylor.extK (K p) q.2)) (t, 0)
  inv : ∀ p t, |t| < τ → ∀ φ : GLab N, ∃ S : Set (Ix → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S, ∃ c : ℝ → (supp φ.1 → Lie N),
    c 0 = 0 ∧ HasDerivAt c (fun k => v k.1 φ t (A k.1)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), T p t (A + YMFlow.Lib.Taylor.extK (supp φ.1) (c s)) = T p t A
  neg : ∀ u p, sh (-u) (sh u p) = p
  cv : ∀ u p t, |t| < τ → ∃ S : Set (Ix → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S,
    T (sh u p) t A = T p t fun i => YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos i)) (A (dF.shift u i))
  st : ∀ p t k, |t| < τ → YMFlow.Lib.Taylor.dD (T p t) 0 [dL k] = 0

/-- The derivatives of the action. -/
def PhF (T : P → ℝ → (Ix → Lie N) → ℝ) (τ : ℝ) (l : List (Ix × LieIdx N)) (t : ℝ) : ℝ :=
  if |t| < τ then ∑' p, YMFlow.Lib.Taylor.dD (T p t) 0 (l.map dL) else 0

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.FRA

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix P : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {K : P → Finset Ix} {T : P → ℝ → (Ix → Lie N) → ℝ} {τ : ℝ} {sh : Pt ℤ → P → P}
variable (h : FRA X dF supp v K T τ sh)
include h

theorem eq_rs (p : P) (t : ℝ) (A : Ix → Lie N) : T p t A = T p t (YMFlow.Lib.Taylor.extK (K p) (rsK (K p) A)) :=
  h.dep p t _ _ fun i hi => by simp [YMFlow.Lib.Taylor.extK, rsK, hi]

/-- The smoothness at fixed `t`. -/
theorem sm1 (p : P) {t : ℝ} (ht : |t| < τ) (n : ℕ) : ContDiffAt ℝ n (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) 0 := by
  have h1 : ContDiffAt ℝ n (fun a : K p → Lie N => (t, a)) 0 := contDiffAt_const.prodMk contDiffAt_id
  exact (h.sm p t ht n).comp (0 : K p → Lie N) h1

theorem slice_eq (p : P) (t : ℝ) {m : ℕ} (F : Fin m → (Ix → Lie N)) : YMFlow.Lib.Taylor.sliceX (T p t) 0 F =
    fun y => T p t (YMFlow.Lib.Taylor.extK (K p) (0 + YMFlow.Lib.Misc.sliceL (fun i => rsK (K p) (F i)) y)) := by
  funext y
  unfold YMFlow.Lib.Taylor.sliceX
  rw [h.eq_rs]
  congr 2
  funext k
  simp [rsK, YMFlow.Lib.Misc.sliceL_apply]

theorem smL (p : P) {t : ℝ} (ht : |t| < τ) (n : ℕ) (l : List (Ix × Lie N)) : YMFlow.Lib.Taylor.SmL n (T p t) 0 l := by
  unfold YMFlow.Lib.Taylor.SmL
  rw [h.slice_eq]
  have h0 : ContDiffAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a))
      (0 + YMFlow.Lib.Misc.sliceL (fun i => rsK (K p) (YMFlow.Lib.Taylor.fieldsL l i)) 0) := by rw [map_zero, add_zero]; exact h.sm1 p ht n
  exact YMFlow.Lib.Taylor.contDiffAt_comp_affine (j := (n : ℕ∞)) (YMFlow.Lib.Misc.sliceL fun i => rsK (K p) (YMFlow.Lib.Taylor.fieldsL l i)) h0

theorem slice_deriv (p : P) {t : ℝ} (ht : |t| < τ) {m : ℕ} (F : Fin m → (Ix → Lie N)) :
    iteratedFDeriv ℝ m (YMFlow.Lib.Taylor.sliceX (T p t) 0 F) 0 (YMFlow.Lib.Misc.ev m) =
      iteratedFDeriv ℝ m (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) 0 fun i => rsK (K p) (F i) := by
  rw [h.slice_eq]
  have h0 : ContDiffAt ℝ m (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a))
      (0 + YMFlow.Lib.Misc.sliceL (fun i => rsK (K p) (F i)) 0) := by rw [map_zero, add_zero]; exact h.sm1 p ht _
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (p := (0 : K p → Lie N)) (YMFlow.Lib.Misc.sliceL fun i => rsK (K p) (F i)) h0]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero]
  congr 1
  funext i
  exact YMFlow.Lib.Misc.sliceL_single _ i

theorem dD_eq' (p : P) {t : ℝ} (ht : |t| < τ) (l : List (Ix × Lie N)) : YMFlow.Lib.Taylor.dD (T p t) 0 l =
    iteratedFDeriv ℝ l.length (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) 0 fun i => rsK (K p) (YMFlow.Lib.Taylor.fieldsL l i) :=
  h.slice_deriv p ht _

theorem dD_off (p : P) {t : ℝ} (ht : |t| < τ) (l : List (Ix × Lie N)) {a : Ix × Lie N} (ha : a ∈ l) (hp : a.1 ∉ K p) :
    YMFlow.Lib.Taylor.dD (T p t) 0 l = 0 := by
  rw [h.dD_eq' p ht]
  obtain ⟨i, hi⟩ := List.get_of_mem ha
  refine ContinuousMultilinearMap.map_coord_zero _ i ?_
  funext k
  have : k.1 ≠ (l.get i).1 := fun q => hp (by rw [← hi, ← q]; exact k.2)
  simp only [rsK, YMFlow.Lib.Taylor.fieldsL, YMFlow.Lib.Taylor.atI, Pi.single_eq_of_ne this, Pi.zero_apply]

theorem ev_lt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos] with t ht
  rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht

end YMFlow.Lib.Ward.FRA

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem absSU_mul_div (hN : 0 < N) (V V' W W' : SU N) :
    absSU (V * V' * (W * W')⁻¹) ≤ absSU (V * W⁻¹) + absSU (V' * W'⁻¹) := by
  have e : V * V' * (W * W')⁻¹ = (V * (V' * W'⁻¹) * V⁻¹) * (V * W⁻¹) := by group
  rw [e]
  refine (YMFlow.Lib.Resolvent.absSU_mul hN _ _).trans ?_
  rw [YMFlow.Lib.Resolvent.absSU_conj, add_comm]

theorem absSU_inv_div (V W : SU N) : absSU (V⁻¹ * (W⁻¹)⁻¹) = absSU (V * W⁻¹) := by
  have e : V⁻¹ * (W⁻¹)⁻¹ = V⁻¹ * (V * W⁻¹)⁻¹ * V⁻¹⁻¹ := by group
  rw [e, YMFlow.Lib.Resolvent.absSU_conj, YMFlow.Lib.Resolvent.absSU_inv]

/-- The holonomy of a perturbed field. -/
theorem absSU_hol_pert (hN : 0 < N) (U V : Field ℤ (SU N)) {a : ℝ} (h : ∀ e, absSU (U e * (V e)⁻¹) ≤ a) (p : Plaq ℤ) :
    absSU (hol U p) ≤ 4 * a + absSU (hol V p) := by
  have h1 : absSU (hol U p * (hol V p)⁻¹) ≤ 4 * a := by
    unfold hol
    have q1 := absSU_mul_div hN (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹)
      (U (p.1, p.2.1.2))⁻¹ (V (p.1, p.2.1.1) * V (p.1 + unit p.2.1.1, p.2.1.2) * (V (p.1 + unit p.2.1.2, p.2.1.1))⁻¹)
      (V (p.1, p.2.1.2))⁻¹
    have q2 := absSU_mul_div hN (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2)) (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
      (V (p.1, p.2.1.1) * V (p.1 + unit p.2.1.1, p.2.1.2)) (V (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
    have q3 := absSU_mul_div hN (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2)) (V (p.1, p.2.1.1))
      (V (p.1 + unit p.2.1.1, p.2.1.2))
    rw [absSU_inv_div] at q1 q2
    linarith [h (p.1, p.2.1.1), h (p.1 + unit p.2.1.1, p.2.1.2), h (p.1 + unit p.2.1.2, p.2.1.1), h (p.1, p.2.1.2)]
  have h2 := YMFlow.Lib.Resolvent.absSU_mul hN (hol U p * (hol V p)⁻¹) (hol V p)
  rw [inv_mul_cancel_right] at h2
  linarith

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε)

/-- The fine links on which the coarse field at `f` depends. -/
def ballF (f : Link ℤ) : Finset (Link ℤ) := shiftLinks (coarseZ K.b f.1) (ballLinks (K.R₀ * K.b))

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The joint links on which it depends. -/
def cpK (f : Link ℤ) : Finset JLink := (ballF K f).disjSum {f}

theorem cpK_fin (i : JLink) : {f | i ∈ cpK K f}.Finite := by
  cases i with
  | inr i =>
    refine (Set.finite_singleton i).subset fun f hf => ?_
    have := Finset.inr_mem_disjSum.1 hf
    exact (Finset.mem_singleton.1 this).symm
  | inl e =>
    let M : ℕ := K.R₀ * K.b + ∑ k, (e.1 k).natAbs
    refine (ballLinks M).finite_toSet.subset fun f hf => ?_
    have h := (YMFlow.Lib.Torus.mem_shiftLinks _ _ _).1 (Finset.inl_mem_disjSum.1 hf)
    unfold ballLinks at h ⊢
    rw [Finset.mem_product, Fintype.mem_piFinset] at h
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, Finset.mem_univ _⟩
    have h1 := Finset.mem_Icc.1 (h.1 k)
    simp only [Pi.sub_apply, coarseZ] at h1
    have h2 : (e.1 k).natAbs ≤ ∑ k, (e.1 k).natAbs :=
      Finset.single_le_sum (f := fun k => (e.1 k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h3 : |(K.b : ℤ) * f.1 k| ≤ M := by
      have hM : (M : ℤ) = (K.R₀ * K.b : ℕ) + ((∑ k, (e.1 k).natAbs : ℕ) : ℤ) := Nat.cast_add _ _
      rw [hM, abs_le]
      generalize (∑ k, (e.1 k).natAbs : ℕ) = S at h2
      constructor <;> omega
    have h4 : |f.1 k| ≤ |(K.b : ℤ) * f.1 k| := by
      rw [abs_mul]
      have : (1 : ℤ) ≤ |(K.b : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast YMFlow.Lib.Misc.K_b_pos K
      nlinarith [abs_nonneg (f.1 k)]
    rw [Finset.mem_Icc, ← abs_le]
    exact h4.trans h3

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology Matrix.Norms.Frobenius
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem contDiff_V (f : Link ℤ) (a b : Fin N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (cpK K f → Lie N) =>
    (transField X q.1 (jCoarse (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) f).1 a b := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (cpK K f → Lie N) =>
      NormedSpace.exp (YMFlow.Lib.SUChart.iota N (matAct (Upsilon X q.1 (ptR f.1) (midpt f)) (YMFlow.Lib.Taylor.extK (cpK K f) q.2 (.inr f)))) * Mt X f q.1 :=
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_trAq (cpK K f) (.inr f) X _ _))).mul
      (((contDiff_Mt X f).of_le le_top).comp contDiff_fst)
  exact (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.contDiff.comp h1

/-- The inner map of the chart of `q_i`. -/
def inQ (f : Link ℤ) (t : ℝ) (q : ℝ × (cpK K f → Lie N)) : ballLinks (K.R₀ * K.b) → Lie N := fun e =>
  YMFlow.Lib.Taylor.Lg (YMFlow.Lib.Taylor.trA (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e.1),
    ((q.1 - t) * YMFlow.Lib.Laplace.th1 (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e.1)) • fineX K.b X)

theorem inQ_arg_zero (f : Link ℤ) (t : ℝ) (e : Link ℤ) :
    (YMFlow.Lib.Taylor.trA (fineX K.b X) t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) 0)) e, ((t - t) * YMFlow.Lib.Laplace.th1 e) • fineX K.b X) = 0 := by
  have : jFine (YMFlow.Lib.Taylor.extK (cpK K f) (0 : cpK K f → Lie N)) e = 0 := by rw [YMFlow.Lib.Taylor.extK_zero]; rfl
  simp only [YMFlow.Lib.Taylor.trA, this, YMFlow.Lib.Misc.matAct_zero, sub_self, zero_mul, zero_smul, Prod.mk_zero_zero]

theorem inQ_zero (f : Link ℤ) (t : ℝ) : inQ K X f t (t, 0) = 0 := by
  funext e
  unfold inQ
  simp only
  rw [inQ_arg_zero, YMFlow.Lib.Taylor.Lg_zero_Ward]; rfl

theorem contDiff_inArg (f : Link ℤ) (t : ℝ) (e : Link ℤ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (cpK K f → Lie N) =>
    (YMFlow.Lib.Taylor.trA (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) e, ((q.1 - t) * YMFlow.Lib.Laplace.th1 e) • fineX K.b X) := by
  refine (contDiff_trAq (cpK K f) (.inl e) _ _ _).prodMk ?_
  exact ((contDiff_fst.sub contDiff_const).mul contDiff_const).smul contDiff_const

theorem contDiffAt_inQ (f : Link ℤ) (t : ℝ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (inQ K X f t) (t, 0) := by
  refine contDiffAt_pi.2 fun e => ?_
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Taylor.Lg (N := N)) ((fun q : ℝ × (cpK K f → Lie N) =>
      (YMFlow.Lib.Taylor.trA (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e.1),
        ((q.1 - t) * YMFlow.Lib.Laplace.th1 (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e.1)) • fineX K.b X)) (t, 0)) := by
    simp only
    rw [inQ_arg_zero]; exact YMFlow.Lib.Taylor.contDiffAt_Lg
  exact hg.comp (t, 0) (contDiff_inArg K X f t _).contDiffAt

theorem coarseQ_eq_chart (f : Link ℤ) (t : ℝ) : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × (cpK K f → Lie N)), ∀ a b,
    (coarseQ K (transField (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2))) f).1 a b =
      chartSU (K.q f.2) (ballLinks (K.R₀ * K.b)) (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) (inQ K X f t q) a b := by
  have hf : ∀ e ∈ ballLinks (K.R₀ * K.b), ∀ᶠ q in 𝓝 ((t, 0) : ℝ × (cpK K f → Lie N)),
      expSU (YMFlow.Lib.Taylor.Lg (YMFlow.Lib.Taylor.trA (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e),
        ((q.1 - t) * YMFlow.Lib.Laplace.th1 (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e)) • fineX K.b X)) =
      expSU (YMFlow.Lib.Taylor.trA (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e)) *
        expSU (((q.1 - t) * YMFlow.Lib.Laplace.th1 (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e)) • fineX K.b X) := fun e _ => by
    have := (contDiff_inArg K X f t (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e)).continuous.tendsto (t, 0)
    simp only [inQ_arg_zero] at this
    exact this.eventually YMFlow.Lib.Taylor.eventually_expSU_Lg
  filter_upwards [(ballLinks (K.R₀ * K.b)).eventually_all.2 hf] with q hq a b
  refine congrArg (fun V : SU N => V.1 a b) (a₂ := K.q f.2 (expMul (extendZero (ballLinks (K.R₀ * K.b)) (inQ K X f t q))
    (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)))) ?_
  unfold coarseQ
  apply K.q_local f.2
  intro e he
  have he' := YMFlow.Lib.Misc.mem_ballLinks_of_ldist e f.2 _ he
  simp only [expMul, extendZero, he', dite_true, inQ]
  rw [hq e he']
  show transField (fineX K.b X) q.1 _ (YMFlow.Lib.Misc.tl (coarseZ K.b f.1) e) = _
  rw [YMFlow.Lib.Taylor.transField_eq]
  simp only [expMul]
  rw [show magField (fineX K.b X) q.1 = magField (fineX K.b X) (t + (q.1 - t)) by rw [add_sub_cancel], YMFlow.Lib.Taylor.magField_add, mul_assoc]
  rfl

theorem contDiffAt_Q {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) (a b : Fin N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × (cpK K f → Lie N) =>
      (coarseQ K (transField (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2))) f).1 a b) (t, 0) := by
  have hd := K.δ₀_pos
  obtain ⟨δ₁, h1, hs⟩ := K.q_smooth
  have hc := hs f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) fun p _ => by
    rw [YMFlow.Lib.OneStep.hol_translate, YMFlow.Lib.Misc.magField_eq]
    have := YMFlow.Lib.Misc.hol_magA_le (YMFlow.Lib.Misc.K_N_pos K) (fineX K.b X) t 0 (K.δ₀ / 2) (by positivity) (hτ.fl t ht) (p.1 + coarseZ K.b f.1, p.2)
    linarith
  have hc' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (K.q f.2) (ballLinks (K.R₀ * K.b))
      (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) (inQ K X f t (t, 0)) := by rw [inQ_zero]; exact hc
  have h2 := hc'.comp (t, 0) (contDiffAt_inQ K X f t)
  have h3 := contDiffAt_pi.1 (contDiffAt_pi.1 h2 a) b
  exact h3.congr_of_eventuallyEq ((coarseQ_eq_chart K X f t).mono fun q hq => hq a b)

theorem cpT_sm {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) (n : ℕ) : ContDiffAt ℝ n
    (fun q : ℝ × (cpK K f → Lie N) => cpT K X f q.1 (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (t, 0) := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × (cpK K f → Lie N) => 1 - (∑ a, ∑ b,
      Complex.reCLM ((transField X q.1 (jCoarse (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) f).1 a b *
        Complex.conjCLE ((coarseQ K (transField (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2))) f).1 a b))) / N) (t, 0) := by
    refine contDiffAt_const.sub (ContDiffAt.div_const ?_ _)
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    refine Complex.reCLM.contDiff.contDiffAt.comp (t, 0) ?_
    exact (contDiff_V K X f a b).contDiffAt.mul
      (Complex.conjCLE.contDiff.contDiffAt.comp (t, 0) (contDiffAt_Q K X hτ f ht a b))
  refine (h.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact rho_mul_inv _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε)

theorem coarseQ_congr {U U' : Field ℤ (SU N)} {f : Link ℤ} (h : ∀ e ∈ ballF K f, U e = U' e) :
    coarseQ K U f = coarseQ K U' f := by
  unfold coarseQ
  apply K.q_local f.2
  intro e he
  refine h _ ((YMFlow.Lib.Torus.mem_shiftLinks _ _ _).2 ?_)
  rw [add_sub_cancel_right]
  exact YMFlow.Lib.Misc.mem_ballLinks_of_ldist e f.2 _ he

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem cpT_dep (f : Link ℤ) (t : ℝ) (A A' : JLink → Lie N) (h : ∀ i ∈ cpK K f, A i = A' i) : cpT K X f t A = cpT K X f t A' := by
  unfold cpT
  have h1 : transField X t (jCoarse A) f = transField X t (jCoarse A') f := by
    have : jCoarse A f = jCoarse A' f := h _ (Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self f))
    simp only [transField, this]
  have h2 : coarseQ K (transField (fineX K.b X) t (jFine A)) f = coarseQ K (transField (fineX K.b X) t (jFine A')) f :=
    coarseQ_congr K fun e he => by
      have : jFine A e = jFine A' e := h _ (Finset.inl_mem_disjSum.2 he)
      simp only [transField, this]
  rw [h1, h2]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε)

theorem tgt_coarse (f : Link ℤ) : coarseZ K.b (unit f.2) + coarseZ K.b f.1 = coarseZ K.b f.tgt := by
  rw [← YMFlow.Lib.Misc.coarseZ_add, add_comm]; rfl

/-- The covariance for fields with small plaquettes. -/
theorem coarseQ_gauge' (U : Field ℤ (SU N)) (g : Gauge ℤ N) (f : Link ℤ) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) :
    coarseQ K (gaugeAct g U) f = gaugeAct (fun y => g (coarseZ K.b y)) (coarseQ K U) f := by
  unfold coarseQ
  rw [YMFlow.Lib.Misc.translate_gaugeAct_Remainder, YMFlow.Lib.Torus.q_gauge K _ _ f.2 (fun p => by rw [YMFlow.Lib.OneStep.hol_translate]; exact hU _)
    (fun p => by rw [YMFlow.Lib.Misc.hol_gaugeAct_CovOps, YMFlow.Lib.Resolvent.absSU_conj, YMFlow.Lib.OneStep.hol_translate]; exact hU _)]
  simp only [gaugeAct, zero_add, tgt_coarse]

/-- The coordinates are small on the ball of `f`. -/
def FlB (Y : Lie N) (t : ℝ) (f : Link ℤ) (B : Field ℤ (Lie N)) : Prop :=
  ∀ e ∈ ballF K f, absSU (expSU (YMFlow.Lib.Taylor.trA Y t B e)) ≤ K.δ₀ / 8

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The fields which are small on the ball of `f`. -/
theorem sliceNhd_flB (t : ℝ) (f : Link ℤ) : YMFlow.Lib.Taylor.SliceNhd {A : JLink → Lie N | FlB K (fineX K.b X) t f (jFine A)} 0 := by
  have h := K.δ₀_pos
  obtain ⟨η, hη, hs⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt (N := N) (YMFlow.Lib.Misc.K_N_pos K) (δ := K.δ₀ / 8) (by positivity)
  intro m F
  refine (ballF K f).eventually_all.2 fun e _ => ?_
  have hc : ContinuousAt (fun Y : Lie N => YMFlow.Lib.SUChart.matActLin (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y) 0 :=
    (ContinuousLinearMap.continuous _).continuousAt
  have hp : ∀ᶠ Y in 𝓝 (0 : Lie N), absSU (expSU (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y)) ≤ K.δ₀ / 8 := by
    have := (tendsto_matActL (Upsilon (fineX K.b X) t (ptR e.1) (midpt e))).eventually (Metric.ball_mem_nhds (0 : Lie N) hη)
    filter_upwards [this] with Y hY
    rw [dist_zero_right] at hY
    exact (hs _ hY).le
  exact sliceNhd_coord (Ix := JLink) (.inl e) hp m F

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε)

/-- The covariance of the coarse field near `U^{(t)}`. -/
theorem coarseQ_gauge {Y : Lie N} {t : ℝ} (ht : absSU (expSU (t • Y)) ≤ K.δ₀ / 2) {f : Link ℤ} {B : Field ℤ (Lie N)}
    (hB : FlB K Y t f B) (g : Gauge ℤ N) : coarseQ K (gaugeAct g (transField Y t B)) f =
      gaugeAct (fun y => g (coarseZ K.b y)) (coarseQ K (transField Y t B)) f := by
  have hN := YMFlow.Lib.Misc.K_N_pos K
  have hd := K.δ₀_pos
  let B' : Field ℤ (Lie N) := fun e => if e ∈ ballF K f then B e else 0
  have e1 : ∀ e ∈ ballF K f, transField Y t B e = transField Y t B' e := fun e he => by
    have : B' e = B e := if_pos he
    simp only [transField, this]
  have hfl : ∀ p, absSU (hol (transField Y t B') p) ≤ K.δ₀ := fun p => by
    refine (absSU_hol_pert hN _ (magField Y t) (a := K.δ₀ / 8) (fun e => ?_) p).trans ?_
    · rw [YMFlow.Lib.Taylor.transField_eq]
      simp only [expMul, mul_inv_cancel_right]
      by_cases he : e ∈ ballF K f
      · have : YMFlow.Lib.Taylor.trA Y t B' e = YMFlow.Lib.Taylor.trA Y t B e := by simp only [YMFlow.Lib.Taylor.trA, B', if_pos he]
        rw [this]; exact hB e he
      · have : YMFlow.Lib.Taylor.trA Y t B' e = 0 := by simp only [YMFlow.Lib.Taylor.trA, B', if_neg he, YMFlow.Lib.Misc.matAct_zero]
        rw [this, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.absSU_one' hN]; positivity
    · have := YMFlow.Lib.Misc.hol_magA_le hN Y t 0 (K.δ₀ / 2) (by positivity) ht p
      rw [← YMFlow.Lib.Misc.magField_eq] at this
      linarith
  have e2 : coarseQ K (gaugeAct g (transField Y t B)) f = coarseQ K (gaugeAct g (transField Y t B')) f :=
    coarseQ_congr K fun e he => by simp only [gaugeAct, e1 e he]
  have e3 : coarseQ K (transField Y t B) f = coarseQ K (transField Y t B') f := coarseQ_congr K e1
  rw [e2, coarseQ_gauge' K _ g f hfl]
  simp only [gaugeAct, e3]

/-- The coarse field of a translate. -/
theorem coarseQ_shift (u : Pt ℤ) (U : Field ℤ (SU N)) (f : Link ℤ) :
    coarseQ K U (YMFlow.Lib.Misc.tl u f) = coarseQ K (translate (coarseZ K.b u) U) f := by
  unfold coarseQ YMFlow.Lib.Misc.tl
  simp only
  rw [YMFlow.Lib.Misc.coarseZ_add, YMFlow.Lib.Taylor.translate_add]

theorem rho_gauge (g g' V W : SU N) : rho (g * V * g'⁻¹ * (g * W * g'⁻¹)⁻¹) = rho (V * W⁻¹) := by
  have e : g * V * g'⁻¹ * (g * W * g'⁻¹)⁻¹ = g * (V * W⁻¹) * g⁻¹ := by group
  have ht : ((g * (V * W⁻¹) * g⁻¹ : SU N).1).trace = ((V * W⁻¹ : SU N).1).trace := by
    have h1 : (g * (V * W⁻¹) * g⁻¹ : SU N).1 = g.1 * (V * W⁻¹ : SU N).1 * star g.1 := rfl
    rw [h1, Matrix.trace_mul_cycle, YMFlow.Lib.SUChart.star_mul_self g, Matrix.one_mul]
  rw [e]
  unfold rho
  rw [ht]

theorem rho_nonneg (hN : 0 < N) (V : SU N) : 0 ≤ rho V := by
  have h := YMFlow.Lib.SUChart.frob_sq_sub_one V
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold rho
  rw [sub_nonneg, div_le_one hN']
  have h2 : (0 : ℝ) ≤ 2 * N - 2 * (YMFlow.Lib.SUChart.mat V).trace.re := by rw [← h]; positivity
  linarith

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem cpT_st {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (k : JLab N) (ht : |t| < τ) : YMFlow.Lib.Taylor.dD (cpT K X f t) 0 [dL k] = 0 := by
  show iteratedFDeriv ℝ 1 (YMFlow.Lib.Taylor.sliceX (cpT K X f t) 0 (YMFlow.Lib.Taylor.fieldsL [dL k])) 0 (YMFlow.Lib.Misc.ev 1) = 0
  rw [iteratedFDeriv_one_apply]
  have hm : IsLocalMin (YMFlow.Lib.Taylor.sliceX (cpT K X f t) 0 (YMFlow.Lib.Taylor.fieldsL [dL k])) 0 := by
    refine Eventually.of_forall fun y => ?_
    have e : YMFlow.Lib.Taylor.sliceX (cpT K X f t) 0 (YMFlow.Lib.Taylor.fieldsL [dL k]) 0 = 0 := by
      unfold YMFlow.Lib.Taylor.sliceX
      rw [show (0 : JLink → Lie N) + ∑ i, (0 : Fin [dL k].length → ℝ) i • YMFlow.Lib.Taylor.fieldsL [dL k] i = 0 by simp]
      exact cpT_zero K X hτ f ht
    rw [e]
    exact rho_nonneg (YMFlow.Lib.Misc.K_N_pos K) _
  rw [hm.fderiv_eq_zero]; rfl

end YMFlow.Lib.Ward
