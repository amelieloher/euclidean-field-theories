module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Misc.Misc25
public import YMFlow.Lib.Misc.Misc29
public import YMFlow.Lib.Misc.Misc31
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep07
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Ward.Ward01

/-!
# YMFlow.Lib.Misc.Misc32

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.P4a`
- `YMFlow.M2.Proofs.Covariant.P4b`
- `YMFlow.M2.Proofs.Covariant.Conj`
- `YMFlow.M2.Proofs.Covariant.P45`
- `YMFlow.M2.Proofs.Covariant.Blk`
- `YMFlow.M2.Proofs.Covariant.Dom`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.LiftAll.Bound`
- `YMFlow.M2.Proofs.Completion.Symm`
- `YMFlow.M2.Proofs.FormalTorus.PU.Step`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jfrak_one (n : Fin 3) : jfrak (TKernel.one : TKernel ι ι) n = 0 := by
  have k : KBt (TKernel.one : TKernel ι ι).toC := by rw [one_toC]; exact KBt_one
  simp only [jfrak, adj_one, rmul_one k, trLog_one, mul_zero]

theorem part4c : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (p : ι → Prop) (nf : TKernel ι ι), M2.IsCov adE adE nf →
      (∀ n y y' i j, nf n y y' i j ≠ 0 → p i ∧ ¬ p j) → ∀ n, jfrak (TKernel.one + nf) n = 0 := by
  intro ι _ _ adE hA p nf hnf hp n
  have h2 := nf_sq hp
  have k1 : KBt (TKernel.one : TKernel ι ι).toC := isCov_kbt (isCov_one (adE := adE))
  have kn := isCov_kbt hnf
  have ks : ∀ θ : ℝ, KBt (θ • nf).toC := fun θ => isCov_kbt (isCov_smul θ hnf)
  have hinv : ∀ θ ∈ Icc (0 : ℝ) 1, M2.IsCov adE adE (TKernel.one - θ • nf) ∧
      (TKernel.one + θ • nf).mul (TKernel.one - θ • nf) = TKernel.one ∧
      (TKernel.one - θ • nf).mul (TKernel.one + θ • nf) = TKernel.one := fun θ _ => by
    have kp := isCov_kbt (isCov_add (isCov_one (adE := adE)) (isCov_smul θ hnf))
    have km := isCov_kbt (isCov_sub (isCov_one (adE := adE)) (isCov_smul θ hnf))
    refine ⟨isCov_sub isCov_one (isCov_smul θ hnf), ?_, ?_⟩
    · rw [rmul_sub kp k1 (ks θ), rmul_one kp, radd_mul k1 (ks θ) (ks θ), rone_mul (ks θ),
        rsmul_mul θ kn (ks θ), rmul_smul θ kn kn, h2, smul_zero, smul_zero]
      abel
    · rw [rmul_add km k1 (ks θ), rmul_one km, rsub_mul k1 (ks θ) (ks θ), rone_mul (ks θ),
        rsmul_mul θ kn (ks θ), rmul_smul θ kn kn, h2, smul_zero, smul_zero]
      abel
  have hz : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => jfrak (TKernel.one + s • nf) n) 0 (Icc 0 1) θ := fun θ hθ => by
    have d := dom9 ι ι adE adE hA hA (fun θ => TKernel.one + θ • nf) (fun _ => nf)
      (fun θ => TKernel.one - θ • nf) (Icc 0 1) (convex_Icc 0 1)
      (loc_of_family (affine_family isCov_one hnf 0 1)) hinv θ hθ n
    beta_reduce at d
    rwa [rsub_mul k1 (ks θ) kn, rone_mul kn, rsmul_mul θ kn kn, h2, smul_zero, sub_zero,
      nf_tr hp] at d
  have e := eq_of_hasDeriv_zero zero_le_one hz
  simp only [one_smul, zero_smul, add_zero] at e
  rw [e, jfrak_one]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
variable [DecidableEq ι] [DecidableEq ι'] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
  {A : TKernel ι ι'} {B : TKernel ι' ι} {V W : TKernel ι' ι'}

include hA hA' in
theorem inv_conj (hAc : M2.IsCov adE adE' A) (hBc : M2.IsCov adE' adE B) (h1 : A.mul B = TKernel.one)
    (h2 : B.mul A = TKernel.one) (hV : M2.IsCov adE' adE' V) (hVa : V.adj = V)
    (hVp : ∀ Oz, V.IsCovariantWith adE' adE' Oz → ∀ k, (tSymbol Oz 0 k).PosDef) :
    (A.mul (V.mul A.adj)).inv = B.adj.mul (V.inv.mul B) := by
  have hpos := pos_conj hA hA' hAc hBc h1 hV hVa hVp
  have hP := isCov_mul hAc (isCov_mul hV (isCov_adj hA hA' hAc))
  obtain ⟨hIc, -, hm'⟩ := real_inv hP.choose_spec fun k => (hpos.2 _ hP.choose_spec k).isUnit
  obtain ⟨hVIc, hVm, -⟩ := real_inv hV.choose_spec fun k => (hVp _ hV.choose_spec k).isUnit
  have kA := isCov_kbt hAc
  have kB := isCov_kbt hBc
  have kV := isCov_kbt hV
  have kAa := isCov_kbt (isCov_adj hA hA' hAc)
  have kBa := isCov_kbt (isCov_adj hA' hA hBc)
  have kVI := isCov_kbt hVIc
  have kR := isCov_kbt (isCov_mul hVIc hBc)
  have kVA := isCov_kbt (isCov_mul hV (isCov_adj hA hA' hAc))
  have hY : (A.mul (V.mul A.adj)).mul (B.adj.mul (V.inv.mul B)) = TKernel.one := by
    rw [rmul_assoc kA kVA (isCov_kbt (isCov_mul (isCov_adj hA' hA hBc) (isCov_mul hVIc hBc))),
      rmul_assoc kV kAa (isCov_kbt (isCov_mul (isCov_adj hA' hA hBc) (isCov_mul hVIc hBc))),
      ← rmul_assoc kAa kBa kR, ← YMFlow.Lib.SUChart.adj_mul, h2, adj_one, rone_mul kR, ← rmul_assoc kV kVI kB, hVm,
      rone_mul kB, h1]
  exact rinv_unique (isCov_kbt hP) (isCov_kbt hIc) (isCov_kbt (isCov_mul (isCov_adj hA' hA hBc)
    (isCov_mul hVIc hBc))) hm' hY

include hA hA' in
/-- **`Tr log(𝒜𝒵𝒜*) = Tr log(𝒜𝒜*) + Tr log 𝒵`.** -/
theorem trLog_conj (hAc : M2.IsCov adE adE' A) (hBc : M2.IsCov adE' adE B) (h1 : A.mul B = TKernel.one)
    (h2 : B.mul A = TKernel.one) {Z : TKernel ι' ι'} (hZ : M2.IsPosCov adE' Z) (n : Fin 3) :
    (A.mul (Z.mul A.adj)).trLog n = (A.mul A.adj).trLog n + Z.trLog n := by
  have hZc : M2.IsCov adE' adE' Z := ⟨_, hZ.choose_spec.1⟩
  have hW := isCov_sub hZc (isCov_one (adE := adE'))
  have hAa := isCov_adj hA hA' hAc
  have kA := isCov_kbt hAc
  have kAa := isCov_kbt hAa
  have kW := isCov_kbt hW
  have k1 := isCov_kbt (isCov_one (adE := adE'))
  set V : ℝ → TKernel ι' ι' := fun θ => TKernel.one + θ • (Z - TKernel.one)
  have hVc : ∀ θ, M2.IsCov adE' adE' (V θ) := fun θ => isCov_add isCov_one (isCov_smul θ hW)
  have eP : ∀ θ : ℝ, A.mul ((V θ).mul A.adj) = A.mul A.adj + θ • A.mul ((Z - TKernel.one).mul A.adj) :=
    fun θ => by
      simp only [V]
      rw [radd_mul k1 (isCov_kbt (isCov_smul θ hW)) kAa, rone_mul kAa, rsmul_mul θ kW kAa,
        rmul_add kA kAa (isCov_kbt (isCov_smul θ (isCov_mul hW hAa))), rmul_smul θ kA (isCov_kbt (isCov_mul hW hAa))]
  have hfV := loc_of_family (affine_family (isCov_one (adE := adE')) hW 0 1)
  have hfP := loc_of_family (affine_family (isCov_mul hAc hAa) (isCov_mul hAc (isCov_mul hW hAa)) 0 1)
  have hz : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => (A.mul A.adj + s • A.mul ((Z - TKernel.one).mul A.adj)).trLog n - (V s).trLog n) 0
        (Icc 0 1) θ := fun θ hθ => by
    have hp := pos_path hZ hθ
    have dV := dom8 ι' adE' hA' _ _ _ (convex_Icc 0 1) hfV (fun θ hθ => pos_path hZ hθ) θ hθ n
    have dP := dom8 ι adE hA _ _ _ (convex_Icc 0 1) hfP (fun θ hθ => by
      rw [← eP]; exact pos_conj hA hA' hAc hBc h1 (hVc θ) (pos_path hZ hθ).1 (pos_path hZ hθ).2) θ hθ n
    have e := tr_conj hA hA' hAc hBc h2 (real_inv (hVc θ).choose_spec fun k =>
      (hp.2 _ (hVc θ).choose_spec k).isUnit).1 hW n
    rw [← eP, inv_conj hA hA' hAc hBc h1 h2 (hVc θ) hp.1 hp.2, e] at dP
    have h := dP.sub dV
    simp only [V, sub_self] at h
    exact h
  have e := eq_of_hasDeriv_zero zero_le_one hz
  simp only [V, one_smul, zero_smul, add_zero, add_sub_cancel, trLog_one, sub_zero] at e
  have e1 : A.mul (Z.mul A.adj) = A.mul A.adj + A.mul ((Z - TKernel.one).mul A.adj) := by
    have := eP 1
    simp only [V, one_smul, add_sub_cancel] at this
    exact this
  rw [e1]
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder

theorem part4a : ∀ (ι ι' ι'' : Type) [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι] [DecidableEq ι']
    [DecidableEq ι''] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ) (adE'' : Matrix ι'' ι'' ℝ),
    adE.transpose = -adE → adE'.transpose = -adE' → adE''.transpose = -adE'' →
    ∀ (A : TKernel ι ι') (A' : TKernel ι' ι''), M2.IsCov adE adE' A → M2.HasCovInv adE adE' A →
      M2.IsCov adE' adE'' A' → M2.HasCovInv adE' adE'' A' →
        ∀ n, jfrak (A.mul A') n = jfrak A n + jfrak A' n := by
  intro ι ι' ι'' _ _ _ _ _ _ adE adE' adE'' hA hA' hA'' A A' hAc hAi hA'c hA'i n
  have hZ := posCov_AA hA' hA'' hA'c hA'i
  obtain ⟨B, hBc, h1, h2⟩ := hAi
  have kA := isCov_kbt hAc
  have kA' := isCov_kbt hA'c
  have kAa := isCov_kbt (isCov_adj hA hA' hAc)
  have kA'a := isCov_kbt (isCov_adj hA' hA'' hA'c)
  have e : (A.mul A').mul (A.mul A').adj = A.mul ((A'.mul A'.adj).mul A.adj) := by
    rw [YMFlow.Lib.SUChart.adj_mul, rmul_assoc kA kA' (isCov_kbt (isCov_mul (isCov_adj hA' hA'' hA'c) (isCov_adj hA hA' hAc))),
      rmul_assoc kA' kA'a kAa]
  simp only [jfrak]
  rw [e, trLog_conj hA hA' hAc hBc h1 h2 hZ n]
  ring

/-- **`Part4`**. -/
theorem part4 : _root_.YMFlow.M2.Covariant.Part4 :=
  ⟨part4a, fun ι ι' _ _ _ _ adE adE' hA hA' A A' Ainv S hS h hinv θ hθ n =>
    dom9 ι ι' adE adE' hA hA' A A' Ainv S hS (loc_of_family h) hinv θ hθ n, part4c, part4d⟩

theorem trLog_unitary {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ} (hA : adE.transpose = -adE) (hF : adF.transpose = -adF)
    {O : TKernel ι ι} (hO : M2.IsPosCov adE O) {U : TKernel ι κ} (hU : M2.IsCov adE adF U)
    (h1 : U.mul U.adj = TKernel.one) (h2 : U.adj.mul U = TKernel.one) (n : Fin 3) :
    (U.adj.mul (O.mul U)).trLog n = O.trLog n := by
  have e := trLog_conj hF hA (isCov_adj hA hF hU) hU h2 h1 hO n
  rw [YMFlow.Lib.SUChart.adj_adj, h2, trLog_one, zero_add] at e
  exact e

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ}

theorem inv_smul {O : TKernel ι ι} (hO : M2.IsPosCov adE O) {θ : ℝ} (hθ : 0 < θ) :
    (θ • O).inv = θ⁻¹ • O.inv := by
  have hOc : M2.IsCov adE adE O := ⟨_, hO.choose_spec.1⟩
  have hp := pos_smul hO hθ
  have hsc := isCov_smul θ hOc
  obtain ⟨hIc, -, hm'⟩ := real_inv hsc.choose_spec fun k => (hp.2 _ hsc.choose_spec k).isUnit
  obtain ⟨hJc, hJm, -⟩ := real_inv hO.choose_spec.1 fun k => (hO.choose_spec.2.2 k).isUnit
  have kO := isCov_kbt hOc
  have kJ := isCov_kbt ⟨_, hJc.choose_spec⟩
  refine rinv_unique (isCov_kbt hsc) (isCov_kbt hIc) (isCov_kbt (isCov_smul θ⁻¹ ⟨_, hJc.choose_spec⟩)) hm' ?_
  rw [rsmul_mul θ kO (isCov_kbt (isCov_smul θ⁻¹ ⟨_, hJc.choose_spec⟩)), rmul_smul θ⁻¹ kO kJ, hJm, smul_smul,
    mul_inv_cancel₀ hθ.ne', one_smul]

theorem trLog_smul {O : TKernel ι ι} (hA : adE.transpose = -adE) (hO : M2.IsPosCov adE O) {a : ℝ}
    (ha : 0 < a) (n : Fin 3) :
    (a • O).trLog n = O.trLog n + if n = 0 then Fintype.card ι * Real.log a else 0 := by
  have hOc : M2.IsCov adE adE O := ⟨_, hO.choose_spec.1⟩
  obtain ⟨hJc, -, hJm'⟩ := real_inv hO.choose_spec.1 fun k => (hO.choose_spec.2.2 k).isUnit
  have kO := isCov_kbt hOc
  have kJ := isCov_kbt ⟨_, hJc.choose_spec⟩
  set lo := min 1 a
  set hi := max 1 a
  have hlo : 0 < lo := lt_min one_pos ha
  have h0 : M2.IsCov adE adE (0 : TKernel ι ι) := by simpa using isCov_smul 0 hOc
  have hf := loc_of_family (affine_family h0 hOc lo hi)
  have hz : ∀ θ ∈ Icc lo hi, HasDerivWithinAt
      (fun s => ((0 : TKernel ι ι) + s • O).trLog n - if n = 0 then Fintype.card ι * Real.log s else 0) 0
        (Icc lo hi) θ := fun θ hθ => by
    have hθ0 : 0 < θ := hlo.trans_le hθ.1
    have d := dom8 ι adE hA _ _ _ (convex_Icc lo hi) hf (fun θ hθ => by
      rw [zero_add]; exact pos_smul hO (hlo.trans_le hθ.1)) θ hθ n
    rw [zero_add, inv_smul hO hθ0, rsmul_mul θ⁻¹ kJ kO, hJm', Tr_smul, Tr_one] at d
    have dl : HasDerivWithinAt (fun s => if n = 0 then (Fintype.card ι : ℝ) * Real.log s else 0)
        (if n = 0 then (Fintype.card ι : ℝ) * θ⁻¹ else 0) (Icc lo hi) θ := by
      split_ifs
      · exact ((Real.hasDerivAt_log hθ0.ne').const_mul _).hasDerivWithinAt
      · exact hasDerivWithinAt_const _ _ _
    exact (d.sub dl).congr_deriv (by split_ifs <;> ring)
  have e := eq_of_hasDeriv_zero (min_le_max) hz
  simp only [zero_add] at e
  rcases le_total 1 a with h | h
  · simp only [min_eq_left h, max_eq_right h, one_smul, Real.log_one, mul_zero, ite_self,
      sub_zero] at e
    linarith
  · simp only [min_eq_right h, max_eq_left h, one_smul, Real.log_one, mul_zero, ite_self,
      sub_zero] at e
    linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem inv_props {V : TKernel ι ι} (hV : M2.IsCov adE adE V)
    (hVp : ∀ Oz, V.IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef) :
    M2.IsCov adE adE V.inv ∧ V.mul V.inv = TKernel.one ∧ V.inv.mul V = TKernel.one :=
  real_inv hV.choose_spec fun k => (hVp _ hV.choose_spec k).isUnit

theorem inv_blk {X : TKernel ι ι} {Y : TKernel κ κ} (hX : M2.IsCov adE adE X) (hY : M2.IsCov adF adF Y)
    (hXp : ∀ Oz, X.IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef)
    (hYp : ∀ Oz, Y.IsCovariantWith adF adF Oz → ∀ k, (tSymbol Oz 0 k).PosDef) :
    (M2.tkSum X Y).inv = M2.tkSum X.inv Y.inv := by
  obtain ⟨hXi, hX1, -⟩ := inv_props hX hXp
  obtain ⟨hYi, hY1, -⟩ := inv_props hY hYp
  have hS := isCov_blk hX hY
  obtain ⟨hSi, -, hS2⟩ := inv_props hS (pos_blk hX hY hXp hYp)
  refine rinv_unique (isCov_kbt hS) (isCov_kbt hSi) (isCov_kbt (isCov_blk hXi hYi)) hS2 ?_
  rw [mul_blk (isCov_kbt hX) (isCov_kbt hXi) (isCov_kbt hY) (isCov_kbt hYi), hX1, hY1, blk_one]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The derivative of `trLog` along the path `1 + θ(𝒵 - 1)`, `θ ∈ [0,1]` (`dom8`). -/
theorem path_deriv {m : Type} [Fintype m] [DecidableEq m] {ad : Matrix m m ℝ} (had : ad.transpose = -ad)
    {Z : TKernel m m} (hZ : M2.IsPosCov ad Z) (n : Fin 3) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => (TKernel.one + s • (Z - TKernel.one)).trLog n)
      (((TKernel.one + θ • (Z - TKernel.one)).inv.mul (Z - TKernel.one)).Tr n) (Icc 0 1) θ :=
  dom8 _ _ had _ _ _ (convex_Icc 0 1)
    (loc_of_family (affine_family isCov_one (isCov_sub ⟨_, hZ.choose_spec.1⟩ isCov_one) 0 1))
    (fun _ hs => pos_path hZ hs) θ hθ n

/-- **`trLog (𝒪 ⊕ 𝒪') = trLog 𝒪 + trLog 𝒪'`** (`Part5`, first clause). -/
theorem trLog_blk (hA : adE.transpose = -adE) (hF : adF.transpose = -adF) {O : TKernel ι ι}
    {O' : TKernel κ κ} (hO : M2.IsPosCov adE O) (hO' : M2.IsPosCov adF O') (n : Fin 3) :
    (M2.tkSum O O').trLog n = O.trLog n + O'.trLog n := by
  have hOc : M2.IsCov adE adE O := ⟨_, hO.choose_spec.1⟩
  have hOc' : M2.IsCov adF adF O' := ⟨_, hO'.choose_spec.1⟩
  have hz : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => (TKernel.one + s • (M2.tkSum O O' - TKernel.one)).trLog n -
        (TKernel.one + s • (O - TKernel.one)).trLog n - (TKernel.one + s • (O' - TKernel.one)).trLog n)
      0 (Icc 0 1) θ := by
    intro θ hθ
    refine (((path_deriv (adS_anti hA hF) (posCov_blk hO hO') n hθ).sub (path_deriv hA hO n hθ)).sub
      (path_deriv hF hO' n hθ)).congr_deriv ?_
    have pB := pos_path hO hθ
    have pB' := pos_path hO' hθ
    have cB := isCov_add isCov_one (isCov_smul θ (isCov_sub hOc isCov_one))
    have cB' := isCov_add isCov_one (isCov_smul θ (isCov_sub hOc' isCov_one))
    obtain ⟨hBi, -, -⟩ := inv_props cB pB.2
    obtain ⟨hBi', -, -⟩ := inv_props cB' pB'.2
    rw [← blk_path, inv_blk cB cB' pB.2 pB'.2, ← blk_one, ← blk_sub,
      mul_blk (isCov_kbt hBi) (isCov_kbt (isCov_sub hOc isCov_one)) (isCov_kbt hBi')
        (isCov_kbt (isCov_sub hOc' isCov_one)), Tr_blk]
    ring
  have e := eq_of_hasDeriv_zero zero_le_one hz
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, trLog_one] at e
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]

/-- **`Part5`**. -/
theorem part5 : _root_.YMFlow.M2.Covariant.Part5 := by
  intro ι κ _ _ _ _ adE adF hA hF O O' hO hO' n
  exact ⟨trLog_blk hA hF hO hO' n, fun a ha => trLog_smul hA hO ha n,
    fun U hU h1 h2 => trLog_unitary hA hF hO hU h1 h2 n⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory

/-- The inverse of a translation invariant kernel (11:133, 11:155). -/
theorem dom6 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (O : KernelC ι ι),
    (∃ c C : ℝ, 0 < c ∧ ∀ y z i j, O y (y + z) i j = O 0 z i j ∧
      ‖O 0 z i j‖ ≤ C * Real.exp (-(c * pdist z 0))) → (∀ k, IsUnit (O.symbol0 k)) →
      (∀ y y' i j, IntegrableOn (fun k => (O.symbol0 k)⁻¹ i j * star (ewave k (y' - y))) kbox) ∧
        M2.IsKernelC (KernelC.invTI O) := by
  intro ι _ _ O ⟨c, C, hc, hO⟩ hS
  have ha : YMFlow.Lib.Series.ED fun z => O 0 z := ⟨c, max C 0, hc, le_max_right _ _, fun z i j =>
    (hO 0 z i j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  have hS' : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => O 0 z) k) := hS
  refine ⟨fun y y' i j =>
    ((YMFlow.Lib.Series.continuous_inv_sym ha hS' i j).mul (YMFlow.Lib.SUChart.continuous_star_wave _)).integrableOn_Icc, ?_⟩
  have e : (fun z => KernelC.invTI O 0 z) = icoef (YMFlow.Lib.Series.sym fun z => O 0 z) :=
    funext fun z => by rw [invTI_apply, sub_zero]
  have hb := ed_icoef ha hS'
  rw [← e] at hb
  exact isKernelC_of_KB (KB_of_TI (TI_invTI O) hb)

/-- **`PartDom`**. -/
theorem partDom : _root_.YMFlow.M2.Covariant.PartDom :=
  ⟨dom1, dom2, dom3, dom4, dom5, dom6, dom7, dom8, dom9⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A linear extension of `coverForm · l` to all families. -/
def cf (N l : ℕ) (hl : 1 ≤ l) : YMFlow.Lib.OneStep.Fam N →ₗ[ℝ] Form N l :=
  Classical.choose (LinearMap.exists_extend (YMFlow.Lib.OneStep.coverLin N l hl))

theorem cf_eq {l : ℕ} (hl : 1 ≤ l) {a : YMFlow.Lib.OneStep.Fam N} (ha : a ∈ YMFlow.Lib.OneStep.coverSub N l) :
    cf N l hl a = coverForm a l hl :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (YMFlow.Lib.OneStep.coverLin N l hl))) ⟨a, ha⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem norm_mulVec_le_LiftAll (X : Matrix Dir Dir ℂ) (v : Dir → ℂ) : ‖X *ᵥ v‖ ≤ 4 * mnorm X * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (by have := YMFlow.Lib.Torus.mnorm_nonneg X; have := norm_nonneg v; positivity)).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖X i l * v l‖ ≤ ∑ _l : Dir, mnorm X * ‖v‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (YMFlow.Lib.Misc.norm_entry_le_mnorm X i l) (norm_le_pi_norm v l) (norm_nonneg _) (YMFlow.Lib.Torus.mnorm_nonneg _)
    _ = 4 * mnorm X * ‖v‖ := by simp; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem term_symPull (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hP : ∀ (τ : PointSym) Y W, a Y ((τ.toSym : Sym ℤ).pull W) = a (τ.imageSet Y) W)
    (Θ : Sym ℤ) (t : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    a t.2 (translate t.1 (Θ.pull V)) =
      a (symEquiv (ptOf Θ) Θ.shift t).2 (translate (symEquiv (ptOf Θ) Θ.shift t).1 V) := by
  rw [sym_pull_eq, ← YMFlow.Lib.Torus.translate_pull, hP, translate_translate]
  rfl

/-- The formal sum of a family invariant under the point symmetries is invariant under all
symmetries. -/
theorem diff_symPull {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hP : ∀ (τ : PointSym) Y V, W.a Y ((τ.toSym : Sym ℤ).pull V) = W.a (τ.imageSet Y) V)
    (Θ : Sym ℤ) (U V : Field ℤ (SU N)) : W.diff (Θ.pull U) (Θ.pull V) = W.diff U V := by
  unfold LocalTerms.diff
  rw [tsum_congr fun t => by rw [term_symPull W.a hP Θ t V, term_symPull W.a hP Θ t U]]
  exact (symEquiv (ptOf Θ) Θ.shift).tsum_eq
    (fun t => W.a t.2 (translate t.1 V) - W.a t.2 (translate t.1 U))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.PU

open scoped ENNReal NNReal
open Function MeasureTheory
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co Fi' Co' : Type} [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi'] [DecidableEq Co']
variable {qF : Fi → Fi'} {qC : Co → Co'} {pos : Fi ⊕ Co → Pt ℤ} {Γ Γe : Fi → Fi → ℝ} {J : Fi → Co → ℝ}
  {Γ' : Fi' → Fi' → ℝ} {J' : Fi' → Co' → ℝ} {G Ge : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

omit [DecidableEq Fi] [DecidableEq Co] in
theorem dfine_degLE {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) (x : Fi) (α : LieIdx N) :
    (MFam.dfine P x α).DegLE D := fun d h => YMFlow.Lib.Ward.dfine_zero_of P x α d (hP _ (by omega))

end YMFlow.Lib.Misc.PU
