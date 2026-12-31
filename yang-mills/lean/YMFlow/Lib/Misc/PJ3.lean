module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Field
public import YMFlow.Defs.Lattice
public import YMFlow.Defs.Symmetry
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Forms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Paper.Defs.S9

/-!
# YMFlow.Lib.Misc.PJ3

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Remainder.ETerm`: `phiL`, `phiL_injective`, `pullTorus_translate`, `Gfun`, `Tset`, `Gfun_dep`, `Gfun_isCk`, `Gfun_supDeriv_le`, `card_Tset_le`, `sdiam_Tset_le`, `tsum_mem_Tset_le`
- `YMFlow.M2.Proofs.Remainder.EDecomp`: `EIdx`, `eCoef`, `eCoef_nonneg`, `eG`, `eT`, `sbarTerm_inr`, `remTerm_inl_inr`, `eG_eq_zero`, `eG_dep`, `eG_smooth`, `supDeriv_const_mul_le`, `eG_supDeriv_le`, …
- `YMFlow.M2.Proofs.Remainder.ECount`: `e_count_inner`, `e_count`
- `YMFlow.M2.Proofs.Remainder.EvE`: `eT_sdiam_le`, `c_s_le_tau`
-/

@[expose] public section

section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The link map `e ↦ (lift of e near e₀) + y`. -/
def phiL (e₀ : Link (Torus L)) (y : Pt ℤ) (e : Link (Torus L)) : Link ℤ :=
  ((liftNear e₀ e).1 + y, e.2)

theorem phiL_injective (e₀ : Link (Torus L)) (y : Pt ℤ) : Function.Injective (phiL e₀ y) := by
  intro e e' h
  have h1 : (phiL e₀ y e).1 - y = (phiL e₀ y e').1 - y := by rw [h]
  have h2 : (phiL e₀ y e).2 = (phiL e₀ y e').2 := by rw [h]
  simp only [phiL, add_sub_cancel_right] at h1 h2
  exact YMFlow.Lib.Torus.liftNear_injective e₀ (Prod.ext h1 h2)

theorem pullTorus_translate (e₀ : Link (Torus L)) (y : Pt ℤ) (W : Field ℤ (SU N)) :
    Flow.pullTorus e₀ (translate y W) = W ∘ phiL e₀ y := rfl

/-- `V ↦ E((V^σ) ∘ φ)`. -/
def Gfun (E : Field (Torus L) (SU N) → ℝ) (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) :
    Field ℤ (SU N) → ℝ :=
  fun V => E (((σ.toSym : Sym ℤ).pull V) ∘ phiL e₀ y)

/-- The links of `ℤ⁴` read by `Gfun`. -/
def Tset (X : Finset (Link (Torus L))) (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) :
    Finset (Link ℤ) :=
  (X.image (phiL e₀ y)).image (YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ))

section

variable {E : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}

theorem Gfun_dep (hE : DependsOn E (X : Set (Link (Torus L)))) (σ : PointSym)
    (e₀ : Link (Torus L)) (y : Pt ℤ) :
    DependsOn (Gfun E σ e₀ y) (Tset X σ e₀ y : Set (Link ℤ)) :=
  YMFlow.Lib.Taylor.dependsOn_pull' (σ.toSym : Sym ℤ) (dependsOn_transport (phiL e₀ y) hE)

theorem Gfun_isCk {k : WithTop ℕ∞} (hE : DependsOn E (X : Set (Link (Torus L)))) (hk : IsCk k E X)
    (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) :
    IsCk k (Gfun E σ e₀ y) (Tset X σ e₀ y) :=
  YMFlow.Lib.Taylor.isCk_pull' (σ.toSym : Sym ℤ) (dependsOn_transport (phiL e₀ y) hE)
    (YMFlow.Lib.Taylor.isCk_transport (phiL e₀ y) ((phiL_injective e₀ y).injOn) hE hk)

theorem Gfun_supDeriv_le (hE : DependsOn E (X : Set (Link (Torus L)))) (σ : PointSym)
    (e₀ : Link (Torus L)) (y : Pt ℤ) (i : ℕ) :
    supDeriv (Gfun E σ e₀ y) (Tset X σ e₀ y) i ≤ supDeriv E X i :=
  (YMFlow.Lib.Taylor.supDeriv_pull_le' (σ.toSym : Sym ℤ) (dependsOn_transport (phiL e₀ y) hE) i).trans
    (YMFlow.Lib.Taylor.supDeriv_transport_le (phiL e₀ y) ((phiL_injective e₀ y).injOn) hE i)

end

/-- For a set of diameter at most a tenth of the side, with `e₀ ∈ X`, the support has diameter at most
`diam X + 1` (the reflections move the base point of a link by one). -/
theorem sdiam_Tset_le {X : Finset (Link (Torus L))} (hX : 10 * sdiam X ≤ (L : ℕ))
    {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X) (σ : PointSym) (y : Pt ℤ) :
    sdiam (Tset X σ e₀ y) ≤ sdiam X + 1 := by
  classical
  unfold sdiam
  refine Finset.sup_le fun ⟨fa, fb⟩ hff => ?_
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hff
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha'
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hb'
  have h1 := YMFlow.Lib.LatticeSym.lk_pdist σ (phiL e₀ y e) (phiL e₀ y e')
  have hd1 : pdist e.1 e₀.1 ≤ sdiam X :=
    Finset.le_sup (f := fun ee : Link (Torus L) × Link (Torus L) => ldist ee.1 ee.2)
      (Finset.mem_product.2 ⟨he, he₀⟩ : (e, e₀) ∈ X ×ˢ X)
  have hd2 : pdist e'.1 e₀.1 ≤ sdiam X :=
    Finset.le_sup (f := fun ee : Link (Torus L) × Link (Torus L) => ldist ee.1 ee.2)
      (Finset.mem_product.2 ⟨he', he₀⟩ : (e', e₀) ∈ X ×ˢ X)
  have hd3 : pdist e.1 e'.1 ≤ sdiam X :=
    Finset.le_sup (f := fun ee : Link (Torus L) × Link (Torus L) => ldist ee.1 ee.2)
      (Finset.mem_product.2 ⟨he, he'⟩ : (e, e') ∈ X ×ˢ X)
  have h2 : pdist (phiL e₀ y e).1 (phiL e₀ y e').1 = pdist e.1 e'.1 := by
    simp only [phiL, YMFlow.Lib.Taylor.pdist_add_right]
    exact YMFlow.Lib.Torus.pdist_liftBase e₀.1 e.1 e'.1 (sdiam X) hX hd1 hd2
  show pdist (YMFlow.Lib.LatticeSym.linkMap σ (phiL e₀ y e)).1 (YMFlow.Lib.LatticeSym.linkMap σ (phiL e₀ y e')).1 ≤ sdiam X + 1
  omega

/-- For a fixed `(σ, X, e₀)` at most `|X|` translations `y` have a given link in the support. -/
theorem tsum_mem_Tset_le (X : Finset (Link (Torus L))) (σ : PointSym) (e₀ : Link (Torus L))
    (e₁ : Link ℤ) :
    ∑' y : Pt ℤ, (if e₁ ∈ Tset X σ e₀ y then (1 : ℝ≥0∞) else 0) ≤ X.card := by
  classical
  have h1 : ∀ y : Pt ℤ, (if e₁ ∈ Tset X σ e₀ y then (1 : ℝ≥0∞) else 0) ≤
      ∑ e ∈ X, if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then (1 : ℝ≥0∞) else 0 := by
    intro y
    split_ifs with h
    · obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      exact (le_of_eq (if_pos hae).symm).trans
        (Finset.single_le_sum (f := fun e => if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then
          (1 : ℝ≥0∞) else 0) (fun _ _ => bot_le) he)
    · exact bot_le
  have h2 : ∀ e ∈ X, ∑' y : Pt ℤ, (if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then
      (1 : ℝ≥0∞) else 0) ≤ 1 := by
    intro e _
    by_cases hex : ∃ y₀, YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y₀ e) = e₁
    · obtain ⟨y₀, hy₀⟩ := hex
      have hle : ∀ y, (if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then (1 : ℝ≥0∞) else 0) ≤
          if y = y₀ then 1 else 0 := by
        intro y
        split_ifs with hy hy'
        · exact le_rfl
        · exfalso
          apply hy'
          have h3 := YMFlow.Lib.Taylor.lkS_injective (σ.toSym : Sym ℤ) (hy.trans hy₀.symm)
          have h4 : (phiL e₀ y e).1 - (liftNear e₀ e).1 = (phiL e₀ y₀ e).1 - (liftNear e₀ e).1 := by
            rw [h3]
          simpa [phiL] using h4
        · exact bot_le
        · exact le_rfl
      refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
      rw [tsum_ite_eq]
    · push Not at hex
      simp [hex]
  calc ∑' y : Pt ℤ, (if e₁ ∈ Tset X σ e₀ y then (1 : ℝ≥0∞) else 0)
      ≤ ∑' y : Pt ℤ, ∑ e ∈ X, (if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑ e ∈ X, ∑' y : Pt ℤ, (if YMFlow.Lib.Taylor.lkS (σ.toSym : Sym ℤ) (phiL e₀ y e) = e₁ then (1 : ℝ≥0∞) else 0) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _e ∈ X, (1 : ℝ≥0∞) := Finset.sum_le_sum h2
    _ = X.card := by simp

end YMFlow.Lib.Misc
end
end

section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The index set of the E-block. -/
abbrev EIdx (F : Flow K) (m : ℕ) : Type :=
  (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
    (Link (Torus (F.side m)) × Pt ℤ)

/-- The coefficient `(384 |X| L⁴)⁻¹` of the term (zero if the anchor is not in `X`). -/
def eCoef (F : Flow K) (m : ℕ) (i : EIdx F m) : ℝ :=
  if i.2.1 ∈ i.1.2.1 then
    ((Fintype.card PointSym : ℝ) * i.1.2.1.card * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ else 0

theorem eCoef_nonneg (F : Flow K) (m : ℕ) (i : EIdx F m) : 0 ≤ eCoef F m i := by
  unfold eCoef
  split_ifs
  · positivity
  · exact le_rfl

/-- The function of `U = exp(sA)` of the term. -/
def eG (F : Flow K) (m : ℕ) (hm : F.Def m) (i : EIdx F m) : Field ℤ (SU N) → ℝ :=
  fun V => eCoef F m i * Gfun ((F.adm m hm).E i.1.2.1) i.1.1 i.2.1 i.2.2 V

/-- The support of the term. -/
def eT (F : Flow K) (m : ℕ) (i : EIdx F m) : Finset (Link ℤ) :=
  if i.2.1 ∈ i.1.2.1 then Tset i.1.2.1 i.1.1 i.2.1 i.2.2 else ∅

theorem sbarTerm_inr (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) (i : EIdx F m)
    (A : Field ℤ (Lie N)) :
    F.sbarTerm m hm s (Sum.inr i) A = eG F m hm i (expField (s • A)) := by
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  simp only [Flow.sbarTerm, eG, eCoef, Gfun, pullTorus_translate]
  split_ifs <;> simp

theorem remTerm_inl_inr (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : EIdx F m) (A : Field ℤ (Lie N)) :
    F.remTerm m hm q W (Sum.inr (Sum.inl i)) A =
      eG F m hm i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) := by
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  simp only [Flow.remTerm, eG, eCoef, Gfun, pullTorus_translate]
  split_ifs <;> simp

theorem eG_eq_zero (F : Flow K) (m : ℕ) (hm : F.Def m) (i : EIdx F m) (h : i.2.1 ∉ i.1.2.1) :
    eG F m hm i = fun _ => 0 := by
  funext V
  simp [eG, eCoef, h]

theorem eG_dep (F : Flow K) (m : ℕ) (hm : F.Def m) (i : EIdx F m) :
    DependsOn (eG F m hm i) (eT F m i : Set (Link ℤ)) := by
  by_cases h : i.2.1 ∈ i.1.2.1
  · intro U U' hU
    simp only [eT, if_pos h] at hU
    show eCoef F m i * _ = eCoef F m i * _
    rw [Gfun_dep ((F.adm m hm).E_dep i.1.2.1) i.1.1 i.2.1 i.2.2 U U' hU]
  · rw [eG_eq_zero F m hm i h]
    intro U U' _
    rfl

theorem eG_smooth (F : Flow K) (m : ℕ) (hm : F.Def m) (i : EIdx F m) (U : Field ℤ (SU N)) :
    ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (eG F m hm i) (eT F m i) U) 0 := by
  by_cases h : i.2.1 ∈ i.1.2.1
  · have hc := Gfun_isCk ((F.adm m hm).E_dep i.1.2.1) ((F.adm m hm).E_smooth i.1.2.1) i.1.1 i.2.1
      i.2.2 U
    have e2 : eT F m i = Tset i.1.2.1 i.1.1 i.2.1 i.2.2 := by simp [eT, h]
    rw [e2]
    have hc' : ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞)
        (chart (Gfun ((F.adm m hm).E i.1.2.1) i.1.1 i.2.1 i.2.2) (Tset i.1.2.1 i.1.1 i.2.1 i.2.2) U) 0 := by
      exact_mod_cast hc
    exact (contDiffAt_const (c := eCoef F m i)).mul hc'
  · rw [eG_eq_zero F m hm i h]
    exact contDiffAt_const

/-- `‖D^l(cf)‖_∞ ≤ |c| ‖D^l f‖_∞` for a function which is `C^l` in the chart at every field. -/
theorem supDeriv_const_mul_le {S : Type} [CommRing S] [DecidableEq S] (k : ℝ)
    (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (l : ℕ)
    (hf : ∀ U, ContDiffAt ℝ (l : WithTop ℕ∞) (chart f Y U) 0) :
    supDeriv (fun V => k * f V) Y l ≤ ENNReal.ofReal |k| * supDeriv f Y l := by
  unfold supDeriv
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun U => ?_
  have e1 : derivX (fun V => k * f V) Y U l = k • derivX f Y U l := by
    unfold derivX
    have e0 : chart (fun V => k * f V) Y U = fun a => k • chart f Y U a := rfl
    rw [e0]
    exact iteratedFDeriv_const_smul_apply' (hf U)
  rw [e1, ← YMFlow.Lib.OneStep.ofReal_norm_eq_coe, ← YMFlow.Lib.OneStep.ofReal_norm_eq_coe, ← ENNReal.ofReal_mul (abs_nonneg k)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := ContinuousMultilinearMap.opNorm_smul_le k (derivX f Y U l)
  rwa [Real.norm_eq_abs] at this

theorem eG_supDeriv_le (F : Flow K) (m : ℕ) (hm : F.Def m) (i : EIdx F m) (l : ℕ) (hl : l ≤ 6) :
    supDeriv (eG F m hm i) (eT F m i) l ≤
      ENNReal.ofReal (eCoef F m i) * supDeriv ((F.adm m hm).E i.1.2.1) i.1.2.1 l := by
  by_cases h : i.2.1 ∈ i.1.2.1
  · have e2 : eT F m i = Tset i.1.2.1 i.1.1 i.2.1 i.2.2 := by simp [eT, h]
    rw [e2]
    have hc : ∀ U, ContDiffAt ℝ (l : WithTop ℕ∞)
        (chart (Gfun ((F.adm m hm).E i.1.2.1) i.1.1 i.2.1 i.2.2) (Tset i.1.2.1 i.1.1 i.2.1 i.2.2) U)
          0 := fun U =>
      (Gfun_isCk ((F.adm m hm).E_dep i.1.2.1) ((F.adm m hm).E_smooth i.1.2.1) i.1.1 i.2.1 i.2.2
        U).of_le (by exact_mod_cast hl)
    refine (supDeriv_const_mul_le (eCoef F m i) _ _ l hc).trans ?_
    rw [abs_of_nonneg (eCoef_nonneg F m i)]
    exact mul_le_mul' le_rfl (Gfun_supDeriv_le ((F.adm m hm).E_dep i.1.2.1) i.1.1 i.2.1 i.2.2 l)
  · rw [eG_eq_zero F m hm i h, YMFlow.Lib.OneStep.supDeriv_zero_fn]
    exact bot_le

/-- The E-block as a decomposition. -/
def eDecomp (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) : Decomp ℤ N where
  ι := EIdx F m
  term i A := eG F m hm i (expField (s • A))
  supp i := eT F m i
  dep i A A' hA := eG_dep F m hm i _ _ fun e he => by
    simp only [expField, Pi.smul_apply, hA e he]

theorem coverTerms_e (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) :
    YMFlow.Lib.OneStep.CoverTerms (eDecomp F m hm s) 1 s (eG F m hm) (eT F m) where
  term i A := by simp [YMFlow.Lib.OneStep.termFn, eDecomp]
  supp i := rfl
  dep i := eG_dep F m hm i
  smooth i U := eG_smooth F m hm i U

end YMFlow.Lib.Misc
end
end

section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The sum over `(e₀, y)` for fixed `(σ, X)`. -/
theorem e_count_inner (F : Flow K) (m : ℕ) (e₁ : Link ℤ)
    (w : Finset (Link (Torus (F.side m))) → ℝ≥0∞) (σ : PointSym)
    (X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) :
    ∑' b : Link (Torus (F.side m)) × Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), b)) *
        (if e₁ ∈ eT F m ((σ, X), b) then w X.1 else 0) ≤
      ENNReal.ofReal ((X.1.card : ℝ) * (384 * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹) * w X.1 := by
  classical
  set κ : ℝ := ((Fintype.card PointSym : ℝ) * X.1.card * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hb : ∀ e₀ : Link (Torus (F.side m)), ∑' y : Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), (e₀, y))) *
      (if e₁ ∈ eT F m ((σ, X), (e₀, y)) then w X.1 else 0) ≤
      if e₀ ∈ X.1 then ENNReal.ofReal κ * w X.1 * X.1.card else 0 := by
    intro e₀
    by_cases h : e₀ ∈ X.1
    · rw [if_pos h]
      have e1 : ∀ y : Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), (e₀, y))) *
          (if e₁ ∈ eT F m ((σ, X), (e₀, y)) then w X.1 else 0) =
          ENNReal.ofReal κ * w X.1 * (if e₁ ∈ Tset X.1 σ e₀ y then (1 : ℝ≥0∞) else 0) := by
        intro y
        simp only [eCoef, eT, if_pos h, hκ]
        split_ifs <;> simp
      simp only [e1]
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (tsum_mem_Tset_le X.1 σ e₀ e₁)
    · rw [if_neg h]
      have e1 : ∀ y : Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), (e₀, y))) *
          (if e₁ ∈ eT F m ((σ, X), (e₀, y)) then w X.1 else 0) = 0 := by
        intro y
        simp [eCoef, h]
      simp [e1]
  calc ∑' b : Link (Torus (F.side m)) × Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), b)) *
        (if e₁ ∈ eT F m ((σ, X), b) then w X.1 else 0)
      = ∑' e₀ : Link (Torus (F.side m)), ∑' y : Pt ℤ, ENNReal.ofReal (eCoef F m ((σ, X), (e₀, y))) *
        (if e₁ ∈ eT F m ((σ, X), (e₀, y)) then w X.1 else 0) := ENNReal.tsum_prod'
    _ ≤ ∑' e₀ : Link (Torus (F.side m)), (if e₀ ∈ X.1 then ENNReal.ofReal κ * w X.1 * X.1.card else 0) :=
        ENNReal.tsum_le_tsum hb
    _ = ∑ e₀ ∈ X.1, ENNReal.ofReal κ * w X.1 * X.1.card := by
        rw [tsum_fintype, ← Finset.sum_filter]
        congr 1
        ext e₀
        simp
    _ = X.1.card * (ENNReal.ofReal κ * w X.1 * X.1.card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((X.1.card : ℝ) * X.1.card * κ) * w X.1 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
        rw [hκ, card_pointSym]
        rcases Nat.eq_zero_or_pos X.1.card with h0 | h0
        · rw [h0]; simp
        · have : (0 : ℝ) < X.1.card := by exact_mod_cast h0
          have hL : (0 : ℝ) < ((F.side m : ℕ) : ℝ) := by exact_mod_cast (F.side m).pos
          field_simp
          push_cast
          ring

/-- **The count** of the E-block. -/
theorem e_count (F : Flow K) (m : ℕ) (e₁ : Link ℤ)
    (w : Finset (Link (Torus (F.side m))) → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ e' : Link (Torus (F.side m)), ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X ≤ B) :
    ∑' i : EIdx F m, ENNReal.ofReal (eCoef F m i) * (if e₁ ∈ eT F m i then w i.1.2.1 else 0) ≤
      4 * B := by
  classical
  have hL : (0 : ℝ) < ((F.side m : ℕ) : ℝ) := by exact_mod_cast (F.side m).pos
  set c4 : ℝ := (384 * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ with hc4
  have hc40 : 0 ≤ c4 := by positivity
  calc ∑' i : EIdx F m, ENNReal.ofReal (eCoef F m i) * (if e₁ ∈ eT F m i then w i.1.2.1 else 0)
      = ∑' a : PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X},
          ∑' b : Link (Torus (F.side m)) × Pt ℤ, ENNReal.ofReal (eCoef F m (a, b)) *
            (if e₁ ∈ eT F m (a, b) then w a.2.1 else 0) := ENNReal.tsum_prod'
    _ ≤ ∑' a : PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X},
          ENNReal.ofReal ((a.2.1.card : ℝ) * c4) * w a.2.1 :=
        ENNReal.tsum_le_tsum fun a => e_count_inner F m e₁ w a.1 a.2
    _ = ∑ σ : PointSym, ∑ X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X},
          ENNReal.ofReal ((X.1.card : ℝ) * c4) * w X.1 := by
        rw [tsum_fintype, Fintype.sum_prod_type]
    _ = 384 * ∑ X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X},
          ENNReal.ofReal ((X.1.card : ℝ) * c4) * w X.1 := by
        rw [Finset.sum_const, Finset.card_univ, card_pointSym, nsmul_eq_mul]
        norm_num
    _ ≤ 384 * ∑ X : Finset (Link (Torus (F.side m))), ENNReal.ofReal ((X.card : ℝ) * c4) * w X := by
        refine mul_le_mul' le_rfl ?_
        rw [← Finset.sum_subtype (p := F.Retained m) (Finset.univ.filter (F.Retained m))
          (by simp) (fun X => ENNReal.ofReal ((X.card : ℝ) * c4) * w X)]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 384 * ENNReal.ofReal c4 * ∑ X : Finset (Link (Torus (F.side m))), ∑ e' ∈ X, w X := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring
    _ = 384 * ENNReal.ofReal c4 * ∑ e' : Link (Torus (F.side m)),
          ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X := by
        congr 1
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e' => Finset.univ.filter (fun X => e' ∈ X))]
        intro X e'
        simp
    _ ≤ 384 * ENNReal.ofReal c4 * ∑ _e' : Link (Torus (F.side m)), B :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun e' _ => hB e')
    _ = 4 * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (Link (Torus (F.side m))) : ℝ≥0∞) = ENNReal.ofReal (4 * ((F.side m : ℕ) : ℝ) ^ 4) := by
          rw [← ENNReal.ofReal_natCast]
          congr 1
          simp [Fintype.card_prod, ZMod.card]
          ring
        rw [hcard, ← mul_assoc, ← ENNReal.ofReal_ofNat 384, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_ofNat 4]
        congr 1
        rw [hc4]
        field_simp

end YMFlow.Lib.Misc
end
end

section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem eT_sdiam_le (F : Flow K) (m : ℕ) (i : EIdx F m) : sdiam (eT F m i) ≤ sdiam i.1.2.1 + 1 := by
  unfold eT
  split_ifs with h
  · exact sdiam_Tset_le i.1.2.2.2 h i.1.1 i.2.2
  · simp [sdiam]

/-- `c s ≤ 2τ` for `s ≤ 2β^{-1/2}`, from `c ≤ τ β^{1/2} e^{-(log log β)²}`. -/
theorem c_s_le_tau (F : Flow K) (m : ℕ) (hm : F.Def m) {s : ℝ}
    (hs : s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2)) : K.c * s ≤ 2 * (F.adm m hm).τ := by
  have hβ := (F.adm m hm).three_le
  have hc := (F.adm m hm).W.c_pos
  have h1 := (F.adm m hm).tau_bounds.1
  set β := F.βs m
  set τ := (F.adm m hm).τ
  set a := β ^ (1 / 2 : ℝ)
  set b := β ^ (-(1 : ℝ) / 2)
  set E := Real.exp (-(Real.log (Real.log β) ^ 2))
  have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hab : a * b = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  have hτ0 : 0 ≤ τ := by
    by_contra h
    push Not at h
    have : τ * a * E < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h ha) hE0
    linarith
  have h2 : K.c ≤ τ * a := h1.trans (mul_le_of_le_one_right (by positivity) hE1)
  calc K.c * s ≤ K.c * (2 * b) := mul_le_mul_of_nonneg_left hs hc.le
    _ = 2 * (K.c * b) := by ring
    _ ≤ 2 * (τ * a * b) := by gcongr
    _ = 2 * τ := by rw [mul_assoc, hab, mul_one]

end YMFlow.Lib.Misc
end
end
